/*
 * stephen_bft_runtime.c — Pure ISO C11 Sequencer-Aided Coordination Runtime
 * Formal counterpart to `lean/UnisonBftCert/Spec/StephenProphecySpec.lean`
 * (`arXiv:2611.23811`: Stephen Cross-View Prophecy for Corfu / NOPaxos / SwitchBFT).
 *
 * Zero heap allocation, zero external libraries, strict overflow-safe unsigned arithmetic,
 * compiles warning-free under MSVC `/std:c11 /O1 /Z7 /W4 /WX` and Clang/GCC
 * `-std=c11 -O1 -g -Wall -Wextra -Werror`.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define STEPHEN_MAX_SLOTS 16u

enum {
    STEPHEN_MODE_BYZANTINE = 0u,
    STEPHEN_MODE_CRASH = 1u
};

enum {
    STEPHEN_SLOT_EMPTY = 0u,
    STEPHEN_SLOT_TENTATIVE = 1u,
    STEPHEN_SLOT_COMMITTED = 2u,
    STEPHEN_SLOT_NULLIFIED = 3u
};

enum {
    STEPHEN_PROPHECY_UNDECIDED = 0u,
    STEPHEN_PROPHECY_WILL_COMMIT = 1u,
    STEPHEN_PROPHECY_WILL_NULLIFY = 2u
};

enum {
    STEPHEN_ACT_SEQ_TENTATIVE = 0u,
    STEPHEN_ACT_QUORUM_COMMIT = 1u,
    STEPHEN_ACT_VIEW_CHANGE_NULLIFY = 2u,
    STEPHEN_ACT_VIEW_CHANGE_RECOVER_COMMIT = 3u
};

enum {
    STEPHEN_REASON_OK = 0u,
    STEPHEN_REASON_UNDER_QUORUM = 1u,
    STEPHEN_REASON_STALE_VIEW = 2u,
    STEPHEN_REASON_NULLIFIED_IRREVERSIBLE = 3u,
    STEPHEN_REASON_COMMIT_CONFLICT = 4u,
    STEPHEN_REASON_PROPHECY_VIOLATION = 5u,
    STEPHEN_REASON_INVALID_SLOT = 6u,
    STEPHEN_REASON_NON_MONOTONE_VIEW = 7u,
    STEPHEN_REASON_SLOT_NOT_EMPTY = 8u
};

typedef struct {
    uint32_t state;
    uint64_t view;
    uint64_t payload;
} StephenSlot;

typedef struct {
    uint32_t kind;
    uint64_t payload;
} StephenProphecy;

typedef struct {
    uint32_t mode;
    uint64_t n;
    uint64_t f;
    uint64_t current_view;
    uint32_t num_slots;
    StephenSlot log[STEPHEN_MAX_SLOTS];
    StephenProphecy prophecy[STEPHEN_MAX_SLOTS];
} StephenState;

typedef struct {
    uint32_t kind;
    uint64_t view;
    uint32_t slot;
    uint64_t payload;
    uint64_t q_size;
} StephenAction;

typedef struct {
    bool accepted;
    uint32_t reason_code;
    StephenState next_state;
} StephenOutcome;

static bool stephen_byz_quorum_ok(uint64_t n, uint64_t f, uint64_t q) {
    if (f > (UINT64_MAX - 1u) / 3u) {
        return false;
    }
    return (n == (3u * f + 1u)) && (q >= (2u * f + 1u)) && (q <= n);
}

static bool stephen_crash_quorum_ok(uint64_t n, uint64_t f, uint64_t q) {
    if (f > (UINT64_MAX - 1u) / 2u) {
        return false;
    }
    return (n == (2u * f + 1u)) && (q >= (f + 1u)) && (q <= n);
}

static bool stephen_quorum_ok(uint32_t mode, uint64_t n, uint64_t f, uint64_t q) {
    if (mode == STEPHEN_MODE_BYZANTINE) {
        return stephen_byz_quorum_ok(n, f, q);
    }
    if (mode == STEPHEN_MODE_CRASH) {
        return stephen_crash_quorum_ok(n, f, q);
    }
    return false;
}

/* Guard 1: View-change quorum admissibility (mutated by m01). */
static bool stephen_view_change_quorum_guard(uint32_t mode, uint64_t n, uint64_t f, uint64_t q) {
    return stephen_quorum_ok(mode, n, f, q);
}

/* Guard 3: Sequencer message view equality (mutated by m03). */
static bool stephen_seq_view_match_guard(uint64_t msg_view, uint64_t cur_view) {
    return msg_view == cur_view;
}

/* Guard 4a: Cross-view prophecy commit consistency (mutated by m04). */
static bool stephen_prophecy_allows_commit(const StephenState *st, uint32_t slot, uint64_t payload) {
    if (slot >= st->num_slots) {
        return true;
    }
    const StephenProphecy *p = &st->prophecy[slot];
    if (p->kind == STEPHEN_PROPHECY_WILL_COMMIT) {
        return p->payload == payload;
    }
    if (p->kind == STEPHEN_PROPHECY_WILL_NULLIFY) {
        return false;
    }
    return true;
}

/* Guard 4b: Cross-view prophecy nullification consistency (mutated by m04). */
static bool stephen_prophecy_allows_nullify(const StephenState *st, uint32_t slot) {
    if (slot >= st->num_slots) {
        return true;
    }
    return st->prophecy[slot].kind != STEPHEN_PROPHECY_WILL_COMMIT;
}

static uint32_t stephen_committed_prefix_len(const StephenState *st) {
    uint32_t len = 0u;
    for (uint32_t i = 0u; i < st->num_slots; ++i) {
        if (st->log[i].state == STEPHEN_SLOT_COMMITTED) {
            len += 1u;
        } else {
            break;
        }
    }
    return len;
}

static bool stephen_prophecy_consistent(const StephenState *st) {
    for (uint32_t i = 0u; i < st->num_slots; ++i) {
        const StephenSlot *s = &st->log[i];
        const StephenProphecy *p = &st->prophecy[i];
        if (s->state == STEPHEN_SLOT_COMMITTED) {
            if (p->kind != STEPHEN_PROPHECY_WILL_COMMIT || p->payload != s->payload) {
                return false;
            }
        } else if (s->state == STEPHEN_SLOT_NULLIFIED) {
            if (p->kind != STEPHEN_PROPHECY_WILL_NULLIFY) {
                return false;
            }
        }
    }
    return true;
}

static void stephen_reject(const StephenState *st, uint32_t code, StephenOutcome *out) {
    out->accepted = false;
    out->reason_code = code;
    out->next_state = *st;
}

static void stephen_accept(const StephenState *next_st, StephenOutcome *out) {
    out->accepted = true;
    out->reason_code = STEPHEN_REASON_OK;
    out->next_state = *next_st;
}

static void stephen_transition(
    const StephenState *st,
    const StephenAction *act,
    StephenOutcome *out
) {
    if (st->num_slots > STEPHEN_MAX_SLOTS || act->slot >= st->num_slots) {
        stephen_reject(st, STEPHEN_REASON_INVALID_SLOT, out);
        return;
    }

    StephenState nxt = *st;
    const StephenSlot cur = st->log[act->slot];

    if (act->kind == STEPHEN_ACT_SEQ_TENTATIVE) {
        if (!stephen_seq_view_match_guard(act->view, st->current_view)) {
            stephen_reject(st, STEPHEN_REASON_STALE_VIEW, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_EMPTY) {
            nxt.log[act->slot].state = STEPHEN_SLOT_TENTATIVE;
            nxt.log[act->slot].view = act->view;
            nxt.log[act->slot].payload = act->payload;
            stephen_accept(&nxt, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_NULLIFIED) {
            stephen_reject(st, STEPHEN_REASON_NULLIFIED_IRREVERSIBLE, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_COMMITTED) {
            stephen_reject(st, STEPHEN_REASON_COMMIT_CONFLICT, out);
            return;
        }
        stephen_reject(st, STEPHEN_REASON_SLOT_NOT_EMPTY, out);
        return;
    }

    if (act->kind == STEPHEN_ACT_QUORUM_COMMIT) {
        if (!stephen_seq_view_match_guard(act->view, st->current_view)) {
            stephen_reject(st, STEPHEN_REASON_STALE_VIEW, out);
            return;
        }
        if (!stephen_quorum_ok(st->mode, st->n, st->f, act->q_size)) {
            stephen_reject(st, STEPHEN_REASON_UNDER_QUORUM, out);
            return;
        }
        /* Guard 2: Nullified slots are permanently irreversible (mutated by m02). */
        if (cur.state == STEPHEN_SLOT_NULLIFIED) {
            stephen_reject(st, STEPHEN_REASON_NULLIFIED_IRREVERSIBLE, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_COMMITTED) {
            if (cur.payload != act->payload) {
                stephen_reject(st, STEPHEN_REASON_COMMIT_CONFLICT, out);
                return;
            }
            if (!stephen_prophecy_allows_commit(st, act->slot, act->payload)) {
                stephen_reject(st, STEPHEN_REASON_PROPHECY_VIOLATION, out);
                return;
            }
            nxt.log[act->slot].state = STEPHEN_SLOT_COMMITTED;
            nxt.log[act->slot].view = cur.view;
            nxt.log[act->slot].payload = cur.payload;
            nxt.prophecy[act->slot].kind = STEPHEN_PROPHECY_WILL_COMMIT;
            nxt.prophecy[act->slot].payload = cur.payload;
            stephen_accept(&nxt, out);
            return;
        }
        if (!stephen_prophecy_allows_commit(st, act->slot, act->payload)) {
            stephen_reject(st, STEPHEN_REASON_PROPHECY_VIOLATION, out);
            return;
        }
        nxt.log[act->slot].state = STEPHEN_SLOT_COMMITTED;
        nxt.log[act->slot].view = st->current_view;
        nxt.log[act->slot].payload = act->payload;
        nxt.prophecy[act->slot].kind = STEPHEN_PROPHECY_WILL_COMMIT;
        nxt.prophecy[act->slot].payload = act->payload;
        stephen_accept(&nxt, out);
        return;
    }

    if (act->kind == STEPHEN_ACT_VIEW_CHANGE_NULLIFY) {
        if (!(st->current_view < act->view)) {
            stephen_reject(st, STEPHEN_REASON_NON_MONOTONE_VIEW, out);
            return;
        }
        if (!stephen_view_change_quorum_guard(st->mode, st->n, st->f, act->q_size)) {
            stephen_reject(st, STEPHEN_REASON_UNDER_QUORUM, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_COMMITTED) {
            stephen_reject(st, STEPHEN_REASON_COMMIT_CONFLICT, out);
            return;
        }
        if (!stephen_prophecy_allows_nullify(st, act->slot)) {
            stephen_reject(st, STEPHEN_REASON_PROPHECY_VIOLATION, out);
            return;
        }
        nxt.current_view = act->view;
        nxt.log[act->slot].state = STEPHEN_SLOT_NULLIFIED;
        nxt.log[act->slot].view = (cur.state == STEPHEN_SLOT_NULLIFIED) ? cur.view : act->view;
        nxt.log[act->slot].payload = 0u;
        nxt.prophecy[act->slot].kind = STEPHEN_PROPHECY_WILL_NULLIFY;
        nxt.prophecy[act->slot].payload = 0u;
        stephen_accept(&nxt, out);
        return;
    }

    if (act->kind == STEPHEN_ACT_VIEW_CHANGE_RECOVER_COMMIT) {
        if (!(st->current_view < act->view)) {
            stephen_reject(st, STEPHEN_REASON_NON_MONOTONE_VIEW, out);
            return;
        }
        if (!stephen_view_change_quorum_guard(st->mode, st->n, st->f, act->q_size)) {
            stephen_reject(st, STEPHEN_REASON_UNDER_QUORUM, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_NULLIFIED) {
            stephen_reject(st, STEPHEN_REASON_NULLIFIED_IRREVERSIBLE, out);
            return;
        }
        if (cur.state == STEPHEN_SLOT_COMMITTED) {
            if (cur.payload != act->payload) {
                stephen_reject(st, STEPHEN_REASON_COMMIT_CONFLICT, out);
                return;
            }
            if (!stephen_prophecy_allows_commit(st, act->slot, act->payload)) {
                stephen_reject(st, STEPHEN_REASON_PROPHECY_VIOLATION, out);
                return;
            }
            nxt.current_view = act->view;
            nxt.log[act->slot].state = STEPHEN_SLOT_COMMITTED;
            nxt.log[act->slot].view = cur.view;
            nxt.log[act->slot].payload = cur.payload;
            nxt.prophecy[act->slot].kind = STEPHEN_PROPHECY_WILL_COMMIT;
            nxt.prophecy[act->slot].payload = cur.payload;
            stephen_accept(&nxt, out);
            return;
        }
        if (!stephen_prophecy_allows_commit(st, act->slot, act->payload)) {
            stephen_reject(st, STEPHEN_REASON_PROPHECY_VIOLATION, out);
            return;
        }
        nxt.current_view = act->view;
        nxt.log[act->slot].state = STEPHEN_SLOT_COMMITTED;
        nxt.log[act->slot].view = act->view;
        nxt.log[act->slot].payload = act->payload;
        nxt.prophecy[act->slot].kind = STEPHEN_PROPHECY_WILL_COMMIT;
        nxt.prophecy[act->slot].payload = act->payload;
        stephen_accept(&nxt, out);
        return;
    }

    stephen_reject(st, STEPHEN_REASON_INVALID_SLOT, out);
}

static bool parse_u64_token(const char **cursor, uint64_t *out_val) {
    const char *p = *cursor;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') {
        ++p;
    }
    if (*p == '\0') {
        return false;
    }
    char *end = NULL;
    unsigned long long v = strtoull(p, &end, 10);
    if (end == p) {
        return false;
    }
    *out_val = (uint64_t)v;
    *cursor = end;
    return true;
}

static int run_eval_tsv(void) {
    char line[4096];
    while (fgets(line, (int)sizeof(line), stdin) != NULL) {
        const char *cur = line;
        while (*cur == ' ' || *cur == '\t') {
            ++cur;
        }
        if (*cur == '\0' || *cur == '\n' || *cur == '\r') {
            continue;
        }

        uint64_t mode = 0u, n = 0u, f = 0u, cur_view = 0u, num_slots = 0u;
        uint64_t act_kind = 0u, act_view = 0u, act_slot = 0u, act_payload = 0u, act_q = 0u;
        if (!parse_u64_token(&cur, &mode) ||
            !parse_u64_token(&cur, &n) ||
            !parse_u64_token(&cur, &f) ||
            !parse_u64_token(&cur, &cur_view) ||
            !parse_u64_token(&cur, &num_slots) ||
            !parse_u64_token(&cur, &act_kind) ||
            !parse_u64_token(&cur, &act_view) ||
            !parse_u64_token(&cur, &act_slot) ||
            !parse_u64_token(&cur, &act_payload) ||
            !parse_u64_token(&cur, &act_q)) {
            fprintf(stderr, "PARSE_ERROR_HEADER\n");
            return 2;
        }
        if (num_slots > STEPHEN_MAX_SLOTS) {
            fprintf(stderr, "SLOTS_EXCEED_MAX\n");
            return 2;
        }

        StephenState st;
        memset(&st, 0, sizeof(st));
        st.mode = (uint32_t)mode;
        st.n = n;
        st.f = f;
        st.current_view = cur_view;
        st.num_slots = (uint32_t)num_slots;

        for (uint32_t i = 0u; i < st.num_slots; ++i) {
            uint64_t s_tag = 0u, s_view = 0u, s_pay = 0u;
            if (!parse_u64_token(&cur, &s_tag) ||
                !parse_u64_token(&cur, &s_view) ||
                !parse_u64_token(&cur, &s_pay)) {
                fprintf(stderr, "PARSE_ERROR_LOG\n");
                return 2;
            }
            st.log[i].state = (uint32_t)s_tag;
            st.log[i].view = s_view;
            st.log[i].payload = s_pay;
        }

        for (uint32_t i = 0u; i < st.num_slots; ++i) {
            uint64_t p_kind = 0u, p_pay = 0u;
            if (!parse_u64_token(&cur, &p_kind) ||
                !parse_u64_token(&cur, &p_pay)) {
                fprintf(stderr, "PARSE_ERROR_PROPHECY\n");
                return 2;
            }
            st.prophecy[i].kind = (uint32_t)p_kind;
            st.prophecy[i].payload = p_pay;
        }

        StephenAction act;
        act.kind = (uint32_t)act_kind;
        act.view = act_view;
        act.slot = (uint32_t)act_slot;
        act.payload = act_payload;
        act.q_size = act_q;

        StephenOutcome out;
        stephen_transition(&st, &act, &out);

        bool q_ok = true;
        if (act.kind != STEPHEN_ACT_SEQ_TENTATIVE) {
            q_ok = stephen_quorum_ok(st.mode, st.n, st.f, act.q_size);
        }
        uint32_t pref = stephen_committed_prefix_len(&out.next_state);
        bool p_cons = stephen_prophecy_consistent(&out.next_state);

        printf(
            "%u\t%u\t%llu\t%u\t%u\t%u",
            out.accepted ? 1u : 0u,
            out.reason_code,
            (unsigned long long)out.next_state.current_view,
            pref,
            p_cons ? 1u : 0u,
            q_ok ? 1u : 0u
        );
        for (uint32_t i = 0u; i < out.next_state.num_slots; ++i) {
            printf(
                "\t%u\t%llu\t%llu",
                out.next_state.log[i].state,
                (unsigned long long)out.next_state.log[i].view,
                (unsigned long long)out.next_state.log[i].payload
            );
        }
        for (uint32_t i = 0u; i < out.next_state.num_slots; ++i) {
            printf(
                "\t%u\t%llu",
                out.next_state.prophecy[i].kind,
                (unsigned long long)out.next_state.prophecy[i].payload
            );
        }
        printf("\n");
    }
    return 0;
}

static int run_self_test(void) {
    /* Overflow guard check on UINT64_MAX quorum inputs. */
    if (stephen_byz_quorum_ok(UINT64_MAX, UINT64_MAX, UINT64_MAX)) {
        return 1;
    }
    if (stephen_crash_quorum_ok(UINT64_MAX, UINT64_MAX, UINT64_MAX)) {
        return 1;
    }
    if (!stephen_byz_quorum_ok(4u, 1u, 3u) || stephen_byz_quorum_ok(4u, 1u, 2u)) {
        return 1;
    }
    if (!stephen_crash_quorum_ok(3u, 1u, 2u) || stephen_crash_quorum_ok(3u, 1u, 1u)) {
        return 1;
    }
    printf("STEPHEN_C11_SELF_TEST_OK\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    if (argc >= 2 && strcmp(argv[1], "--eval-tsv") == 0) {
        return run_eval_tsv();
    }
    fprintf(stderr, "Usage: %s [--eval-tsv | --self-test]\n", argc > 0 ? argv[0] : "stephen_bft_runtime");
    return 2;
}
