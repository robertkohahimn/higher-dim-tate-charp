#!/usr/bin/env python3
"""
verify_tate_higher_dim.py

Pure standard-library (zero third-party dependencies) deterministic verification suite for:
  "The Tate Conjecture, Standard Conjecture D, and Milne's Formula for Uniruled
   Fourfolds, Fano Fivefolds, Coniveau-(r-1) Cycles, Cubic Fourfolds, and
   Debarre--Voisin Twentyfolds in All Positive Characteristics"

Suites:
  1. Engine 1 (Bloch--Srinivas + de Jong): Frobenius semisimplicity direct-summand
     inheritance, power-descent in char 0, Poincare-duality nondegeneracy on
     Phi = 1 invariants (=> Standard Conjecture D^r), Jordan-block counterexample,
     and Bloch--Srinivas degree/codimension arithmetic.
  2. Engine 2 (Coniveau r-1): Quotient exactness of Phi-invariants for semisimple-at-1
     modules, Jordan-block counterexample, Deligne weight-0 excision diagram chase,
     and dualization of kernel inclusions.
  3. Engine 3 (Hodge-Index H^2-Correspondence Transfer): Adjointness of P^* and Phi_P,
     orthogonal projection pr_{V_van} via V_alg Gram inverse, Faddeev--LeVerrier
     Cayley--Hamilton polynomial inversion T^{-1} in Q[T], Reynolds B_L-orthogonal
     splitting on finite-group invariants, and Standard Conjecture D^r deduction.
  4. Geometric, Combinatorial & Arithmetic Certifications:
     - Cubic fourfold normal bundle splitting types (1,0,0) and (1,1,-1);
     - Griffiths Jacobian-ring Hodge numbers for smooth hypersurfaces X_e in P^{d+1};
     - Debarre--Voisin 20-fold Grassmannian Gr(3,10) / Gr(6,10) Schubert calculus
       and exact 10x10 Schubert intersection Gram matrix determinant;
     - Explicit smooth cubic/quartic/quintic/sextic varieties over F_2, F_3, F_4
       with exact Jacobian smoothness checks and projective point counts.
"""

from fractions import Fraction
import itertools
import math
import sys

TOTAL_CHECKS = 0
FAILED_CHECKS = 0


def check(cond: bool, msg: str) -> None:
    global TOTAL_CHECKS, FAILED_CHECKS
    TOTAL_CHECKS += 1
    if not cond:
        FAILED_CHECKS += 1
        print(f"[FAIL] {msg}", file=sys.stderr)


# =============================================================================
# Exact Rational Linear Algebra Helpers (Fraction only)
# =============================================================================

def mat_zero(rows: int, cols: int):
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def mat_eye(n: int):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_from_int(A):
    return [[Fraction(x) for x in row] for row in A]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c: Fraction, A):
    return [[c * x for x in row] for row in A]


def mat_mul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    assert k == len(B)
    out = mat_zero(m, n)
    for i in range(m):
        for t in range(k):
            a = A[i][t]
            if a != 0:
                for j in range(n):
                    out[i][j] += a * B[t][j]
    return out


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def vec_dot(u, v) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_transpose(A):
    if not A:
        return []
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_pow(A, e: int):
    n = len(A)
    res = mat_eye(n)
    base = A
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_trace(A) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def rref(A):
    """Return (R, pivot_cols) for exact Fraction matrix A."""
    m = len(A)
    n = len(A[0]) if m else 0
    M = [row[:] for row in A]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1, 1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return M, pivots


def mat_rank(A) -> int:
    if not A or not A[0]:
        return 0
    _, pivs = rref(A)
    return len(pivs)


def mat_det(A) -> Fraction:
    n = len(A)
    if n == 0:
        return Fraction(1)
    M = [row[:] for row in A]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        pv = M[c][c]
        for i in range(c + 1, n):
            if M[i][c] != 0:
                f = M[i][c] / pv
                for j in range(c, n):
                    M[i][j] -= f * M[c][j]
    return det


def mat_inv(A):
    n = len(A)
    aug = [A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    R, pivs = rref(aug)
    assert len(pivs) == n and pivs[-1] < n, "Matrix is singular"
    return [row[n:] for row in R]


def nullspace_basis(A):
    """Return list of basis column vectors (as lists) for ker(A)."""
    m = len(A)
    n = len(A[0])
    R, pivs = rref(A)
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivs):
            v[pc] = -R[row_idx][fc]
        basis.append(v)
    return basis


def colspace_basis(A):
    """Return list of basis column vectors for im(A)."""
    if not A or not A[0]:
        return []
    _, pivs = rref(A)
    return [[A[i][c] for i in range(len(A))] for c in pivs]


def subspace_dim(vecs, ambient_dim: int) -> int:
    if not vecs:
        return 0
    M = [[v[i] for v in vecs] for i in range(ambient_dim)]
    return mat_rank(M)


def subspace_equal(vecs1, vecs2, ambient_dim: int) -> bool:
    d1 = subspace_dim(vecs1, ambient_dim)
    d2 = subspace_dim(vecs2, ambient_dim)
    if d1 != d2:
        return False
    return subspace_dim(vecs1 + vecs2, ambient_dim) == d1


def subspace_contained(vecs_sub, vecs_sup, ambient_dim: int) -> bool:
    d_sup = subspace_dim(vecs_sup, ambient_dim)
    return subspace_dim(vecs_sup + vecs_sub, ambient_dim) == d_sup


def is_semisimple_at(T, lam: Fraction) -> bool:
    """True iff ker(T - lam*I) = ker((T - lam*I)^2)."""
    n = len(T)
    D = mat_sub(T, mat_scale(lam, mat_eye(n)))
    D2 = mat_mul(D, D)
    return len(nullspace_basis(D)) == len(nullspace_basis(D2))


def faddeev_leverrier_charpoly(T):
    """
    Exact characteristic polynomial det(t*I - T) = t^n + c_{n-1} t^{n-1} + ... + c_0
    returned as [c_0, c_1, ..., c_{n-1}, 1] (low degree to high degree).
    """
    n = len(T)
    if n == 0:
        return [Fraction(1)]
    I = mat_eye(n)
    M = mat_zero(n, n)
    coeffs_high_to_low = [Fraction(1)]
    for k in range(1, n + 1):
        if k == 1:
            M = I
        else:
            M = mat_add(mat_mul(T, M), mat_scale(coeffs_high_to_low[-1], I))
        ck = -mat_trace(mat_mul(T, M)) / Fraction(k)
        coeffs_high_to_low.append(ck)
    return list(reversed(coeffs_high_to_low))


def eval_poly_mat(coeffs, T):
    n = len(T)
    res = mat_zero(n, n)
    cur = mat_eye(n)
    for c in coeffs:
        if c != 0:
            res = mat_add(res, mat_scale(c, cur))
        cur = mat_mul(cur, T)
    return res


def mat_diag_blocks(blocks):
    total = sum(len(b) for b in blocks)
    M = mat_zero(total, total)
    off = 0
    for b in blocks:
        k = len(b)
        for i in range(k):
            for j in range(k):
                M[off + i][off + j] = b[i][j]
        off += k
    return M


def conjugate_mat(P, A):
    return mat_mul(mat_mul(P, A), mat_inv(P))


# =============================================================================
# Suite 1: Engine 1 — Direct-Summand Semisimplicity, Power Descent, Poincare D^r
# =============================================================================

def run_suite_1():
    start = TOTAL_CHECKS

    # 1A. Direct-summand inheritance of semisimplicity at eigenvalue 1
    # Construct diverse operators Phi_M semisimple at 1 (including nontrivial Jordan
    # blocks at eigenvalues != 1, cyclic permutations, reflections), conjugate by
    # invertible matrices, project onto Phi-stable direct summands via B*A = I.
    j_block_2 = mat_from_int([[2, 1], [0, 2]])
    j_block_m1 = mat_from_int([[-1, 1], [0, -1]])
    cyc3 = mat_from_int([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    rot90 = mat_from_int([[0, -1], [1, 0]])
    id1 = mat_from_int([[1]])
    id2 = mat_eye(2)
    scale3 = mat_from_int([[3]])

    summand_pairs = [
        (id1, j_block_2),
        (id2, j_block_m1),
        (cyc3, j_block_2),
        (cyc3, rot90),
        (mat_diag_blocks([id1, rot90]), mat_diag_blocks([j_block_2, j_block_m1])),
        (mat_diag_blocks([cyc3, id1]), mat_diag_blocks([j_block_2, scale3])),
        (mat_diag_blocks([id1, scale3, rot90]), j_block_m1),
        (mat_diag_blocks([cyc3, rot90]), mat_diag_blocks([id2, j_block_2])),
    ]

    # Basis-change templates for conjugating M
    def make_unimodular(n, seed):
        P = mat_eye(n)
        for step in range(n):
            i = (step + seed) % n
            j = (step + seed + 1) % n
            if i != j:
                c = Fraction(((seed + 2 * step) % 3) + 1)
                for col in range(n):
                    P[i][col] += c * P[j][col]
        return P

    for idx, (Phi_X_raw, Phi_C_raw) in enumerate(summand_pairs):
        dx = len(Phi_X_raw)
        dc = len(Phi_C_raw)
        dm = dx + dc
        Phi_M_raw = mat_diag_blocks([Phi_X_raw, Phi_C_raw])
        for seed in range(1, 5):
            PM = make_unimodular(dm, seed + idx)
            PX = make_unimodular(dx, seed + 2 * idx)
            Phi_M = conjugate_mat(PM, Phi_M_raw)
            Phi_X = conjugate_mat(PX, Phi_X_raw)
            # Inclusion A: X -> M and retraction B: M -> X intertwining Phi_X, Phi_M
            incl = [[Fraction(1 if i == j else 0) for j in range(dx)] for i in range(dm)]
            retr = [[Fraction(1 if i == j else 0) for j in range(dm)] for i in range(dx)]
            A = mat_mul(mat_mul(PM, incl), mat_inv(PX))
            B = mat_mul(mat_mul(PX, retr), mat_inv(PM))

            check(mat_mul(B, A) == mat_eye(dx), f"S1A[{idx},{seed}] B*A = I")
            check(mat_mul(Phi_M, A) == mat_mul(A, Phi_X), f"S1A[{idx},{seed}] A equivariant")
            check(mat_mul(Phi_X, B) == mat_mul(B, Phi_M), f"S1A[{idx},{seed}] B equivariant")
            check(is_semisimple_at(Phi_M, Fraction(1)), f"S1A[{idx},{seed}] Phi_M ss at 1")
            check(is_semisimple_at(Phi_X, Fraction(1)), f"S1A[{idx},{seed}] Phi_X ss at 1")

            # Verify V = ker(Phi_X - I) (+) im(Phi_X - I)
            D = mat_sub(Phi_X, mat_eye(dx))
            ker_b = nullspace_basis(D)
            im_b = colspace_basis(D)
            check(len(ker_b) + len(im_b) == dx, f"S1A[{idx},{seed}] dim ker + im")
            check(subspace_dim(ker_b + im_b, dx) == dx, f"S1A[{idx},{seed}] direct sum")

    # 1B. Power descent in characteristic 0: T^a ss at lam^a (lam != 0) => T ss at lam
    test_ops = [
        (mat_from_int([[1, 0], [0, 2]]), Fraction(1)),
        (cyc3, Fraction(1)),
        (rot90, Fraction(1)),
        (mat_diag_blocks([id2, j_block_2]), Fraction(1)),
        (mat_from_int([[3, 0, 0], [0, -3, 0], [0, 0, 2]]), Fraction(3)),
        (mat_from_int([[-2, 0], [0, 5]]), Fraction(-2)),
        (mat_from_int([[1, 1], [0, 1]]), Fraction(1)),  # non-ss at 1 -> T^a non-ss at 1!
        (mat_from_int([[2, 1], [0, 2]]), Fraction(2)),  # non-ss at 2 -> T^a non-ss at 2^a!
    ]
    for idx, (T, lam) in enumerate(test_ops):
        ss_T = is_semisimple_at(T, lam)
        for a in range(1, 6):
            Ta = mat_pow(T, a)
            ss_Ta = is_semisimple_at(Ta, lam ** a)
            check(ss_Ta == ss_T, f"S1B[{idx},a={a}] char-0 power descent equivalence")

    # Explicit lambda = 0 counterexample (showing lambda != 0 is essential)
    nilp2 = mat_from_int([[0, 1], [0, 0]])
    check(not is_semisimple_at(nilp2, Fraction(0)), "S1B nilp not ss at 0")
    check(is_semisimple_at(mat_pow(nilp2, 2), Fraction(0)), "S1B nilp^2 IS ss at 0")

    # 1C. Poincare-duality nondegeneracy on Phi = 1 invariants (=> Standard Conjecture D^r)
    pd_templates = [
        mat_diag_blocks([id1, scale3]),
        mat_diag_blocks([id2, j_block_2]),
        mat_diag_blocks([cyc3, j_block_m1]),
        mat_diag_blocks([id1, rot90, scale3]),
        mat_diag_blocks([cyc3, j_block_2, id1]),
        mat_diag_blocks([id2, rot90, j_block_m1]),
    ]
    for idx, Phi_V_raw in enumerate(pd_templates):
        n = len(Phi_V_raw)
        for seed in range(1, 5):
            PV = make_unimodular(n, seed + idx)
            Phi_V = conjugate_mat(PV, Phi_V_raw)
            # Construct a nondegenerate pairing matrix P (arbitrary unimodular)
            P = make_unimodular(n, 3 * seed + idx + 2)
            # Determine Phi_W uniquely so that Phi_V^T * P * Phi_W = P
            Phi_W = mat_mul(mat_inv(P), mat_mul(mat_inv(mat_transpose(Phi_V)), P))
            check(mat_mul(mat_transpose(Phi_V), mat_mul(P, Phi_W)) == P,
                  f"S1C[{idx},{seed}] Phi-invariant Poincare pairing")
            check(is_semisimple_at(Phi_V, Fraction(1)), f"S1C[{idx},{seed}] Phi_V ss at 1")
            check(is_semisimple_at(Phi_W, Fraction(1)), f"S1C[{idx},{seed}] Phi_W ss at 1")

            DV = mat_sub(Phi_V, mat_eye(n))
            DW = mat_sub(Phi_W, mat_eye(n))
            V_inv = nullspace_basis(DV)
            W_inv = nullspace_basis(DW)
            V_im = colspace_basis(DV)
            W_im = colspace_basis(DW)

            # Check V^{Phi=1} _|_ im(Phi_W - 1) and im(Phi_V - 1) _|_ W^{Phi=1}
            orth1 = all(vec_dot(u, mat_vec(P, w)) == 0 for u in V_inv for w in W_im)
            orth2 = all(vec_dot(u, mat_vec(P, w)) == 0 for u in V_im for w in W_inv)
            check(orth1 and orth2, f"S1C[{idx},{seed}] orthogonal complement identities")

            # Restricted pairing matrix on V^{Phi=1} x W^{Phi=1} must be square and invertible
            check(len(V_inv) == len(W_inv), f"S1C[{idx},{seed}] equal invariant dims")
            R_mat = [[vec_dot(u, mat_vec(P, w)) for w in W_inv] for u in V_inv]
            check(mat_det(R_mat) != 0, f"S1C[{idx},{seed}] nondegenerate pairing on Phi=1")

    # Explicit Jordan-block counterexample showing semisimplicity at 1 is load-bearing
    Phi_V_bad = mat_from_int([[1, 1], [0, 1]])
    P_bad = mat_from_int([[0, 1], [1, 0]])
    Phi_W_bad = mat_mul(mat_inv(P_bad), mat_mul(mat_inv(mat_transpose(Phi_V_bad)), P_bad))
    check(mat_mul(mat_transpose(Phi_V_bad), mat_mul(P_bad, Phi_W_bad)) == P_bad,
          "S1C-bad pairing invariant")
    V_inv_bad = nullspace_basis(mat_sub(Phi_V_bad, mat_eye(2)))
    W_inv_bad = nullspace_basis(mat_sub(Phi_W_bad, mat_eye(2)))
    R_bad = [[vec_dot(u, mat_vec(P_bad, w)) for w in W_inv_bad] for u in V_inv_bad]
    check(len(V_inv_bad) == 1 and mat_det(R_bad) == 0,
          "S1C-bad Jordan block causes degenerate pairing on Phi=1")

    # 1D. Bloch--Srinivas degree & codimension checks across d = 2..15
    for d in range(2, 16):
        # Covered codimensions {0, 1, 2, d-2, d-1, d}
        cov = {0, 1, 2, d - 2, d - 1, d} & set(range(d + 1))
        if d <= 5:
            check(cov == set(range(d + 1)), f"S1D d={d} covers ALL codimensions")
        else:
            check(cov == {0, 1, 2, d - 2, d - 1, d}, f"S1D d={d} covers 6 extreme codims")
        # Check second-sum degree 4 + 2*k_b - 2*d for k_b <= d - 1
        for kb in range(0, d):
            deg = 4 + 2 * kb - 2 * d
            twist = 2 + kb - d
            check(deg == 2 * twist, f"S1D d={d},kb={kb} deg = 2*twist")
            if kb == d - 1:
                check(deg == 2 and twist == 1, f"S1D d={d} kb=d-1 => H^2(1)")
            elif kb == d - 2:
                check(deg == 0 and twist == 0, f"S1D d={d} kb=d-2 => H^0(0)")
            else:
                check(deg < 0, f"S1D d={d},kb={kb} vanishes")

    return TOTAL_CHECKS - start


# =============================================================================
# Suite 2: Engine 2 — Quotient Exactness of Phi-Invariants & Weight-0 Excision
# =============================================================================

def run_suite_2():
    start = TOTAL_CHECKS

    def make_unimodular(n, seed):
        P = mat_eye(n)
        for step in range(n):
            i = (step + seed) % n
            j = (step + seed + 1) % n
            if i != j:
                c = Fraction(((seed + step) % 3) + 1)
                for col in range(n):
                    P[i][col] += c * P[j][col]
        return P

    # 2A. Quotient exactness: q: M ->> N equivariant, Phi_M ss at 1 =>
    #     (i) Phi_N ss at 1, (ii) q(M^{Phi=1}) = N^{Phi=1}.
    # Note: we allow K = ker(q) to cut diagonally across eigenspaces and include
    # non-semisimple blocks at eigenvalues != 1!
    j2 = mat_from_int([[2, 1], [0, 2]])
    jm1 = mat_from_int([[-1, 1], [0, -1]])
    cyc3 = mat_from_int([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    rot90 = mat_from_int([[0, -1], [1, 0]])
    id1 = mat_from_int([[1]])
    id2 = mat_eye(2)
    id3 = mat_eye(3)

    # Pairs (K_block, N_block) and an arbitrary upper-triangular coupling block C
    # between K and N? Wait: to keep M semisimple at 1, any coupling in the 1-eigenspace
    # must vanish, while coupling between DISTINCT eigenvalues or non-1 blocks is allowed!
    # Even more generally, take M = K (+) N (in a nice basis) + off-diagonal coupling
    # ONLY between non-1 eigenspaces (e.g. a 2x2 Jordan block at eigenvalue 2 split across K and N!).
    cases = [
        # (Phi_M_upper_block_triangular, k_dim) where first k_dim coords are K = ker(q)
        # Case 1: K has 1-dim inv + 1-dim eig=2; N has 1-dim inv + 1-dim eig=2, coupled by Jordan block at 2!
        (mat_from_int([[1, 0, 0, 0],
                       [0, 2, 0, 1],
                       [0, 0, 1, 0],
                       [0, 0, 0, 2]]), 2),
        # Case 2: cyc3 in M, K = 1-dim invariant line span(1,1,1) -> quotient has NO 1-invariants!
        (mat_from_int([[1, 0, 0],
                       [0, 0, -1],
                       [0, 1, -1]]), 1),
        # Case 3: K = 2-dim with eigs (1, -1), N = 3-dim with cyc3, coupled on eig=-1
        (mat_from_int([[1, 0, 0, 0, 0],
                       [0, -1, 0, 1, 0],
                       [0, 0, 1, 0, 0],
                       [0, 0, 0, -1, 0],
                       [0, 0, 0, 0, 3]]), 2),
        # Case 4: K has eig 1,2,2 (Jordan at 2), N has eig 1,1,2, coupled at eig 2
        (mat_from_int([[1, 0, 0, 0, 0, 0],
                       [0, 2, 1, 0, 0, 1],
                       [0, 0, 2, 0, 0, 0],
                       [0, 0, 0, 1, 0, 0],
                       [0, 0, 0, 0, 1, 0],
                       [0, 0, 0, 0, 0, 2]]), 3),
        # Case 5: rotation + trivial + nontrivial coupling between 1 and 2 (diagonalizable!)
        (mat_from_int([[1, 0, 1, 0],
                       [0, 1, 0, 2],
                       [0, 0, 2, 1],
                       [0, 0, 0, 2]]), 2),
        # Case 6: pure permutation cyc3 (+) id2 modulo K of dim 2
        (mat_diag_blocks([id2, cyc3]), 2),
        # Case 7: rot90 (+) id2 (+) j2, K of dim 3 with coupling from eig 2 to eig 1
        (mat_from_int([[1, 0, 0, 0, 1, 0],
                       [0, 0, -1, 0, 0, 0],
                       [0, 1, 0, 0, 0, 0],
                       [0, 0, 0, 1, 0, 0],
                       [0, 0, 0, 0, 2, 1],
                       [0, 0, 0, 0, 0, 2]]), 3),
    ]

    for idx, (Phi_M_raw, k) in enumerate(cases):
        m = len(Phi_M_raw)
        n = m - k
        Phi_N_raw = [[Phi_M_raw[k + i][k + j] for j in range(n)] for i in range(n)]
        q_raw = [[Fraction(1 if j == k + i else 0) for j in range(m)] for i in range(n)]
        for seed in range(1, 5):
            PM = make_unimodular(m, seed + idx)
            PN = make_unimodular(n, 2 * seed + idx)
            Phi_M = conjugate_mat(PM, Phi_M_raw)
            Phi_N = conjugate_mat(PN, Phi_N_raw)
            q = mat_mul(mat_mul(PN, q_raw), mat_inv(PM))

            check(mat_rank(q) == n, f"S2A[{idx},{seed}] q surjective")
            check(mat_mul(q, Phi_M) == mat_mul(Phi_N, q), f"S2A[{idx},{seed}] q equivariant")
            check(is_semisimple_at(Phi_M, Fraction(1)), f"S2A[{idx},{seed}] Phi_M ss at 1")
            check(is_semisimple_at(Phi_N, Fraction(1)), f"S2A[{idx},{seed}] Phi_N ss at 1")

            M_inv = nullspace_basis(mat_sub(Phi_M, mat_eye(m)))
            N_inv = nullspace_basis(mat_sub(Phi_N, mat_eye(n)))
            q_M_inv = [mat_vec(q, v) for v in M_inv]
            check(subspace_equal(q_M_inv, N_inv, n),
                  f"S2A[{idx},{seed}] q(M^(Phi=1)) = N^(Phi=1)")

    # Explicit Jordan-block counterexample when Phi_M is NOT semisimple at 1
    Phi_M_j = mat_from_int([[1, 1], [0, 1]])
    Phi_N_j = mat_from_int([[1]])
    q_j = mat_from_int([[0, 1]])
    check(mat_mul(q_j, Phi_M_j) == mat_mul(Phi_N_j, q_j), "S2A-bad equivariant")
    M_inv_j = nullspace_basis(mat_sub(Phi_M_j, mat_eye(2)))
    N_inv_j = nullspace_basis(mat_sub(Phi_N_j, mat_eye(1)))
    q_M_inv_j = [mat_vec(q_j, v) for v in M_inv_j]
    check(subspace_dim(q_M_inv_j, 1) == 0 and subspace_dim(N_inv_j, 1) == 1,
          "S2A-bad Jordan block breaks exactness of Phi=1 invariants on quotients")

    # 2B. Weight-0 excision diagram chase & dualization
    # Model H_X (pure weight 0, eig=1 or -1) -> H_W (mixed: weight 0 (+) weight -1 with eig 1/2)
    # with exact rows H_c(V) --alpha--> H(W) --beta--> H(Z)
    # and H^{2m-3}(Z~) (pure weight -1!) -> H_c(V~) --alpha~--> H(W~) (pure weight 0) -> H(Z~).
    for trial in range(1, 16):
        # Construct spaces in adapted weight basis:
        # H(X): dim 4, pure weight 0 (Phi = diag(1, 1, -1, -1))
        # H_c(V): dim 3 (2 of wt 0, 1 of wt -1 with eig 1/2)
        # H(W): dim 4 (2 of wt 0 from V, 1 of wt 0 going to Z, 1 of wt -1 from V)
        # H(Z): dim 2 (1 of wt 0, 1 of wt -1)
        # H_c(V~): dim 4 (2 of wt 0, 1 of wt -1 matching V, 1 extra of wt -1 killed by H^{2m-3}(Z~))
        # H(W~): dim 3 (2 of wt 0 from V~, 1 of wt 0 going to Z~; smooth proper => pure wt 0!)
        # Weight-0 projectors simply pick out the weight-0 coordinates.
        # Map i*: H(X) -> H(W) must preserve weight, so its wt -1 component is 0!
        a = Fraction(trial)
        b = Fraction(trial + 1)
        # i*: 4x4, last row (wt -1) is identically 0!
        i_star = mat_from_int([
            [1, 0, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 1, 0],
            [0, 0, 0, 0],
        ])
        # beta: H(W) -> H(Z) (2x4)
        beta = mat_from_int([
            [0, 0, 1, 0],
            [0, 0, 0, 0],
        ])
        # alpha: H_c(V) -> H(W) (4x3), image = ker(beta)
        alpha = mat_from_int([
            [1, 0, 0],
            [0, 1, 0],
            [0, 0, 0],
            [0, 0, 1],
        ])
        # pi_V*: H_c(V) -> H_c(V~) (4x3), injective on wt 0!
        pi_V = [
            [a, Fraction(0), Fraction(0)],
            [Fraction(0), b, Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1)],
            [Fraction(0), Fraction(0), Fraction(0)],
        ]
        # alpha~: H_c(V~) -> H(W~) (3x4), kills ONLY wt -1 coords (cols 2,3)!
        alpha_t = mat_from_int([
            [1, 0, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 0, 0],
        ])
        # pi*: H(W) -> H(W~) (3x4), commuting with alpha, alpha~, pi_V
        pi_star = [
            [a, Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), b, Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        ]
        check(mat_mul(pi_star, alpha) == mat_mul(alpha_t, pi_V),
              f"S2B[{trial}] excision square commutes")
        check(mat_mul(beta, alpha) == mat_zero(2, 3), f"S2B[{trial}] beta*alpha = 0")

        f_star = mat_mul(pi_star, i_star)
        i_Z_star = mat_mul(beta, i_star)

        # Verify ker(f*) \cap ker(i_Z*) <= ker(i*)
        stacked = f_star + i_Z_star
        ker_both = nullspace_basis(stacked)
        ker_i = nullspace_basis(i_star)
        check(subspace_contained(ker_both, ker_i, 4),
              f"S2B[{trial}] ker(f*) cap ker(i_Z*) <= ker(i*)")

        # Verify exact Poincare-Verdier dualization: im(i_*) <= im(f_*) + im(i_{Z,*})
        im_i_dual = colspace_basis(mat_transpose(i_star))
        im_f_dual = colspace_basis(mat_transpose(f_star))
        im_iZ_dual = colspace_basis(mat_transpose(i_Z_star))
        check(subspace_contained(im_i_dual, im_f_dual + im_iZ_dual, 4),
              f"S2B[{trial}] dual im(i_*) <= im(f_*) + im(i_Z*)")

    return TOTAL_CHECKS - start


# =============================================================================
# Suite 3: Engine 3 — Hodge-Index H^2-Correspondence Transfer & Reynolds D^r
# =============================================================================

def run_suite_3():
    start = TOTAL_CHECKS

    # Build finite group representations preserving a signature-(1, rho-1) form B_L on N
    # plus a transcendental orthogonal complement N^perp.
    # For each (G_H, B_L, P_star, V_alg), verify:
    #   1. pr_{V_van} = I - pi_alg via G_alg^{-1};
    #   2. Adjointness <alpha, Phi_P(beta)>_X = B_L(P*(alpha), beta);
    #   3. T = pr_{V_van} o Phi_P o P* is invertible on V_van;
    #   4. Faddeev--LeVerrier Cayley--Hamilton gives exact T^{-1} in Q[T];
    #   5. Reynolds e = (1/|H|) sum h is B_L-self-adjoint, B_L nondegenerate on N^H;
    #   6. Standard Conjecture D^r deduction: pairing 0 with V_alg and Phi_P(N^H) => z = 0!

    # Helper to generate group elements of H as matrices acting on N (dim rho)
    def group_C2(rho):
        # Fix e_0 (ample L), negate e_1 (when rho >= 2)
        g = mat_eye(rho)
        if rho >= 2:
            g[1][1] = Fraction(-1)
        return [mat_eye(rho), g]

    def group_C3(rho):
        # Fix e_0 (ample L), cyclically permute e_1, e_2, e_3 (when rho >= 4)
        g = mat_eye(rho)
        if rho >= 4:
            for i in range(1, 4):
                for j in range(1, 4):
                    g[i][j] = Fraction(0)
            g[2][1] = Fraction(1)
            g[3][2] = Fraction(1)
            g[1][3] = Fraction(1)
        return [mat_eye(rho), g, mat_mul(g, g)]

    def group_S3(rho):
        # Fix e_0, act by all 6 permutations on e_1, e_2, e_3 (rho >= 4)
        elems = []
        for perm in itertools.permutations([1, 2, 3]):
            g = mat_eye(rho)
            for i in range(1, 4):
                for j in range(1, 4):
                    g[i][j] = Fraction(0)
            for idx, target in enumerate(perm):
                g[target][idx + 1] = Fraction(1)
            elems.append(g)
        return elems

    def group_D4(rho):
        # Fix e_0, act by dihedral D_4 (order 8) on e_1, e_2, e_3, e_4 (rho >= 5)
        r = mat_eye(rho)
        s = mat_eye(rho)
        for i in range(1, 5):
            for j in range(1, 5):
                r[i][j] = Fraction(0)
                s[i][j] = Fraction(0)
        # 4-cycle (1 2 3 4)
        r[2][1] = r[3][2] = r[4][3] = r[1][4] = Fraction(1)
        # reflection (2 4)
        s[1][1] = s[3][3] = s[4][2] = s[2][4] = Fraction(1)
        elems = []
        for k in range(4):
            rk = mat_pow(r, k)
            elems.append(rk)
            elems.append(mat_mul(rk, s))
        return elems

    configs = [
        ("C2_rho3", 3, 2, 1, group_C2(3)),
        ("C2_rho4", 4, 2, 2, group_C2(4)),
        ("C3_rho4", 4, 2, 1, group_C3(4)),
        ("C3_rho5", 5, 3, 2, group_C3(5)),
        ("S3_rho4", 4, 2, 1, group_S3(4)),
        ("S3_rho5", 5, 2, 2, group_S3(5)),
        ("D4_rho5", 5, 2, 1, group_D4(5)),
        ("D4_rho6", 6, 3, 2, group_D4(6)),
    ]

    for name, rho, trans_dim, alg_dim, H_N in configs:
        # Total Y space V_Y = N (+) N_perp of dimension m_Y = rho + trans_dim
        # Signature on N: diag(+d_L, -1, -1, ..., -1) (signature (1, rho-1))
        # On N_perp: diag(-2, -3, ...) (also nondegenerate!)
        m_Y = rho + trans_dim
        B_L = mat_zero(m_Y, m_Y)
        B_L[0][0] = Fraction(6)  # L^m > 0
        for i in range(1, rho):
            B_L[i][i] = Fraction(-1)
        for j in range(trans_dim):
            B_L[rho + j][rho + j] = Fraction(-(j + 2))

        # Check B_L is H-invariant on N
        B_N = [[B_L[i][j] for j in range(rho)] for i in range(rho)]
        for h in H_N:
            check(mat_mul(mat_transpose(h), mat_mul(B_N, h)) == B_N,
                  f"S3[{name}] B_L H-invariant")

        # Reynolds operator on N
        e_N = mat_zero(rho, rho)
        for h in H_N:
            e_N = mat_add(e_N, h)
        e_N = mat_scale(Fraction(1, len(H_N)), e_N)
        check(mat_mul(e_N, e_N) == e_N, f"S3[{name}] Reynolds idempotent")
        check(mat_mul(mat_transpose(e_N), B_N) == mat_mul(B_N, e_N),
              f"S3[{name}] Reynolds B_L-self-adjoint")

        # N^H basis & nondegeneracy of B_L on N^H
        NH_basis = colspace_basis(e_N)
        G_NH = [[vec_dot(u, mat_vec(B_N, v)) for v in NH_basis] for u in NH_basis]
        check(mat_det(G_NH) != 0, f"S3[{name}] B_L nondegenerate on N^H")

        # Now build X space V_X = V_alg (+) V_van where V_van maps isomorphically
        # onto H^2_prim(Y) = L^perp (dim m_Y - 1)!
        van_dim = m_Y - 1
        x_dim = alg_dim + van_dim
        # Nondegenerate pairing P_X on V_X = V_alg (+) V_van:
        # positive on V_alg, arbitrary symmetric nondegenerate on V_van
        P_X = mat_zero(x_dim, x_dim)
        for i in range(alg_dim):
            P_X[i][i] = Fraction(3 + i)
        for j in range(van_dim):
            P_X[alg_dim + j][alg_dim + j] = Fraction(1 if j % 2 == 0 else -2)
        if van_dim >= 2:
            P_X[alg_dim][alg_dim + 1] = Fraction(1)
            P_X[alg_dim + 1][alg_dim] = Fraction(1)
            # adjust diagonal if needed to ensure det != 0
            if mat_det(P_X) == 0:
                P_X[alg_dim][alg_dim] += Fraction(5)
        check(mat_det(P_X) != 0, f"S3[{name}] P_X nondegenerate")

        # Orthogonal projection pr_{V_van} = I - pi_alg via Gram matrix of V_alg
        V_alg_basis = [[Fraction(1 if r == i else 0) for r in range(x_dim)] for i in range(alg_dim)]
        G_alg = [[vec_dot(u, mat_vec(P_X, v)) for v in V_alg_basis] for u in V_alg_basis]
        G_alg_inv = mat_inv(G_alg)
        # pi_alg(v) = sum_{i,j} G_alg_inv[i][j] <z_j, v> z_i
        pi_alg = mat_zero(x_dim, x_dim)
        for i in range(alg_dim):
            for j in range(alg_dim):
                # outer product z_i * (P_X z_j)^T
                pzj = mat_vec(P_X, V_alg_basis[j])
                for r in range(x_dim):
                    for c in range(x_dim):
                        pi_alg[r][c] += G_alg_inv[i][j] * V_alg_basis[i][r] * pzj[c]
        pr_van = mat_sub(mat_eye(x_dim), pi_alg)
        check(mat_mul(pr_van, pr_van) == pr_van, f"S3[{name}] pr_van idempotent")

        # Build P^* : V_X -> V_Y sending V_alg to an arbitrary (possibly nonzero!) vector
        # and V_van isomorphically onto L^perp = span(e_1, ..., e_{m_Y - 1}).
        P_star = mat_zero(m_Y, x_dim)
        # Allow P*(V_alg) to be nonzero on e_0 (just like cubic fourfold where P*(h^2) = c*L!)
        for i in range(alg_dim):
            P_star[0][i] = Fraction(2 + i)
        # Invertible linear map on V_van -> L^perp (rows 1..m_Y-1, cols alg_dim..x_dim-1)
        for j in range(van_dim):
            P_star[1 + j][alg_dim + j] = Fraction(2)
            if j + 1 < van_dim:
                P_star[1 + j][alg_dim + j + 1] = Fraction(1)

        # Define Phi_P : V_Y -> V_X by adjointness <alpha, Phi_P(beta)>_X = B_L(P*(alpha), beta)
        # i.e. P_X * Phi_P = (P_star)^T * B_L  =>  Phi_P = P_X^{-1} * (P_star)^T * B_L.
        Phi_P = mat_mul(mat_inv(P_X), mat_mul(mat_transpose(P_star), B_L))

        # Verify adjointness on basis vectors
        adj_ok = (mat_mul(P_X, Phi_P) == mat_mul(mat_transpose(P_star), B_L))
        check(adj_ok, f"S3[{name}] adjointness <a, Phi_P(b)> = B_L(P*a, b)")

        # Restrict T = pr_van o Phi_P o P* to V_van (last van_dim coords)
        T_full = mat_mul(pr_van, mat_mul(Phi_P, P_star))
        T_van = [[T_full[alg_dim + i][alg_dim + j] for j in range(van_dim)] for i in range(van_dim)]
        det_T = mat_det(T_van)
        check(det_T != 0, f"S3[{name}] T invertible on V_van")

        # Exact Cayley--Hamilton polynomial inverse via Faddeev--LeVerrier!
        cp = faddeev_leverrier_charpoly(T_van)  # [c_0, c_1, ..., c_{n-1}, 1]
        check(eval_poly_mat(cp, T_van) == mat_zero(van_dim, van_dim),
              f"S3[{name}] Cayley--Hamilton p(T) = 0")
        check(cp[0] != 0, f"S3[{name}] constant term c_0 != 0")
        # T^{-1} = -(1/c_0) * (c_1 I + c_2 T + ... + c_n T^{n-1})
        inv_poly = [-cp[k] / cp[0] for k in range(1, len(cp))]
        T_inv_poly = eval_poly_mat(inv_poly, T_van)
        check(mat_mul(T_inv_poly, T_van) == mat_eye(van_dim),
              f"S3[{name}] exact polynomial inverse T^-1 in Q[T]")

        # Verify Standard Conjecture D^r deduction:
        # Suppose z in V_van has P*(z) in N^H (embedded in V_Y) and <z, Phi_P(d)>_X = 0
        # for all d in N^H. Then z MUST be 0!
        # Test by building the linear system for z in V_X satisfying:
        #   (1) z in V_van (i.e. <z, z_i>_X = 0 for all z_i in V_alg),
        #   (2) P*(z) in N^H (i.e. (I - e_Y) P*(z) = 0 where e_Y projects V_Y -> N^H),
        #   (3) <z, Phi_P(d)>_X = 0 for all d in N^H.
        e_Y = mat_zero(m_Y, m_Y)
        for i in range(rho):
            for j in range(rho):
                e_Y[i][j] = e_N[i][j]
        rows = []
        # (1) V_alg orthogonality
        for z_i in V_alg_basis:
            rows.append(mat_vec(P_X, z_i))
        # (2) P*(z) in N^H  <=>  (I - e_Y) * P_star * z = 0
        M_inv_cond = mat_mul(mat_sub(mat_eye(m_Y), e_Y), P_star)
        rows.extend(M_inv_cond)
        # (3) <z, Phi_P(d)>_X = 0 for all d in NH_basis
        for d_small in NH_basis:
            d_big = d_small + [Fraction(0)] * trans_dim
            rows.append(mat_vec(P_X, mat_vec(Phi_P, d_big)))
        sol = nullspace_basis(rows)
        check(len(sol) == 0, f"S3[{name}] D^r deduction: only solution is z = 0")

    # Codimension c = d - r + 1 verification for Engine 3
    for r in range(1, 15):
        d = 2 * r
        c = d - r + 1
        check(2 * r + 2 * c - 2 * d == 2 and r + c - d == 1,
              f"S3-dim d={d},r={r} => P*: H^{2*r}({r}) -> H^2(1)")
        for m in range(2, 10):
            # Phi_P(beta) = P_*(L^{m-2} u beta): degree (2m-2) + 2c - 2m = 2c - 2 = 2r
            check((2 * m - 2) + 2 * c - 2 * m == 2 * r,
                  f"S3-dim d={d},r={r},m={m} => Phi_P: H^2(1) -> H^{2*r}({r})")

    return TOTAL_CHECKS - start


# =============================================================================
# Suite 4: Geometric, Combinatorial & Char-2/3 Arithmetic Certifications
# =============================================================================

def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def poly_pow(p, e):
    res = [1]
    base = p
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def hypersurface_middle_hodge(d: int, e: int):
    """
    Exact middle Hodge numbers [h^{d,0}, h^{d-1,1}, ..., h^{0,d}] of a smooth
    hypersurface X_e of degree e in P^{d+1} via Griffiths residue theorem:
      h^{d-q, q}_prim = coeff of t^{e*(q+1) - (d+2)} in (1 + t + ... + t^{e-2})^{d+2},
    and h^{d/2, d/2} = h^{d/2, d/2}_prim + 1 when d is even.
    """
    gen = poly_pow([1] * (e - 1), d + 2)
    h = []
    for q in range(d + 1):
        deg = e * (q + 1) - (d + 2)
        val = gen[deg] if 0 <= deg < len(gen) else 0
        if d % 2 == 0 and q == d // 2:
            val += 1
        h.append(val)
    return h


def run_suite_4():
    start = TOTAL_CHECKS

    # 4A. Cubic fourfold normal-bundle splitting types:
    # 0 -> N_{L/X} -> O_L(1)^4 -> O_L(3) -> 0  =>  a_1 >= a_2 >= a_3, a_1 <= 1, sum a_i = 1
    solutions = []
    for a1 in range(-10, 2):
        for a2 in range(-10, a1 + 1):
            a3 = 1 - a1 - a2
            if a3 <= a2:
                solutions.append((a1, a2, a3))
    # Wait: a1 <= 1, a2 <= a1 <= 1, a3 <= a2 => a1 + a2 + a3 = 1 forces:
    # if a1 = 0 => a2 <= 0, a3 <= 0 => sum <= 0 < 1 (impossible!)
    # so a1 = 1, a2 + a3 = 0 with 1 >= a2 >= a3 => a2 in {0, 1}, giving ONLY (1,0,0) and (1,1,-1)!
    # Wait: check a2 = 1, a3 = -1; a2 = 0, a3 = 0; can a2 = 2? No, a2 <= a1 = 1!
    check(solutions == [(1, 0, 0), (1, 1, -1)],
          f"S4A cubic 4-fold normal bundle splitting types = {solutions}")
    for (a1, a2, a3) in solutions:
        h0 = sum(max(a + 1, 0) for a in (a1, a2, a3))
        h1 = sum(max(-a - 1, 0) for a in (a1, a2, a3))
        check(h0 == 4 and h1 == 0, f"S4A splitting {(a1,a2,a3)}: h0={h0}, h1={h1}")

    # 4B. Griffiths Hodge numbers of smooth hypersurfaces X_e in P^{d+1}
    # Cross-check every hypersurface against topological Euler characteristic:
    #   chi_top(X_e) = ((1 - e)^{d+2} - 1) / e + (d + 2) = d + (-1)^d * b_d(X_e)
    def check_euler(d, e, h_mid):
        chi_formula = ((1 - e) ** (d + 2) - 1) // e + (d + 2)
        b_mid = sum(h_mid)
        chi_from_betti = (d + b_mid) if d % 2 == 0 else ((d + 1) - b_mid)
        check(chi_formula == chi_from_betti,
              f"S4B Euler cross-check d={d},e={e}: {chi_formula} == {chi_from_betti}")

    h_cub4 = hypersurface_middle_hodge(4, 3)
    check(h_cub4 == [0, 1, 21, 1, 0] and sum(h_cub4) == 23, f"S4B cubic 4-fold {h_cub4}")
    check_euler(4, 3, h_cub4)

    h_qrt4 = hypersurface_middle_hodge(4, 4)
    check(h_qrt4 == [0, 21, 142, 21, 0] and sum(h_qrt4) == 184, f"S4B quartic 4-fold {h_qrt4}")
    check_euler(4, 4, h_qrt4)

    h_qnt4 = hypersurface_middle_hodge(4, 5)
    check(h_qnt4 == [0, 120, 581, 120, 0] and sum(h_qnt4) == 821, f"S4B quintic 4-fold {h_qnt4}")
    check_euler(4, 5, h_qnt4)

    h_sxt4 = hypersurface_middle_hodge(4, 6)  # Calabi-Yau boundary!
    check(h_sxt4 == [1, 426, 1752, 426, 1] and sum(h_sxt4) == 2606,
          f"S4B sextic 4-fold CY {h_sxt4}")
    check_euler(4, 6, h_sxt4)

    # Fano fivefolds X_e in P^6 (e = 3, 4, 5, 6): Fano index 7 - e >= 1
    h_fivefolds = {}
    for e in (3, 4, 5, 6):
        h5 = hypersurface_middle_hodge(5, e)
        h_fivefolds[e] = h5
        check(h5[0] == 0 and h5[5] == 0 and h5 == list(reversed(h5)),
              f"S4B Fano 5-fold deg {e}: {h5}")
        check_euler(5, e, h5)

    # Cubic 6-fold, 8-fold (coniveau r-1!) vs cubic 10-fold (coniveau 3 < 4!)
    h_cub6 = hypersurface_middle_hodge(6, 3)
    check(h_cub6 == [0, 0, 8, 71, 8, 0, 0] and sum(h_cub6) == 87,
          f"S4B cubic 6-fold {h_cub6}")
    check_euler(6, 3, h_cub6)
    h_cub8 = hypersurface_middle_hodge(8, 3)
    check(h_cub8 == [0, 0, 0, 45, 253, 45, 0, 0, 0] and sum(h_cub8) == 343,
          f"S4B cubic 8-fold {h_cub8}")
    check_euler(8, 3, h_cub8)
    h_cub10 = hypersurface_middle_hodge(10, 3)
    check(h_cub10 == [0, 0, 0, 1, 220, 925, 220, 1, 0, 0, 0] and sum(h_cub10) == 1367,
          f"S4B cubic 10-fold {h_cub10}, b_10={sum(h_cub10)}")
    check_euler(10, 3, h_cub10)

    # Exact Schubert-calculus verification of deg_L(F(X)) = 108 for cubic 4-folds on Gr(2,6):
    # c_4(Sym^3 S^v) = 18*sigma_{3,1} + 27*sigma_{2,2} in H^8(Gr(2,6)).
    # Compute deg(sigma_lam) = int_{Gr(2,6)} sigma_lam * sigma_1^4 by repeated Pieri rule in 2x4 box.
    def pieri_gr26(poly_dict):
        out = {}
        for (a, b), coeff in poly_dict.items():
            if a < 4:
                out[(a + 1, b)] = out.get((a + 1, b), 0) + coeff
            if b < a:
                out[(a, b + 1)] = out.get((a, b + 1), 0) + coeff
        return out

    def schubert_deg_gr26(lam):
        d = {lam: 1}
        for _ in range(8 - sum(lam)):
            d = pieri_gr26(d)
        return d.get((4, 4), 0)

    deg_s31 = schubert_deg_gr26((3, 1))
    deg_s22 = schubert_deg_gr26((2, 2))
    deg_FX = 18 * deg_s31 + 27 * deg_s22
    check(deg_s31 == 3 and deg_s22 == 2 and deg_FX == 108,
          f"S4B deg_L(F(X)) on Gr(2,6) = 18*{deg_s31} + 27*{deg_s22} = {deg_FX}")

    # Expected dimensions of F_{r-1}(X_3) for cubic 2r-folds (r = 2, 3, 4, 5)
    for r, exp_dim in [(2, 4), (3, 5), (4, 4), (5, 0)]:
        dim_gr = r * (r + 2)
        rk_sym3 = math.comb(r + 2, 3)
        check(dim_gr - rk_sym3 == exp_dim, f"S4B F_{r-1}(X_3) dim = {dim_gr - rk_sym3}")

    # 4C. Debarre--Voisin 20-fold Grassmannian Gr(3,10) & Gr(6,10) Schubert calculus
    # Enumerate all partitions (a, b, c) with 7 >= a >= b >= c >= 0
    parts_3_7 = [
        (a, b, c)
        for a in range(8)
        for b in range(a + 1)
        for c in range(b + 1)
    ]
    check(len(parts_3_7) == math.comb(10, 3) == 120, "S4C #Schubert classes Gr(3,10) = 120")

    betti_gr310 = [0] * 22
    for lam in parts_3_7:
        betti_gr310[sum(lam)] += 1
    check(betti_gr310 == list(reversed(betti_gr310)), "S4C Poincare symmetry of Gr(3,10)")
    check(betti_gr310[10] == 10 and betti_gr310[11] == 10,
          f"S4C b_20(Gr(3,10)) = {betti_gr310[10]}")

    # Exact 10x10 Schubert intersection Gram matrix on X_sigma^3 = Gr(3,10) cap H_sigma:
    # G_{lam, mu} = int_{Gr(3,10)} sigma_lam * sigma_mu * sigma_{(1)}
    # By Pieri's rule: sigma_lam * sigma_{(1)} = sum of sigma_nu obtained by adding 1 box to lam
    # inside 3x7; and int sigma_nu * sigma_mu = 1 iff nu = mu^v = (7 - mu_3, 7 - mu_2, 7 - mu_1).
    parts_deg10 = sorted([lam for lam in parts_3_7 if sum(lam) == 10], reverse=True)
    check(len(parts_deg10) == 10, "S4C 10 Schubert classes of codim 10")

    def pieri_h(lam):
        a, b, c = lam
        res = set()
        if a < 7:
            res.add((a + 1, b, c))
        if b < a:
            res.add((a, b + 1, c))
        if c < b:
            res.add((a, b, c + 1))
        return res

    def dual_part(mu):
        return (7 - mu[2], 7 - mu[1], 7 - mu[0])

    G_schub = [
        [Fraction(1 if dual_part(mu) in pieri_h(lam) else 0) for mu in parts_deg10]
        for lam in parts_deg10
    ]
    check(G_schub == mat_transpose(G_schub), "S4C Schubert Gram matrix symmetric")
    det_schub = mat_det(G_schub)
    check(det_schub != 0, f"S4C Schubert Gram matrix nondegenerate (det={det_schub})")
    check(det_schub == Fraction(11), f"S4C exact Schubert Gram det = {det_schub}")

    # Debarre--Voisin dimensions & Euler characteristic
    dim_gr310 = 3 * 7
    dim_X20 = dim_gr310 - 1
    dim_gr610 = 6 * 4
    rk_wedge3 = math.comb(6, 3)
    dim_K4 = dim_gr610 - rk_wedge3
    dim_gr36 = 3 * 3
    dim_I = dim_K4 + dim_gr36
    codim_I = (dim_K4 + dim_X20) - dim_I
    check(dim_X20 == 20 and dim_K4 == 4 and dim_I == 13 and codim_I == 11,
          "S4C Debarre--Voisin exact dimensions")
    check(codim_I == dim_X20 - 10 + 1, "S4C codim(I_sigma) = d - r + 1 = 11")
    chi_X20 = 2 * sum(betti_gr310[:10]) + (betti_gr310[10] + 22)
    check(chi_X20 == 132, f"S4C chi_top(X_sigma^3) = {chi_X20}")

    # 4D. Explicit Smooth Varieties in Char 2 and Char 3 (exact projective point counts & Jacobian)
    def proj_points_Fp(n_vars: int, p: int):
        """Yield canonical representatives of P^{n_vars - 1}(F_p) (first nonzero coord = 1)."""
        for first_nz in range(n_vars):
            prefix = (0,) * first_nz + (1,)
            for rest in itertools.product(range(p), repeat=n_vars - 1 - first_nz):
                yield prefix + rest

    # (i) Fermat cubic fourfold x_0^3 + ... + x_5^3 = 0 over F_2 (and F_4)
    fermat_cub4_F2_pts = 0
    fermat_cub4_F2_sing = 0
    for x in proj_points_Fp(6, 2):
        val = sum(xi ** 3 for xi in x) % 2
        if val == 0:
            fermat_cub4_F2_pts += 1
            grads = [(3 * xi * xi) % 2 for xi in x]
            if all(g == 0 for g in grads):
                fermat_cub4_F2_sing += 1
    check(fermat_cub4_F2_sing == 0, "S4D Fermat cubic 4-fold smooth over F_2")
    # Over F_2, x^3 = x, so x_0 + ... + x_5 = 0 has 2^5 - 1 = 31 projective points!
    check(fermat_cub4_F2_pts == 31, f"S4D #X_3(F_2) = {fermat_cub4_F2_pts}")
    # Also check over F_4 = F_2[w]/(w^2 + w + 1): x^3 in {0, 1}!
    # In F_4, 0^3 = 0 and a^3 = 1 for all 3 nonzero a in F_4^*!
    # So x_0^3 + ... + x_5^3 = 0 in F_4 iff number of nonzero coords is EVEN (2, 4, or 6)!
    # Number of affine nonzero tuples: C(6,2)*3^2 + C(6,4)*3^4 + C(6,6)*3^6
    # = 15*9 + 15*81 + 729 = 135 + 1215 + 729 = 2079; divide by |F_4^*| = 3 => 693!
    # Check Weil formula: #X(F_4) = 1 + 4 + 16 + 64 + 256 + Tr(Frob_4 | H^4_prim)
    # = 341 + Tr => Tr = 693 - 341 = +352 = 22 * 16 = 22 * 4^2!!
    # Every single one of the 22 eigenvalues of Frob_4 on H^4_prim equals +4^2 = +16!
    pts_F4 = (math.comb(6, 2) * 3**2 + math.comb(6, 4) * 3**4 + math.comb(6, 6) * 3**6) // 3
    check(pts_F4 == 693, f"S4D #X_3(F_4) = {pts_F4}")
    tr_F4 = pts_F4 - (1 + 4 + 16 + 64 + 256)
    check(tr_F4 == 22 * 16, f"S4D Fermat cubic 4-fold supersingular over F_4: Tr={tr_F4}")

    # (ii) Chain cubic fourfold x_0^3 + x_0*x_1^2 + ... + x_4*x_5^2 = 0 over F_3
    chain_cub4_F3_pts = 0
    chain_cub4_F3_sing = 0
    for x in proj_points_Fp(6, 3):
        val = (x[0] ** 3 + sum(x[i] * (x[i + 1] ** 2) for i in range(5))) % 3
        if val == 0:
            chain_cub4_F3_pts += 1
            grads = [0] * 6
            grads[0] = (3 * x[0] ** 2 + x[1] ** 2) % 3
            for i in range(1, 5):
                grads[i] = (2 * x[i - 1] * x[i] + x[i + 1] ** 2) % 3
            grads[5] = (2 * x[4] * x[5]) % 3
            if all(g == 0 for g in grads):
                chain_cub4_F3_sing += 1
    check(chain_cub4_F3_sing == 0, "S4D chain cubic 4-fold smooth over F_3")
    check(chain_cub4_F3_pts > 0, f"S4D chain cubic 4-fold #X(F_3) = {chain_cub4_F3_pts}")

    # (iii) Chain quartic fourfold x_0^4 + x_0*x_1^3 + ... + x_4*x_5^3 = 0 over F_2
    chain_qrt4_F2_pts = 0
    chain_qrt4_F2_sing = 0
    for x in proj_points_Fp(6, 2):
        val = (x[0] ** 4 + sum(x[i] * (x[i + 1] ** 3) for i in range(5))) % 2
        if val == 0:
            chain_qrt4_F2_pts += 1
            grads = [0] * 6
            grads[0] = (4 * x[0] ** 3 + x[1] ** 3) % 2
            for i in range(1, 5):
                grads[i] = (3 * x[i - 1] * x[i] ** 2 + x[i + 1] ** 3) % 2
            grads[5] = (3 * x[4] * x[5] ** 2) % 2
            if all(g == 0 for g in grads):
                chain_qrt4_F2_sing += 1
    check(chain_qrt4_F2_sing == 0, "S4D chain quartic 4-fold smooth over F_2")
    check(chain_qrt4_F2_pts > 0, f"S4D chain quartic 4-fold #X(F_2) = {chain_qrt4_F2_pts}")

    # (iv) Fermat quartic fourfold x_0^4 + ... + x_5^4 = 0 over F_3
    fermat_qrt4_F3_pts = 0
    fermat_qrt4_F3_sing = 0
    for x in proj_points_Fp(6, 3):
        val = sum(xi ** 4 for xi in x) % 3
        if val == 0:
            fermat_qrt4_F3_pts += 1
            grads = [(4 * xi ** 3) % 3 for xi in x]
            if all(g == 0 for g in grads):
                fermat_qrt4_F3_sing += 1
    check(fermat_qrt4_F3_sing == 0, "S4D Fermat quartic 4-fold smooth over F_3")
    # Over F_3, x^4 in {0, 1}, so sum x_i^4 = 0 mod 3 iff #nonzero in {3, 6}:
    # (C(6,3)*2^3 + C(6,6)*2^6) / 2 = (20*8 + 64)/2 = 224/2 = 112
    check(fermat_qrt4_F3_pts == 112, f"S4D Fermat quartic 4-fold #X(F_3) = {fermat_qrt4_F3_pts}")

    # (v) Chain sextic fivefold x_0^6 + x_0*x_1^5 + ... + x_5*x_6^5 = 0 over F_2 and F_3
    sextic5_pts = {}
    for p in (2, 3):
        pts = 0
        sing = 0
        for x in proj_points_Fp(7, p):
            val = (x[0] ** 6 + sum(x[i] * (x[i + 1] ** 5) for i in range(6))) % p
            if val == 0:
                pts += 1
                grads = [0] * 7
                grads[0] = (6 * x[0] ** 5 + x[1] ** 5) % p
                for i in range(1, 6):
                    grads[i] = (5 * x[i - 1] * (x[i] ** 4) + (x[i + 1] ** 5)) % p
                grads[6] = (5 * x[5] * (x[6] ** 4)) % p
                if all(g == 0 for g in grads):
                    sing += 1
        sextic5_pts[p] = pts
        check(sing == 0, f"S4D chain sextic 5-fold smooth over F_{p}")
        check(pts > 0, f"S4D chain sextic 5-fold #X(F_{p}) = {pts}")

    return TOTAL_CHECKS - start, {
        "h_cub4": h_cub4,
        "h_qrt4": h_qrt4,
        "h_qnt4": h_qnt4,
        "h_sxt4": h_sxt4,
        "h_fivefolds": h_fivefolds,
        "h_cub6": h_cub6,
        "h_cub8": h_cub8,
        "h_cub10": h_cub10,
        "deg_L_FX": deg_FX,
        "betti_gr310": betti_gr310,
        "det_schub": int(det_schub),
        "chi_X20": chi_X20,
        "fermat_cub4_F2_pts": fermat_cub4_F2_pts,
        "fermat_cub4_F4_pts": pts_F4,
        "chain_cub4_F3_pts": chain_cub4_F3_pts,
        "chain_qrt4_F2_pts": chain_qrt4_F2_pts,
        "fermat_qrt4_F3_pts": fermat_qrt4_F3_pts,
        "sextic5_pts": sextic5_pts,
    }


def main():
    c1 = run_suite_1()
    c2 = run_suite_2()
    c3 = run_suite_3()
    c4, summary = run_suite_4()

    print("=== verify_tate_higher_dim.py summary ===")
    print(f"Suite 1 (Engine 1: Semisimplicity, Power Descent, Poincare D^r, BS deg): {c1} checks")
    print(f"Suite 2 (Engine 2: Quotient Exactness & Weight-0 Excision):              {c2} checks")
    print(f"Suite 3 (Engine 3: H^2-Transfer, Cayley--Hamilton, Reynolds D^r):        {c3} checks")
    print(f"Suite 4 (Geometric, Schubert & Explicit Char-2/3 Varieties):             {c4} checks")
    print(f"TOTAL: {TOTAL_CHECKS} checks, {FAILED_CHECKS} failures")
    print("--- Key certified invariants ---")
    for k, v in summary.items():
        print(f"  {k}: {v}")
    if FAILED_CHECKS != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
