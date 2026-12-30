#!/usr/bin/env python3
"""
Independent computational verification of ADOMAH v2.0 Theorems 5-8.

Verifies from scratch (independent of the Lean 4 formalization):
  - Theorem 5a-5c: Odd-dimensional cubical tower S_{2m}^{(2q+1)} (d = 2q + 1),
    exact zone/vertical-degree correspondence, exact cardinalities
    |Core| = 2 sum_{j<m} (j(j+1))^q and |Face| = 2 (m(m+1))^q,
    2q-plaquette renormalization |F_uv^{(2q+1)}(m+1)| = |S_{2m}^{(2q+1)}|,
    and Karamata obstruction |Core| < |Ray| for all q >= 2, m >= 2 (uniqueness of d=3, m=4).
  - Theorem 5d: Coordinate-free continuous regular d-simplex central-intersection
    volume fraction v(d) = Vol(T_+ cap (-T_+)) / Vol(T_+): exact rational values for
    d = 1..15, strict bound v(d) < 1/2 for d >= 4, uniqueness v(d) = 1/2 iff d = 3,
    plus independent Monte Carlo cross-check for d = 1..5.
  - Theorem 6a-6c: Horizontal Ray subgraph isomorphism G_horiz(Ray_m) ~= 4 disjoint_sum_{a=1}^{m-1} (P_a [] P_{m-a}),
    exact spectrum of H_ray(m) matching 2 cos(pi i/(a+1)) + 2 cos(pi j/(m-a+1)),
    Pillai GCD zero-mode law 4 sum_{k=2}^m (gcd(k, m+2) - 1),
    prime-number lifting iff m+2 is prime (16 surviving O(g) modes at m=4),
    plus full-matrix Kato perturbation cross-check H(g) = H_z + g (H_u + H_v) at g = 1e-3.
  - Theorem 7: Operator-level renormalization duality Phi_2 o d_{3,uv}(m+1) = d_{1,z}(m) o Phi_3
    and exact isospectrality Spec(L_{3,uv}(m+1)) = Spec(L_{1,z}(m)) for m = 1..5.
  - Theorem 8a-8b: Full 3D bipartiteness of K(S_{2m}), exact sublattice balance |A_m| = |B_m|,
    chiral anticommutation Gamma_S H(g) Gamma_S = -H(g) and spectral symmetry lambda <-> -lambda,
    exact top 3-cell Hodge Laplacian identity Delta_3 = 6I - A_dualCube,
    dual cube bipartiteness, and spectral reflection symmetry lambda <-> 12 - lambda.
"""

from fractions import Fraction
from itertools import product
from math import comb, cos, gcd, pi
import random
import sys
import numpy as np


def build_S_hd(q: int, m: int):
    B = 2 * m - 1
    odds = [u for u in range(-B, B + 1) if u % 2 != 0]
    evens = [v for v in range(-B, B + 1) if v % 2 == 0]
    pts = set()
    for Z in odds:
        if (B - Z) % 4 == 0:
            u_lim = (B + Z) // 2
            v_lim = (B - Z) // 2
        else:
            u_lim = (B - Z) // 2
            v_lim = (B + Z) // 2
        us = [u for u in odds if abs(u) <= u_lim]
        vs = [v for v in evens if abs(v) <= v_lim]
        for U in product(us, repeat=q):
            for V in product(vs, repeat=q):
                pts.add((U, V, Z))
    return pts


def verify_theorem_5():
    print("[Theorem 5a-5c] Odd-dimensional cubical tower d = 2q + 1 ...")
    # Exhaustive lattice construction for small (q, m)
    test_cases = [(1, m) for m in range(1, 6)] + [(2, m) for m in range(1, 5)] + [(3, 1), (3, 2)]
    for q, m in test_cases:
        S = build_S_hd(q, m)
        B = 2 * m - 1
        core = {x for x in S if all(2 * abs(u) + abs(x[2]) <= B for u in x[0]) and all(2 * abs(v) + abs(x[2]) <= B for v in x[1])}
        ray = {x for x in S if any(2 * abs(u) + abs(x[2]) >= B + 4 for u in x[0]) or any(2 * abs(v) + abs(x[2]) >= B + 4 for v in x[1])}
        face = S - core - ray
        assert core.isdisjoint(ray)
        for x in S:
            U, V, Z = x
            deg = int((U, V, Z + 2) in S) + int((U, V, Z - 2) in S)
            assert (x in core) == (deg == 2)
            assert (x in face) == (deg == 1)
            assert (x in ray) == (deg == 0)

        exp_core = 2 * sum((j * (j + 1)) ** q for j in range(m))
        exp_face = 2 * (m * (m + 1)) ** q
        exp_S = 2 * sum((2 * (m - l)) ** q * (2 * l + 1) ** q for l in range(m))
        assert len(core) == exp_core, f"Core mismatch at q={q}, m={m}"
        assert len(face) == exp_face, f"Face mismatch at q={q}, m={m}"
        assert len(S) == exp_S, f"S mismatch at q={q}, m={m}"
        if (q, m) == (2, 4):
            assert (len(core), len(face), len(ray)) == (368, 800, 800)

        # 2q-plaquette renormalization D_uvHD: F_uvHD(q, m+1) ~= S_HD(q, m)
        if (q == 1 and m <= 4) or (q == 2 and m <= 3):
            S_next = build_S_hd(q, m + 1)
            shifts = list(product([0, 2], repeat=q))
            fuv_next = set()
            for x in S_next:
                U, V, Z = x
                ok = True
                for eU in shifts:
                    U2 = tuple(U[i] + eU[i] for i in range(q))
                    for eV in shifts:
                        V2 = tuple(V[j] + eV[j] for j in range(q))
                        if (U2, V2, Z) not in S_next:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    fuv_next.add(x)
            mapped = {(tuple(-(x[1][i] + 1) for i in range(q)), tuple(x[0][j] + 1 for j in range(q)), x[2]) for x in fuv_next}
            assert mapped == S, f"2q-renormalization failed at q={q}, m={m}"

    # Verify Karamata obstruction |Core| < |Ray| across wide grid (q=2..8, m=2..12)
    equipartition_solutions = []
    for q in range(1, 9):
        for m in range(1, 13):
            c = 2 * sum((j * (j + 1)) ** q for j in range(m))
            f = 2 * (m * (m + 1)) ** q
            s = 2 * sum((2 * (m - l)) ** q * (2 * l + 1) ** q for l in range(m))
            r = s - c - f
            if q >= 2 and m >= 2:
                assert c < r, f"Karamata inequality failed at q={q}, m={m}: c={c}, r={r}"
            if c == f == r:
                equipartition_solutions.append((q, m))
    assert equipartition_solutions == [(1, 4)], f"Unexpected equipartition solutions: {equipartition_solutions}"
    print("  [PASS] Exact zone/degree/renorm formulas & unique (q=1, m=4) triple equipartition.")

    print("[Theorem 5d] Coordinate-free continuous regular d-simplex intersection v(d) ...")
    exact_expected = {
        1: Fraction(1, 1),
        2: Fraction(2, 3),
        3: Fraction(1, 2),
        4: Fraction(46, 125),
        5: Fraction(22, 81),
    }
    for d in range(1, 16):
        val = Fraction(0)
        for k in range(d + 2):
            base = max(Fraction(0), Fraction(1) - Fraction(2 * k, d + 1))
            val += ((-1) ** k) * comb(d + 1, k) * (base ** d)
        if d in exact_expected:
            assert val == exact_expected[d], f"v({d}) = {val} != {exact_expected[d]}"
        if d >= 4:
            assert val < Fraction(1, 2), f"v({d}) = {val} not < 1/2"
        assert (val == Fraction(1, 2)) == (d == 3)

    # Independent Monte Carlo cross-check (Dirichlet(1,...,1) uniform sampling on d-simplex)
    rng = random.Random(20261230)
    samples = 80000
    for d in range(1, 6):
        hits = 0
        thresh = 2.0 / (d + 1)
        for _ in range(samples):
            es = [rng.expovariate(1.0) for _ in range(d + 1)]
            tot = sum(es)
            if max(es) <= thresh * tot:
                hits += 1
        est = hits / samples
        exact = float(exact_expected[d])
        assert abs(est - exact) < 0.01, f"MC mismatch at d={d}: est={est:.4f}, exact={exact:.4f}"
    print("  [PASS] Exact rational v(d) (d=1..15), v(d)=1/2 iff d=3, and Monte Carlo match.")


def build_S3(m: int):
    B = 2 * m - 1
    pts = []
    for Z in range(-B, B + 1, 2):
        if (B - Z) % 4 == 0:
            u_lim = (B + Z) // 2
            v_lim = (B - Z) // 2
        else:
            u_lim = (B - Z) // 2
            v_lim = (B + Z) // 2
        for U in range(-B, B + 1, 2):
            if abs(U) <= u_lim:
                for V in range(-B + 1, B, 2):
                    if abs(V) <= v_lim:
                        pts.append((U, V, Z))
    return sorted(pts)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    return all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))


def verify_theorem_6():
    print("[Theorem 6a-6c] Ray grid decomposition, Pillai GCD law & prime lifting ...")
    for m in range(1, 9):
        S = build_S3(m)
        B = 2 * m - 1
        rays = [x for x in S if 2 * abs(x[0]) + abs(x[2]) >= B + 4 or 2 * abs(x[1]) + abs(x[2]) >= B + 4]
        n_ray = len(rays)
        idx = {x: i for i, x in enumerate(rays)}
        H_ray = np.zeros((n_ray, n_ray), dtype=float)
        for i, (u, v, z) in enumerate(rays):
            for nb in [(u + 2, v, z), (u - 2, v, z), (u, v + 2, z), (u, v - 2, z)]:
                if nb in idx:
                    H_ray[i, idx[nb]] = 1.0
        assert np.allclose(H_ray, H_ray.T)

        # Theoretical spectrum of 4 * bigsqcup_{a=1}^{m-1} (P_a [] P_{m-a})
        theo = []
        for a in range(1, m):
            b = m - a
            for _ in range(4):
                for ii in range(1, a + 1):
                    for jj in range(1, b + 1):
                        theo.append(2.0 * cos(pi * ii / (a + 1)) + 2.0 * cos(pi * jj / (b + 1)))
        assert len(theo) == n_ray
        if n_ray > 0:
            eigs = np.sort(np.linalg.eigvalsh(H_ray))
            theo_sorted = np.sort(np.array(theo))
            assert np.allclose(eigs, theo_sorted, atol=1e-10), f"Spectrum mismatch at m={m}"
            num_zeros = int(np.sum(np.abs(eigs) < 1e-9))
        else:
            num_zeros = 0

        pillai = 4 * sum(gcd(k, m + 2) - 1 for k in range(2, m + 1))
        assert num_zeros == pillai, f"Zero count mismatch at m={m}: {num_zeros} != {pillai}"
        assert (pillai == 0) == is_prime(m + 2), f"Prime equivalence failed at m={m}"
        if m == 4:
            assert pillai == 16

    # Full-matrix Kato degenerate perturbation check for m = 2..5 at g = 1e-3
    g = 1e-3
    for m in range(2, 6):
        S = build_S3(m)
        n = len(S)
        idx = {x: i for i, x in enumerate(S)}
        Hz = np.zeros((n, n), dtype=float)
        Huv = np.zeros((n, n), dtype=float)
        for i, (u, v, z) in enumerate(S):
            for nb in [(u, v, z + 2), (u, v, z - 2)]:
                if nb in idx:
                    Hz[i, idx[nb]] = 1.0
            for nb in [(u + 2, v, z), (u - 2, v, z), (u, v + 2, z), (u, v - 2, z)]:
                if nb in idx:
                    Huv[i, idx[nb]] = 1.0
        H_full = Hz + g * Huv
        eigs_full = np.linalg.eigvalsh(H_full)
        # Count eigenvalues remaining O(g^2) = < 1e-4 (surviving first-order O(g) zero modes)
        surviving_O_g = int(np.sum(np.abs(eigs_full) < 1e-4))
        pillai = 4 * sum(gcd(k, m + 2) - 1 for k in range(2, m + 1))
        assert surviving_O_g == pillai, f"Kato O(g) mismatch at m={m}: {surviving_O_g} != {pillai}"
        # Confirm that O(g^2) lifts them strictly off 0 (honest caveat check)
        exact_zeros_full = int(np.sum(np.abs(eigs_full) < 1e-11))
        assert exact_zeros_full == 0, f"Unexpected exact zero mode of H_full at m={m}"
    print("  [PASS] Ray spectrum, Pillai GCD law, prime-lifting iff, and Kato O(g) cross-check (m=1..8).")


def verify_theorem_7():
    print("[Theorem 7] Operator-level renormalization duality d_{3,uv}(m+1) ~= d_{1,z}(m) ...")
    for m in range(1, 6):
        S_m = build_S3(m)
        S_m_set = set(S_m)
        Ez_m = sorted([x for x in S_m if (x[0], x[1], x[2] + 2) in S_m_set])

        S_next = set(build_S3(m + 1))
        Fuv_next = sorted([
            (u, v, z) for (u, v, z) in S_next
            if (u + 2, v, z) in S_next and (u, v + 2, z) in S_next and (u + 2, v + 2, z) in S_next
        ])
        Fuv_set = set(Fuv_next)
        Cubes_next = sorted([x for x in Fuv_next if (x[0], x[1], x[2] + 2) in Fuv_set])

        D_uv = lambda x: (-(x[1] + 1), x[0] + 1, x[2])
        assert sorted(D_uv(x) for x in Fuv_next) == S_m
        assert sorted(D_uv(x) for x in Cubes_next) == Ez_m

        idx_S = {x: i for i, x in enumerate(S_m)}
        idx_Ez = {x: i for i, x in enumerate(Ez_m)}
        idx_Fuv = {x: i for i, x in enumerate(Fuv_next)}
        idx_Cubes = {x: i for i, x in enumerate(Cubes_next)}

        d1_z = np.zeros((len(S_m), len(Ez_m)), dtype=float)
        for j, (u, v, z) in enumerate(Ez_m):
            d1_z[idx_S[(u, v, z + 2)], j] = 1.0
            d1_z[idx_S[(u, v, z)], j] = -1.0

        d3_uv = np.zeros((len(Fuv_next), len(Cubes_next)), dtype=float)
        for j, (u, v, z) in enumerate(Cubes_next):
            d3_uv[idx_Fuv[(u, v, z + 2)], j] = 1.0
            d3_uv[idx_Fuv[(u, v, z)], j] = -1.0

        P2 = np.zeros((len(S_m), len(Fuv_next)), dtype=float)
        for j, x in enumerate(Fuv_next):
            P2[idx_S[D_uv(x)], j] = 1.0
        P3 = np.zeros((len(Ez_m), len(Cubes_next)), dtype=float)
        for j, x in enumerate(Cubes_next):
            P3[idx_Ez[D_uv(x)], j] = 1.0

        assert np.array_equal(P2 @ d3_uv, d1_z @ P3), f"Intertwining failed at m={m}"
        L3_uv = d3_uv @ d3_uv.T
        L1_z = d1_z @ d1_z.T
        assert np.array_equal(P2 @ L3_uv @ P2.T, L1_z), f"Laplacian conjugacy failed at m={m}"
        e3 = np.sort(np.linalg.eigvalsh(L3_uv))
        e1 = np.sort(np.linalg.eigvalsh(L1_z))
        assert np.allclose(e3, e1, atol=1e-11), f"Isospectrality failed at m={m}"
    print("  [PASS] Exact intertwining Phi_2 d3_uv = d1_z Phi_3 and isospectrality (m=1..5).")


def verify_theorem_8():
    print("[Theorem 8a-8b] Full 3D bipartiteness, chiral symmetry & Hodge Delta_3 symmetry ...")
    color = lambda x: ((x[0] + x[1] + x[2]) // 2) % 2 == 0
    sign = lambda x: 1.0 if color(x) else -1.0

    for m in range(1, 6):
        S = build_S3(m)
        S_set = set(S)
        idx_S = {x: i for i, x in enumerate(S)}

        # Sublattice balance & edge bipartiteness
        A = [x for x in S if color(x)]
        B_sub = [x for x in S if not color(x)]
        assert len(A) == len(B_sub), f"Sublattice imbalance at m={m}"
        for (u, v, z) in S:
            for nb in [(u + 2, v, z), (u, v + 2, z), (u, v, z + 2)]:
                if nb in S_set:
                    assert color((u, v, z)) != color(nb)

        # H_full(m, g) chiral symmetry for several g values
        n = len(S)
        Hz = np.zeros((n, n))
        Hu = np.zeros((n, n))
        Hv = np.zeros((n, n))
        for i, (u, v, z) in enumerate(S):
            for nb in [(u, v, z + 2), (u, v, z - 2)]:
                if nb in idx_S:
                    Hz[i, idx_S[nb]] = 1.0
            for nb in [(u + 2, v, z), (u - 2, v, z)]:
                if nb in idx_S:
                    Hu[i, idx_S[nb]] = 1.0
            for nb in [(u, v + 2, z), (u, v - 2, z)]:
                if nb in idx_S:
                    Hv[i, idx_S[nb]] = 1.0
        Gamma_S = np.diag([sign(x) for x in S])
        for g in [0.0, 0.37, 1.0, -2.5]:
            H = Hz + g * (Hu + Hv)
            assert np.allclose(Gamma_S @ H @ Gamma_S, -H)
            eigs = np.sort(np.linalg.eigvalsh(H))
            assert np.allclose(eigs, np.sort(-eigs), atol=1e-11)

        # Top 3-cell Hodge Laplacian Delta_3 = d3^T d3 = 6I - A_dualCube
        Fuv = [(u, v, z) for (u, v, z) in S if (u + 2, v, z) in S_set and (u, v + 2, z) in S_set and (u + 2, v + 2, z) in S_set]
        Fuz = [(u, v, z) for (u, v, z) in S if (u + 2, v, z) in S_set and (u, v, z + 2) in S_set and (u + 2, v, z + 2) in S_set]
        Fvz = [(u, v, z) for (u, v, z) in S if (u, v + 2, z) in S_set and (u, v, z + 2) in S_set and (u, v + 2, z + 2) in S_set]
        Fuv_set = set(Fuv)
        Cubes = sorted([x for x in Fuv if (x[0], x[1], x[2] + 2) in Fuv_set])
        Faces = [("uv", f) for f in Fuv] + [("uz", f) for f in Fuz] + [("vz", f) for f in Fvz]
        idx_F = {f: i for i, f in enumerate(Faces)}

        d3 = np.zeros((len(Faces), len(Cubes)), dtype=float)
        for j, (u, v, z) in enumerate(Cubes):
            d3[idx_F[("uv", (u, v, z + 2))], j] = 1.0
            d3[idx_F[("uv", (u, v, z))], j] = -1.0
            d3[idx_F[("uz", (u, v, z))], j] = 1.0
            d3[idx_F[("uz", (u, v + 2, z))], j] = -1.0
            d3[idx_F[("vz", (u + 2, v, z))], j] = 1.0
            d3[idx_F[("vz", (u, v, z))], j] = -1.0

        L3 = d3.T @ d3
        idx_C = {c: i for i, c in enumerate(Cubes)}
        A_dual = np.zeros((len(Cubes), len(Cubes)), dtype=float)
        for i, (u, v, z) in enumerate(Cubes):
            for nb in [(u + 2, v, z), (u - 2, v, z), (u, v + 2, z), (u, v - 2, z), (u, v, z + 2), (u, v, z - 2)]:
                if nb in idx_C:
                    A_dual[i, idx_C[nb]] = 1.0
                    assert color((u, v, z)) != color(nb)
        assert np.allclose(L3, 6.0 * np.eye(len(Cubes)) - A_dual)
        if len(Cubes) > 0:
            Gamma_C = np.diag([sign(c) for c in Cubes])
            assert np.allclose(Gamma_C @ L3 @ Gamma_C, 12.0 * np.eye(len(Cubes)) - L3)
            eigs_L3 = np.sort(np.linalg.eigvalsh(L3))
            assert np.allclose(eigs_L3, np.sort(12.0 - eigs_L3), atol=1e-11)
    print("  [PASS] Full 3D bipartiteness, balance, chiral symmetry, and Delta_3 = 6I - A_dual (m=1..5).")


if __name__ == "__main__":
    verify_theorem_5()
    verify_theorem_6()
    verify_theorem_7()
    verify_theorem_8()
    print("\nALL V2.0 COMPUTATIONAL VERIFICATIONS PASSED (EXIT=0)!")
    sys.exit(0)
