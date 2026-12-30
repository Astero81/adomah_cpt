#!/usr/bin/env python3
"""
Independent numerical and combinatorial verification of Theorems 1-4 for the
bipartite CPT-stellated octahedron cubical complex K(S_{2m}).

Checks:
  - Theorem 1: Triple equipartition Core/Face/Ray <-> vertDeg in {2,1,0},
               exact cardinalities, and uniqueness of m = 4 (m = 1..12).
  - Theorem 2: Self-similar renormalization duality D_uv: F_uv(m+1) ~ S_{2m}
               (with n <-> m_l swap) and volumetric duality D_3D: C(m+1) ~ E_z(m).
  - Theorem 3: All 10 exact cubic cell polynomials, rigid invariants
               (Eu - Ev = 2m, Fuz - Fvz = 1, chi = 1), exact cubical chain
               complex axioms (d1*d2 = 0, d2*d3 = 0, aug*d1 = 0), explicit
               3-step integral contracting homotopy (S0, S1, S2) over Z,
               and rational Betti numbers (1, 0, 0, 0) for m = 1..6.
  - Theorem 4: Bohr projection |ProjUV| = 2m^2, decomposition of G_z into
               4*C(m+1,3) isolated Ray vertices (P_1) and 2*(m+1-r) even
               alternating chains P_{2r} (r = 1..m), and exact Chebyshev
               eigenvalue spectrum of H_z (including golden ratio at m = 4).
"""

from __future__ import annotations

import math
import sys
import numpy as np


def build_lattice(m: int):
    """Build S_{2m} both from quantum numbers and from pure integer inequalities."""
    from_qn = {}
    for p in (1, -1):
        for l in range(m):
            for n in range(l + 1, 2 * m - l + 1):
                for ml in range(-l, l + 1):
                    U = p * (2 * n - 2 * m - 1)
                    V = 2 * p * ml
                    Z = p * (2 * m - 1 - 4 * l)
                    pt = (U, V, Z)
                    assert pt not in from_qn, f"Duplicate coordinate {pt} at m={m}"
                    from_qn[pt] = (p, n, l, ml)

    B = 2 * m - 1
    from_ineq = set()
    for Z in range(-B, B + 1, 2):
        for U in range(-B, B + 1, 2):
            for V in range(-(B - 1), B, 2):
                if (B - Z) % 4 == 0:
                    ok = (2 * abs(U) <= B + Z) and (2 * abs(V) <= B - Z)
                else:
                    ok = (2 * abs(U) <= B - Z) and (2 * abs(V) <= B + Z)
                if ok:
                    from_ineq.add((U, V, Z))

    assert set(from_qn.keys()) == from_ineq, f"Quantum/ineq mismatch at m={m}"
    return from_ineq, from_qn


def verify_combinatorics(m_max: int = 12) -> None:
    print(f"=== VERIFYING THEOREMS 1-4 (COMBINATORICS) FOR m = 1..{m_max} ===")
    prev_pts = None
    prev_ez = None
    prev_qn = None

    for m in range(1, m_max + 1):
        pts, qn = build_lattice(m)
        B = 2 * m - 1

        # Cells of K(S_{2m})
        Eu = {(u, v, z) for (u, v, z) in pts if (u + 2, v, z) in pts}
        Ev = {(u, v, z) for (u, v, z) in pts if (u, v + 2, z) in pts}
        Ez = {(u, v, z) for (u, v, z) in pts if (u, v, z + 2) in pts}
        Fuv = {
            (u, v, z)
            for (u, v, z) in pts
            if (u + 2, v, z) in pts and (u, v + 2, z) in pts and (u + 2, v + 2, z) in pts
        }
        Fuz = {
            (u, v, z)
            for (u, v, z) in pts
            if (u + 2, v, z) in pts and (u, v, z + 2) in pts and (u + 2, v, z + 2) in pts
        }
        Fvz = {
            (u, v, z)
            for (u, v, z) in pts
            if (u, v + 2, z) in pts and (u, v, z + 2) in pts and (u, v + 2, z + 2) in pts
        }
        C = {(u, v, z) for (u, v, z) in Fuv if (u, v, z + 2) in Fuv}

        # Theorem 1: Zones & vertical degree
        core_geo = {pt for pt in pts if 2 * abs(pt[0]) + abs(pt[2]) <= B and 2 * abs(pt[1]) + abs(pt[2]) <= B}
        ray_geo = {pt for pt in pts if 2 * abs(pt[0]) + abs(pt[2]) >= B + 4 or 2 * abs(pt[1]) + abs(pt[2]) >= B + 4}
        face_geo = pts - core_geo - ray_geo

        deg = {
            pt: int((pt[0], pt[1], pt[2] + 2) in pts) + int((pt[0], pt[1], pt[2] - 2) in pts)
            for pt in pts
        }
        assert core_geo == {pt for pt, d in deg.items() if d == 2}
        assert face_geo == {pt for pt, d in deg.items() if d == 1}
        assert ray_geo == {pt for pt, d in deg.items() if d == 0}

        core_expected = 4 * math.comb(m + 1, 3)
        face_expected = 2 * m * (m + 1)
        ray_expected = 4 * math.comb(m + 1, 3)
        assert len(core_geo) == core_expected
        assert len(face_geo) == face_expected
        assert len(ray_geo) == ray_expected
        assert (len(core_geo) == len(face_geo) == len(ray_geo)) == (m == 4)

        # Theorem 2: D_uv and D_3D dualities
        if m > 1:
            assert prev_pts is not None and prev_ez is not None and prev_qn is not None
            duv_img = {(-(v + 1), u + 1, z) for (u, v, z) in Fuv}
            assert duv_img == prev_pts
            # Check exact quantum-number swap n <-> ml on every plaquette
            for (u, v, z) in Fuv:
                p, n, l, ml = qn[(u, v, z)]
                p2, n2, l2, ml2 = prev_qn[(-(v + 1), u + 1, z)]
                assert p2 == -p
                assert l2 == (m - 1) - l
                # Note: U = p*(2n-2m-1), V = 2*p*ml; image U' = -(V+1), V' = U+1
                assert p2 * (2 * n2 - 2 * (m - 1) - 1) == -(2 * p * ml + 1)
                assert 2 * p2 * ml2 == p * (2 * n - 2 * m - 1) + 1

            d3d_img = {(-(v + 1), u + 1, z) for (u, v, z) in C}
            assert d3d_img == prev_ez

        # Theorem 3a: All 10 exact cubic polynomials and rigid invariants
        V_n = len(pts)
        Eu_n, Ev_n, Ez_n = len(Eu), len(Ev), len(Ez)
        E_n = Eu_n + Ev_n + Ez_n
        Fuv_n, Fuz_n, Fvz_n = len(Fuv), len(Fuz), len(Fvz)
        F_n = Fuv_n + Fuz_n + Fvz_n
        C_n = len(C)

        assert V_n == 2 * m * (m + 1) * (2 * m + 1) // 3
        assert Eu_n == 2 * m * (2 * m * m + 1) // 3
        assert Ev_n == 4 * m * (m * m - 1) // 3
        assert Ez_n == m * (m + 1) * (2 * m + 1) // 3
        assert E_n == m * (2 * m + 1) * (5 * m - 1) // 3
        assert Fuv_n == 2 * (m - 1) * m * (2 * m - 1) // 3
        assert Fvz_n == 2 * (m - 1) * m * (m + 1) // 3
        assert Fuz_n == 2 * (m - 1) * m * (m + 1) // 3 + 1
        assert F_n == 2 * m * (m - 1) * (4 * m + 1) // 3 + 1
        assert C_n == (m - 1) * m * (2 * m - 1) // 3
        assert Eu_n - Ev_n == 2 * m
        assert Fuz_n - Fvz_n == 1
        assert V_n - E_n + F_n - C_n == 1

        # Theorem 4a: Bohr projection and vertical chains
        proj = {(u, v) for (u, v, _) in pts}
        assert len(proj) == 2 * m * m

        cols: dict[tuple[int, int], list[int]] = {}
        for (u, v, z) in pts:
            cols.setdefault((u, v), []).append(z)
        chain_counts: dict[int, int] = {}
        for zs in cols.values():
            zs.sort()
            run = 1
            for i in range(1, len(zs)):
                if zs[i] == zs[i - 1] + 2:
                    run += 1
                else:
                    chain_counts[run] = chain_counts.get(run, 0) + 1
                    run = 1
            chain_counts[run] = chain_counts.get(run, 0) + 1

        expected_chains = {2 * r: 2 * (m + 1 - r) for r in range(1, m + 1)}
        if ray_expected > 0:
            expected_chains[1] = ray_expected
        assert chain_counts == expected_chains

        print(
            f"  m={m:2d}: V={V_n:4d}, E={E_n:4d}, F={F_n:4d}, C={C_n:4d}, "
            f"chi=1, cols={len(proj):3d}, Core/Face/Ray={core_expected//2}/{face_expected//2}/{ray_expected//2} -> PASS"
        )

        prev_pts = pts
        prev_ez = Ez
        prev_qn = qn


def verify_homology_and_spectrum(m_max: int = 6) -> None:
    print(f"\n=== VERIFYING EXACT HOMOLOGY (OVER Z & Q) AND CHEBYSHEV SPECTRUM FOR m = 1..{m_max} ===")
    for m in range(1, m_max + 1):
        pts, _ = build_lattice(m)
        C0 = sorted(("v", u, v, z) for (u, v, z) in pts)
        C1 = sorted(
            [("eu", u, v, z) for (u, v, z) in pts if (u + 2, v, z) in pts]
            + [("ev", u, v, z) for (u, v, z) in pts if (u, v + 2, z) in pts]
            + [("ez", u, v, z) for (u, v, z) in pts if (u, v, z + 2) in pts]
        )
        C2 = sorted(
            [
                ("fuv", u, v, z)
                for (u, v, z) in pts
                if (u + 2, v, z) in pts and (u, v + 2, z) in pts and (u + 2, v + 2, z) in pts
            ]
            + [
                ("fuz", u, v, z)
                for (u, v, z) in pts
                if (u + 2, v, z) in pts and (u, v, z + 2) in pts and (u + 2, v, z + 2) in pts
            ]
            + [
                ("fvz", u, v, z)
                for (u, v, z) in pts
                if (u, v + 2, z) in pts and (u, v, z + 2) in pts and (u, v + 2, z + 2) in pts
            ]
        )
        C3 = sorted(
            ("c", u, v, z)
            for (u, v, z) in pts
            if all((u + du, v + dv, z + dz) in pts for du in (0, 2) for dv in (0, 2) for dz in (0, 2))
        )

        i0 = {c: i for i, c in enumerate(C0)}
        i1 = {c: i for i, c in enumerate(C1)}
        i2 = {c: i for i, c in enumerate(C2)}
        i3 = {c: i for i, c in enumerate(C3)}

        d1 = np.zeros((len(C0), len(C1)), dtype=np.int64)
        for j, (t, u, v, z) in enumerate(C1):
            du, dv, dz = (2, 0, 0) if t == "eu" else ((0, 2, 0) if t == "ev" else (0, 0, 2))
            d1[i0[("v", u + du, v + dv, z + dz)], j] += 1
            d1[i0[("v", u, v, z)], j] -= 1

        d2 = np.zeros((len(C1), len(C2)), dtype=np.int64)
        for j, (t, u, v, z) in enumerate(C2):
            if t == "fuv":
                d2[i1[("ev", u + 2, v, z)], j] += 1
                d2[i1[("ev", u, v, z)], j] -= 1
                d2[i1[("eu", u, v + 2, z)], j] -= 1
                d2[i1[("eu", u, v, z)], j] += 1
            elif t == "fuz":
                d2[i1[("ez", u + 2, v, z)], j] += 1
                d2[i1[("ez", u, v, z)], j] -= 1
                d2[i1[("eu", u, v, z + 2)], j] -= 1
                d2[i1[("eu", u, v, z)], j] += 1
            else:
                d2[i1[("ez", u, v + 2, z)], j] += 1
                d2[i1[("ez", u, v, z)], j] -= 1
                d2[i1[("ev", u, v, z + 2)], j] -= 1
                d2[i1[("ev", u, v, z)], j] += 1

        d3 = np.zeros((len(C2), len(C3)), dtype=np.int64)
        for j, (_, u, v, z) in enumerate(C3):
            d3[i2[("fvz", u + 2, v, z)], j] += 1
            d3[i2[("fvz", u, v, z)], j] -= 1
            d3[i2[("fuz", u, v + 2, z)], j] -= 1
            d3[i2[("fuz", u, v, z)], j] += 1
            d3[i2[("fuv", u, v, z + 2)], j] += 1
            d3[i2[("fuv", u, v, z)], j] -= 1

        assert np.all(d1 @ d2 == 0)
        assert np.all(d2 @ d3 == 0)

        # Explicit 3-step contracting homotopy over Z
        hV0 = np.zeros((len(C1), len(C0)), dtype=np.int64)
        hV1 = np.zeros((len(C2), len(C1)), dtype=np.int64)
        hV2 = np.zeros((len(C3), len(C2)), dtype=np.int64)
        pV0 = np.zeros((len(C0), len(C0)), dtype=np.int64)
        pV1 = np.zeros((len(C1), len(C1)), dtype=np.int64)

        for j, (_, u, v, z) in enumerate(C0):
            pV0[i0[("v", u, 0, z)], j] = 1
            if v > 0:
                for w in range(0, v, 2):
                    hV0[i1[("ev", u, w, z)], j] += 1
            elif v < 0:
                for w in range(v, 0, 2):
                    hV0[i1[("ev", u, w, z)], j] -= 1

        for j, (t, u, v, z) in enumerate(C1):
            if t == "eu":
                pV1[i1[("eu", u, 0, z)], j] = 1
                if v > 0:
                    for w in range(0, v, 2):
                        hV1[i2[("fuv", u, w, z)], j] -= 1
                elif v < 0:
                    for w in range(v, 0, 2):
                        hV1[i2[("fuv", u, w, z)], j] += 1
            elif t == "ez":
                pV1[i1[("ez", u, 0, z)], j] = 1
                if v > 0:
                    for w in range(0, v, 2):
                        hV1[i2[("fvz", u, w, z)], j] += 1
                elif v < 0:
                    for w in range(v, 0, 2):
                        hV1[i2[("fvz", u, w, z)], j] -= 1

        for j, (t, u, v, z) in enumerate(C2):
            if t == "fuz":
                if v > 0:
                    for w in range(0, v, 2):
                        hV2[i3[("c", u, w, z)], j] -= 1
                elif v < 0:
                    for w in range(v, 0, 2):
                        hV2[i3[("c", u, w, z)], j] += 1

        hU0 = np.zeros((len(C1), len(C0)), dtype=np.int64)
        hU1 = np.zeros((len(C2), len(C1)), dtype=np.int64)
        pU0 = np.zeros((len(C0), len(C0)), dtype=np.int64)
        for j, (_, u, v, z) in enumerate(C0):
            if v != 0:
                continue
            pU0[i0[("v", 1, 0, z)], j] = 1
            if u > 1:
                for w in range(1, u, 2):
                    hU0[i1[("eu", w, 0, z)], j] += 1
            elif u < 1:
                for w in range(u, 1, 2):
                    hU0[i1[("eu", w, 0, z)], j] -= 1

        for j, (t, u, v, z) in enumerate(C1):
            if v != 0 or t != "ez":
                continue
            if u > 1:
                for w in range(1, u, 2):
                    hU1[i2[("fuz", w, 0, z)], j] += 1
            elif u < 1:
                for w in range(u, 1, 2):
                    hU1[i2[("fuz", w, 0, z)], j] -= 1

        hZ0 = np.zeros((len(C1), len(C0)), dtype=np.int64)
        eps0 = np.zeros((len(C0), len(C0)), dtype=np.int64)
        v0_idx = i0[("v", 1, 0, 1)]
        for j, (_, u, v, z) in enumerate(C0):
            eps0[v0_idx, j] = 1
            if u == 1 and v == 0:
                if z > 1:
                    for w in range(1, z, 2):
                        hZ0[i1[("ez", 1, 0, w)], j] += 1
                elif z < 1:
                    for w in range(z, 1, 2):
                        hZ0[i1[("ez", 1, 0, w)], j] -= 1

        S0 = hV0 + hU0 @ pV0 + hZ0 @ pU0 @ pV0
        S1 = hV1 + hU1 @ pV1
        S2 = hV2
        assert np.all(d1 @ S0 == np.eye(len(C0), dtype=np.int64) - eps0)
        assert np.all(d2 @ S1 + S0 @ d1 == np.eye(len(C1), dtype=np.int64))
        assert np.all(d3 @ S2 + S1 @ d2 == np.eye(len(C2), dtype=np.int64))
        assert np.all(S2 @ d3 == np.eye(len(C3), dtype=np.int64))

        # Betti numbers via numerical rank check
        r1 = np.linalg.matrix_rank(d1.astype(float))
        r2 = np.linalg.matrix_rank(d2.astype(float))
        r3 = np.linalg.matrix_rank(d3.astype(float)) if len(C3) > 0 else 0
        betti = (len(C0) - r1, len(C1) - r1 - r2, len(C2) - r2 - r3, len(C3) - r3)
        assert betti == (1, 0, 0, 0)

        # Theorem 4b: Exact Chebyshev spectrum of H_z
        nodes = sorted(pts)
        nidx = {pt: i for i, pt in enumerate(nodes)}
        H_z = np.zeros((len(nodes), len(nodes)), dtype=float)
        for i, (u, v, z) in enumerate(nodes):
            if (u, v, z + 2) in nidx:
                j = nidx[(u, v, z + 2)]
                H_z[i, j] = 1.0
                H_z[j, i] = 1.0

        evals_num = np.sort(np.linalg.eigvalsh(H_z))
        evals_exact = [0.0] * (4 * math.comb(m + 1, 3))
        for r in range(1, m + 1):
            mult = 2 * (m + 1 - r)
            for j in range(1, 2 * r + 1):
                ev = 2.0 * math.cos(math.pi * j / (2 * r + 1))
                evals_exact.extend([ev] * mult)
        evals_exact_arr = np.sort(np.array(evals_exact, dtype=float))
        max_err = float(np.max(np.abs(evals_num - evals_exact_arr)))
        assert max_err < 1e-12, f"Spectrum mismatch at m={m}: err={max_err}"

        if m == 4:
            phi = (1.0 + math.sqrt(5.0)) / 2.0
            for target in (phi, -phi, 1.0 / phi, -1.0 / phi):
                cnt = int(np.sum(np.abs(evals_num - target) < 1e-12))
                assert cnt == 6, f"Golden ratio multiplicity mismatch for {target}: {cnt}"
            zero_cnt = int(np.sum(np.abs(evals_num) < 1e-12))
            assert zero_cnt == 40

        print(f"  m={m}: Homotopy_Z=EXACT, Betti={betti}, max_Chebyshev_err={max_err:.2e} -> PASS")


def main() -> int:
    verify_combinatorics(12)
    verify_homology_and_spectrum(6)
    print("\nALL MATHEMATICAL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
