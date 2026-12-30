import StellatedTower.WitnessV2

/-!
# Results.AllV2 — Verified Solution Module for ADOMAH Tower v2.0 (Theorems 5–8)

Zero `sorry`, zero custom axioms, strictly `{propext, Quot.sound, Classical.choice}`.
Every signature matches `ChallengeV2.lean` identically.
-/

namespace ResultsV2

open StellatedTower
open scoped BigOperators

theorem theorem5_hd_zone_formulas (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (∀ x ∈ SFinsetHD q m,
      (inCoreHD q m x ↔ vertDegHD q m x = 2) ∧
      (inFaceHD q m x ↔ vertDegHD q m x = 1) ∧
      (inRayHD q m x ↔ vertDegHD q m x = 0)) ∧
    (CoreFinsetHD q m).card = 2 * ∑ j ∈ Finset.range m, (j * (j + 1)) ^ q ∧
    (FaceFinsetHD q m).card = 2 * (m * (m + 1)) ^ q ∧
    (CoreFinsetHD q m).card + (FaceFinsetHD q m).card + (RayFinsetHD q m).card =
      (SFinsetHD q m).card :=
  theorem5_hd_zone_formulas_proof q m hq hm

theorem theorem5_hd_renorm_duality (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (∀ x ∈ FuvFinsetHD q (m + 1), D_uvHD q x ∈ SFinsetHD q m) ∧
    (∀ y ∈ SFinsetHD q m, ∃! x, x ∈ FuvFinsetHD q (m + 1) ∧ D_uvHD q x = y) :=
  theorem5_hd_renorm_duality_proof q m hq hm

theorem theorem5_double_uniqueness_d3_m4 (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (2 ≤ m → ((CoreFinsetHD q m).card = (RayFinsetHD q m).card ↔ q = 1)) ∧
    (2 ≤ q → 2 ≤ m → (CoreFinsetHD q m).card < (RayFinsetHD q m).card) ∧
    (((CoreFinsetHD q m).card = (FaceFinsetHD q m).card ∧
      (FaceFinsetHD q m).card = (RayFinsetHD q m).card) ↔ (q = 1 ∧ m = 4)) :=
  theorem5_double_uniqueness_d3_m4_proof q m hq hm

theorem theorem5_continuous_simplex_uniqueness :
    simplexCoreVolFrac 1 = 1 ∧
    simplexCoreVolFrac 2 = 2 / 3 ∧
    simplexCoreVolFrac 3 = 1 / 2 ∧
    simplexCoreVolFrac 4 = 46 / 125 ∧
    simplexCoreVolFrac 5 = 22 / 81 ∧
    (∀ d : ℕ, 4 ≤ d → simplexCoreVolFrac d < 1 / 2) ∧
    (∀ d : ℕ, 1 ≤ d → (simplexCoreVolFrac d = 1 / 2 ↔ d = 3)) :=
  theorem5_continuous_simplex_uniqueness_proof

theorem theorem6_ray_grid_decomposition (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : RayNode m ≃ RayGridIndex m,
      ∀ a b : RayNode m, rayHorizAdj m a b ↔ rayGridAdj m (e a) (e b) :=
  theorem6_ray_grid_decomposition_proof m hm

theorem theorem6_ray_spectrum_and_pillai (m : ℕ) (hm : 1 ≤ m) :
    ∃ (hH : (H_ray m).IsHermitian),
      Finset.univ.val.map hH.eigenvalues = rayGridSpectrum m ∧
      Multiset.count (0 : ℝ) (rayGridSpectrum m) =
        4 * ∑ k ∈ Finset.Icc 2 m, (Nat.gcd k (m + 2) - 1) :=
  theorem6_ray_spectrum_and_pillai_proof m hm

theorem theorem6_prime_lifting_iff (m : ℕ) (hm : 1 ≤ m) :
    (Multiset.count (0 : ℝ) (rayGridSpectrum m) = 0 ↔ Nat.Prime (m + 2)) ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 4) = 16 :=
  theorem6_prime_lifting_iff_proof m hm

theorem theorem7_operator_renorm_duality (m : ℕ) (hm : 1 ≤ m) :
    (∀ (R : Type*) [CommRing R],
      ∃ (Φ₂ : (FuvNode (m + 1) → R) ≃ₗ[R] Chain0 m R)
        (Φ₃ : Chain3 (m + 1) R ≃ₗ[R] (EzNode m → R)),
        ∀ c : Chain3 (m + 1) R, Φ₂ (d3_uv (m + 1) R c) = d1_z m R (Φ₃ c)) ∧
    ∃ (hL3 : (L3_uv (m + 1)).IsHermitian) (hL1 : (L1_z m).IsHermitian),
      (L3_uv (m + 1)).charpoly = (L1_z m).charpoly ∧
      Finset.univ.val.map hL3.eigenvalues =
        Finset.univ.val.map hL1.eigenvalues :=
  theorem7_operator_renorm_duality_proof m hm

theorem theorem8_full_3D_bipartite_balance (m : ℕ) (hm : 1 ≤ m) :
    (∀ x ∈ EuFinset m, sublatticeColor x ≠ sublatticeColor (x.1 + 2, x.2.1, x.2.2)) ∧
    (∀ x ∈ EvFinset m, sublatticeColor x ≠ sublatticeColor (x.1, x.2.1 + 2, x.2.2)) ∧
    (∀ x ∈ EzFinset m, sublatticeColor x ≠ sublatticeColor (x.1, x.2.1, x.2.2 + 2)) ∧
    ((SFinset m).filter (fun x => sublatticeColor x = true)).card =
      ((SFinset m).filter (fun x => sublatticeColor x = false)).card ∧
    (∀ g : ℝ, ∃ (hH : (H_full m g).IsHermitian),
      chiralGradingS m * H_full m g * chiralGradingS m = -(H_full m g) ∧
      (Finset.univ.val.map hH.eigenvalues).map (fun x => -x) =
        Finset.univ.val.map hH.eigenvalues) :=
  theorem8_full_3D_bipartite_balance_proof m hm

theorem theorem8_hodge_L3_spectral_symmetry (m : ℕ) (hm : 1 ≤ m) :
    L3 m = (6 : ℝ) • (1 : Matrix (Cell3 m) (Cell3 m) ℝ) - A_dualCube m ∧
    (∀ a b : Cell3 m, dualCubeAdj m a b → sublatticeColor a.1 ≠ sublatticeColor b.1) ∧
    ∃ (hL : (L3 m).IsHermitian),
      chiralGradingC m * L3 m * chiralGradingC m =
        (12 : ℝ) • (1 : Matrix (Cell3 m) (Cell3 m) ℝ) - L3 m ∧
      (Finset.univ.val.map hL.eigenvalues).map (fun x => 12 - x) =
        Finset.univ.val.map hL.eigenvalues :=
  theorem8_hodge_L3_spectral_symmetry_proof m hm

theorem witness_v2_anchors :
    (FaceFinsetHD 2 4).card = 800 ∧
    (CoreFinsetHD 2 4).card = 368 ∧
    (RayFinsetHD 2 4).card = 800 ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 3) = 0 ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 4) = 16 ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 5) = 0 ∧
    (FuvFinset 5).card = 120 ∧
    (CubesFinset 5).card = 60 :=
  witness_v2_anchors_proof

end ResultsV2
