import StellatedTower.DefsV2
import StellatedTower.RenormDuality
import Mathlib.Tactic

/-!
# StellatedTower.OperatorDuality — Theorem 7: Operator-Level Renormalization Duality

Proves:
  1. Over every commutative ring `R`, the explicit `R`-linear isomorphisms
     `Φ₂ : (FuvNode (m+1) → R) ≃ₗ[R] Chain0 m R` and
     `Φ₃ : Chain3 (m+1) R ≃ₗ[R] (EzNode m → R)` induced by `renormEquivUV m`
     and `renormEquiv3D m` satisfy the exact intertwining identity
     `Φ₂ (d3_uv (m+1) R c) = d1_z m R (Φ₃ c)`.
  2. Over `ℝ`, the vertical 3-cell Hodge operator `L3_uv (m+1)` on `FuvNode (m+1)`
     and the vertical dipole Laplacian `L1_z m` on `SNode m` are permutation-similar
     Hermitian matrices, hence share identical characteristic polynomial and
     identical eigenvalue multiset.
-/

namespace StellatedTower

open Matrix Polynomial

/-! ## Part 1: Chain-Level Intertwining Over Every `CommRing R` -/

/-- Coordinate compatibility: `D_uv` preserves vertical `Z`-shifts. -/
private lemma D_uv_shift_z (x : Coord) (dz : ℤ) :
    D_uv (x.1, x.2.1, x.2.2 + dz) = ((D_uv x).1, (D_uv x).2.1, (D_uv x).2.2 + dz) := by
  rcases x with ⟨U, V, Z⟩
  rfl

private lemma D_uv_inv_shift_z (y : Coord) (dz : ℤ) :
    D_uv_inv (y.1, y.2.1, y.2.2 + dz) = ((D_uv_inv y).1, (D_uv_inv y).2.1, (D_uv_inv y).2.2 + dz) := by
  rcases y with ⟨U, V, Z⟩
  rfl

/-- `R`-linear isomorphism `(FuvNode (m+1) → R) ≃ₗ[R] Chain0 m R` induced by `renormEquivUV m`. -/
def phi2Equiv (m : ℕ) (R : Type*) [CommRing R] :
    (FuvNode (m + 1) → R) ≃ₗ[R] Chain0 m R where
  toFun g v := g ((renormEquivUV m).symm v)
  invFun f u := f (renormEquivUV m u)
  left_inv g := by funext u; simp
  right_inv f := by funext v; simp
  map_add' g₁ g₂ := by funext v; rfl
  map_smul' r g := by funext v; rfl

/-- `R`-linear isomorphism `Chain3 (m+1) R ≃ₗ[R] (EzNode m → R)` induced by `renormEquiv3D m`. -/
def phi3Equiv (m : ℕ) (R : Type*) [CommRing R] :
    Chain3 (m + 1) R ≃ₗ[R] (EzNode m → R) where
  toFun c e := c ((renormEquiv3D m).symm e)
  invFun e c := e (renormEquiv3D m c)
  left_inv c := by funext x; simp
  right_inv e := by funext y; simp
  map_add' c₁ c₂ := by funext e; rfl
  map_smul' r c := by funext e; rfl

private lemma coe_renormEquiv3D_symm (m : ℕ) (e : EzNode m) :
    ((renormEquiv3D m).symm e).1 = D_uv_inv e.1 := rfl

theorem phi2_d3_uv_eq_d1_z_phi3 (m : ℕ) (R : Type*) [CommRing R] (c : Chain3 (m + 1) R) :
    phi2Equiv m R (d3_uv (m + 1) R c) = d1_z m R (phi3Equiv m R c) := by
  funext v
  rcases v with ⟨⟨U, V, Z⟩, hv⟩
  have hLHS : phi2Equiv m R (d3_uv (m + 1) R c) ⟨(U, V, Z), hv⟩ =
      eval3 (m + 1) R c (D_uv_inv (U, V, Z - 2)) - eval3 (m + 1) R c (D_uv_inv (U, V, Z)) := rfl
  have hRHS : d1_z m R (phi3Equiv m R c) ⟨(U, V, Z), hv⟩ =
      (if h : (U, V, Z - 2) ∈ EzFinset m then c ((renormEquiv3D m).symm ⟨(U, V, Z - 2), h⟩) else 0) -
      (if h : (U, V, Z) ∈ EzFinset m then c ((renormEquiv3D m).symm ⟨(U, V, Z), h⟩) else 0) := rfl
  rw [hLHS, hRHS]
  have h_eq : ∀ z : ℤ,
      eval3 (m + 1) R c (D_uv_inv (U, V, z)) =
      if h : (U, V, z) ∈ EzFinset m then c ((renormEquiv3D m).symm ⟨(U, V, z), h⟩) else 0 := by
    intro z
    have hiff : D_uv_inv (U, V, z) ∈ CubesFinset (m + 1) ↔ (U, V, z) ∈ EzFinset m := by
      refine ⟨fun h => ?_, D_uv_inv_mem_CubesFinset⟩
      have h' := D_3D_mem_EzFinset h
      change D_uv (D_uv_inv (U, V, z)) ∈ EzFinset m at h'
      rwa [D_uv_right_inv] at h'
    unfold eval3
    by_cases hz : (U, V, z) ∈ EzFinset m
    · rw [dif_pos (hiff.mpr hz), dif_pos hz]
      congr 1
    · rw [dif_neg (fun h => hz (hiff.mp h)), dif_neg hz]
  rw [h_eq (Z - 2), h_eq Z]

/-! ## Part 2: Exact Matrix Reindexing & Isospectrality Over `ℝ` -/

lemma L3_uv_isHermitian (m : ℕ) : (L3_uv m).IsHermitian := by
  simp [L3_uv, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma L1_z_isHermitian (m : ℕ) : (L1_z m).IsHermitian := by
  simp [L1_z, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma reindex_d3_uvMatrix (m : ℕ) :
    Matrix.reindex (renormEquivUV m) (renormEquiv3D m) (d3_uvMatrix (m + 1)) = d1_zMatrix m := by
  ext v e
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, d3_uvMatrix, d1_zMatrix,
    renormEquivUV, renormEquiv3D, Equiv.coe_fn_symm_mk]
  have htop : D_uv_inv v.1 = ((D_uv_inv e.1).1, (D_uv_inv e.1).2.1, (D_uv_inv e.1).2.2 + 2) ↔
      v.1 = (e.1.1, e.1.2.1, e.1.2.2 + 2) := by
    rw [← D_uv_inv_shift_z e.1 2]
    exact ⟨fun h => by have := congrArg D_uv h; simpa [D_uv_right_inv] using this,
           fun h => by rw [h]⟩
  have hbot : D_uv_inv v.1 = D_uv_inv e.1 ↔ v.1 = e.1 :=
    ⟨fun h => by have := congrArg D_uv h; simpa [D_uv_right_inv] using this,
     fun h => by rw [h]⟩
  simp only [htop, hbot]

lemma reindex_L3_uv_eq_L1_z (m : ℕ) :
    Matrix.reindex (renormEquivUV m) (renormEquivUV m) (L3_uv (m + 1)) = L1_z m := by
  unfold L3_uv L1_z
  rw [← reindex_d3_uvMatrix m]
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Equiv.sum_comp (renormEquiv3D m).symm]

theorem theorem7_operator_renorm_duality_proof (m : ℕ) (_hm : 1 ≤ m) :
    (∀ (R : Type*) [CommRing R],
      ∃ (Φ₂ : (FuvNode (m + 1) → R) ≃ₗ[R] Chain0 m R)
        (Φ₃ : Chain3 (m + 1) R ≃ₗ[R] (EzNode m → R)),
        ∀ c : Chain3 (m + 1) R, Φ₂ (d3_uv (m + 1) R c) = d1_z m R (Φ₃ c)) ∧
    ∃ (hL3 : (L3_uv (m + 1)).IsHermitian) (hL1 : (L1_z m).IsHermitian),
      (L3_uv (m + 1)).charpoly = (L1_z m).charpoly ∧
      Finset.univ.val.map hL3.eigenvalues =
        Finset.univ.val.map hL1.eigenvalues := by
  refine ⟨fun R _ => ⟨phi2Equiv m R, phi3Equiv m R, phi2_d3_uv_eq_d1_z_phi3 m R⟩, ?_⟩
  refine ⟨L3_uv_isHermitian (m + 1), L1_z_isHermitian m, ?_, ?_⟩
  · rw [← Matrix.charpoly_reindex (renormEquivUV m), reindex_L3_uv_eq_L1_z m]
  · have hcp : (L3_uv (m + 1)).charpoly = (L1_z m).charpoly := by
      rw [← Matrix.charpoly_reindex (renormEquivUV m), reindex_L3_uv_eq_L1_z m]
    have h1 := (L3_uv_isHermitian (m + 1)).roots_charpoly_eq_eigenvalues
    have h2 := (L1_z_isHermitian m).roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1 h2
    rw [← h1, ← h2, hcp]

end StellatedTower
