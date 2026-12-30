import StellatedTower.FiberDecomposition
import ForMathlib.PathGraphSpectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Order

/-!
# StellatedTower.MatrixSpectrum

Theorem 4c:
Complete spectral theorem for the real symmetric Dirac dipole operator `H_z(m)`:
1. `H_z_isHermitian`: `(H_z m).IsHermitian`.
2. `charpoly_H_z`: exact characteristic polynomial factorization
   `(H_z m).charpoly = X^{4·C(m+1,3)} * ∏_{r=1}^m (S_{2r}(X))^{2(m+1-r)}`.
3. `eigenvalues_H_z`: exact multiset equality
   `Finset.univ.val.map (H_z_isHermitian m).eigenvalues = chebyshevSpectrum m`.
4. Root identity `U_{2r}(cos(π(j+1)/(2r+1))) = 0`.
-/

namespace StellatedTower

open Matrix Polynomial ForMathlib

/-- `H_z m` is real symmetric, hence Hermitian. -/
theorem H_z_isHermitian (m : ℕ) : (H_z m).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, H_z, of_apply, verticalAdj]
  by_cases h : b.1.1 = a.1.1 ∧ b.1.2.1 = a.1.2.1 ∧ (b.1.2.2 + 2 = a.1.2.2 ∨ a.1.2.2 + 2 = b.1.2.2)
  · have h' : a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ (a.1.2.2 + 2 = b.1.2.2 ∨ b.1.2.2 + 2 = a.1.2.2) :=
      ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ (a.1.1 = b.1.1 ∧ a.1.2.1 = b.1.2.1 ∧ (a.1.2.2 + 2 = b.1.2.2 ∨ b.1.2.2 + 2 = a.1.2.2)) :=
      fun hc => h ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩
    rw [if_neg h, if_neg h']

/-- Block-diagonal path matrix on `Σ i : I, Fin (len i)`. -/
def blockPathMatrix {I : Type*} [DecidableEq I] (len : I → ℕ) :
    Matrix (Σ i : I, Fin (len i)) (Σ i : I, Fin (len i)) ℝ :=
  Matrix.of fun a b =>
    if a.1 = b.1 ∧ (a.2.1 + 1 = b.2.1 ∨ b.2.1 + 1 = a.2.1) then 1 else 0

/-- Under `fiberEquiv m`, `H_z m` reindexes identically to `blockPathMatrix (fiberLen m)`. -/
theorem reindex_H_z_eq_blockPath (m : ℕ) :
    Matrix.reindex (fiberEquiv m) (fiberEquiv m) (H_z m) = blockPathMatrix (fiberLen m) := by
  ext a b
  obtain ⟨a', rfl⟩ := (fiberEquiv m).surjective a
  obtain ⟨b', rfl⟩ := (fiberEquiv m).surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    H_z, blockPathMatrix, of_apply]
  have hiff := fiberEquiv_adj_iff m a' b'
  by_cases h : (fiberEquiv m a').1 = (fiberEquiv m b').1 ∧
      ((fiberEquiv m a').2.1 + 1 = (fiberEquiv m b').2.1 ∨
       (fiberEquiv m b').2.1 + 1 = (fiberEquiv m a').2.1)
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun hc => h (hiff.1 hc)), if_neg h]

/-- Characteristic polynomial of `blockPathMatrix len` is the product of path charpolys. -/
theorem charpoly_blockPathMatrix {I : Type*} [Fintype I] [DecidableEq I] (len : I → ℕ)
    (hlen : ∀ i, 0 < len i) :
    (blockPathMatrix len).charpoly = ∏ i : I, (pathAdjMatrix (len i)).charpoly := by
  -- Transport `I` to `Fin (Fintype.card I)` so we have a `LinearOrder` for `BlockTriangular.charpoly_eq`!
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let b : (Σ i : I, Fin (len i)) → Fin (Fintype.card I) := fun x => eI x.1
  have hbt : (blockPathMatrix len).BlockTriangular b := by
    intro x y hlt
    simp only [blockPathMatrix, of_apply]
    have hne : x.1 ≠ y.1 := fun heq => ne_of_lt hlt (by simp [b, heq])
    simp [hne]
  rw [hbt.charpoly_eq]
  have himg : Finset.image b Finset.univ = Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨eI.symm k, ⟨0, hlen (eI.symm k)⟩⟩, by simp [b]⟩
  rw [himg]
  -- Reindex the product `∏ k : Fin (Fintype.card I)` back to `∏ i : I`
  rw [← Fintype.prod_equiv eI _ (fun k => ((blockPathMatrix len).toSquareBlock b k).charpoly) (fun _ => rfl)]
  refine Finset.prod_congr rfl fun i _ => ?_
  -- Equivalence `{x // b x = eI i} ≃ Fin (len i)`
  let eBlk : { x : Σ j : I, Fin (len j) // b x = eI i } ≃ Fin (len i) :=
    { toFun := fun ⟨⟨j, t⟩, hj⟩ => (eI.injective hj) ▸ t
      invFun := fun t => ⟨⟨i, t⟩, rfl⟩
      left_inv := fun ⟨⟨j, t⟩, hj⟩ => by
        have hij : j = i := eI.injective hj
        subst hij; rfl
      right_inv := fun t => rfl }
  rw [← Matrix.charpoly_reindex eBlk]
  congr 1
  ext t s
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    blockPathMatrix, pathAdjMatrix, of_apply, eBlk, Equiv.coe_fn_symm_mk]
  simp

/-- Exact characteristic polynomial factorization of `H_z m`. -/
theorem charpoly_H_z (m : ℕ) :
    (H_z m).charpoly =
      Polynomial.X ^ (4 * Nat.choose (m + 1) 3) *
        ∏ r ∈ Finset.Icc 1 m, (Polynomial.Chebyshev.S ℝ (2 * r)) ^ (2 * (m + 1 - r)) := by
  have hpos : ∀ i : FiberIndex m, 0 < fiberLen m i := by
    intro i
    rcases i with r | uv
    · simp [fiberLen]
    · have hmem := chainHalfLen_mem_Icc uv.2
      rw [Finset.mem_Icc] at hmem
      simp only [fiberLen]; omega
  rw [← Matrix.charpoly_reindex (fiberEquiv m), reindex_H_z_eq_blockPath,
    charpoly_blockPathMatrix (fiberLen m) hpos]
  simp only [charpoly_pathAdjMatrix]
  -- Split product over `FiberIndex m = RayNode ⊕ ChainCol`
  rw [Fintype.prod_sum_type]
  congr 1
  · -- Ray factor: `∏ _ : {x // x ∈ RayFinset m}, S ℝ 1 = X ^ (4 * C(m+1, 3))`
    simp only [fiberLen, Nat.cast_one, Polynomial.Chebyshev.S_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe]
    rw [(theorem1_zone_cardinalities_proof m).2.2]
  · -- Chain factor: group `ChainCols m` by `chainHalfLen m uv ∈ Icc 1 m`
    have hmaps : ∀ uv : { uv : ℤ × ℤ // uv ∈ ChainCols m },
        uv ∈ (Finset.univ : Finset { uv : ℤ × ℤ // uv ∈ ChainCols m }) →
        chainHalfLen m uv.1 ∈ Finset.Icc 1 m :=
      fun uv _ => chainHalfLen_mem_Icc uv.2
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hcongr : ∀ uv ∈ Finset.univ.filter (fun uv : { uv : ℤ × ℤ // uv ∈ ChainCols m } =>
        chainHalfLen m uv.1 = r),
        Polynomial.Chebyshev.S ℝ (fiberLen m (Sum.inr uv)) =
        Polynomial.Chebyshev.S ℝ (2 * r) := by
      intro uv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      simp [fiberLen, huv]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    congr 1
    -- Match cardinality of subtype filter to `((ChainCols m).filter ...).card`
    have hcard : (Finset.univ.filter (fun uv : { uv : ℤ × ℤ // uv ∈ ChainCols m } =>
        chainHalfLen m uv.1 = r)).card =
        ((ChainCols m).filter (fun uv => chainHalfLen m uv = r)).card := by
      refine Finset.card_nbij (fun x => x.1) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨x.2, hx⟩
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro uv huv
        simp only [Finset.mem_coe, Finset.mem_filter] at huv
        refine ⟨⟨uv, huv.1⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, huv.2]
    rw [hcard, card_ChainCols_at_radius hr]

/-- Nonzero helper for `Polynomial.Chebyshev.S ℝ k`. -/
theorem chebyshevS_ne_zero (k : ℕ) : (Polynomial.Chebyshev.S ℝ k) ≠ 0 := by
  rw [← charpoly_pathAdjMatrix k]
  exact (Matrix.charpoly_monic _).ne_zero

/-- Complete eigenvalue multiset of `H_z m` equals `chebyshevSpectrum m`. -/
theorem eigenvalues_H_z (m : ℕ) :
    Finset.univ.val.map (H_z_isHermitian m).eigenvalues = chebyshevSpectrum m := by
  have hroots := (H_z_isHermitian m).roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at hroots
  rw [← hroots, charpoly_H_z m]
  have h1 : (Polynomial.X : ℝ[X]) ^ (4 * Nat.choose (m + 1) 3) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have h2 : (∏ r ∈ Finset.Icc 1 m,
      (Polynomial.Chebyshev.S ℝ (2 * r)) ^ (2 * (m + 1 - r))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (chebyshevS_ne_zero (2 * r))
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_pow,
    Polynomial.roots_prod _ _ h2]
  unfold chebyshevSpectrum
  congr 1
  · exact Multiset.nsmul_singleton (0 : ℝ) _
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hcast : (2 : ℤ) * (r : ℤ) = ((2 * r : ℕ) : ℤ) := by push_cast; rfl
    rw [Polynomial.roots_pow, hcast, roots_S_real (2 * r)]

theorem theorem4_chebyshev_spectrum_proof (m : ℕ) :
    ∃ hH : (H_z m).IsHermitian,
      Finset.univ.val.map hH.eigenvalues = chebyshevSpectrum m ∧
      (H_z m).charpoly =
        Polynomial.X ^ (4 * Nat.choose (m + 1) 3) *
          ∏ r ∈ Finset.Icc 1 m, (Polynomial.Chebyshev.S ℝ (2 * r)) ^ (2 * (m + 1 - r)) ∧
      ∀ r ∈ Finset.Icc 1 m, ∀ j ∈ Finset.range (2 * r),
        (Polynomial.Chebyshev.U ℝ (2 * r)).eval
          (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ))) = 0 :=
  ⟨H_z_isHermitian m, eigenvalues_H_z m, charpoly_H_z m,
    fun _r _ _j hj => eval_U_path_root hj⟩

end StellatedTower
