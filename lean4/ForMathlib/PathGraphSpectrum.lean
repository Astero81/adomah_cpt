import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev
import StellatedTower.Defs

/-!
# ForMathlib.PathGraphSpectrum

Complete spectral theory of the path graph adjacency matrix `A(P_k)` (`pathAdjMatrix k`):
1. `pathAdjMatrix_isHermitian`: real symmetry / Hermiticity.
2. `charpoly_pathAdjMatrix`: exact identity `charpoly (A(P_k)) = Polynomial.Chebyshev.S ℝ k`
   (= `U_k(X / 2)`), proved by Laplace expansion (`det_succ_row_zero` + `det_succ_column_zero`).
3. `roots_S_real`: exact multiset of all roots of `S ℝ k` is `pathSpectrum k = {2 cos(πj/(k+1))}`.
4. `eigenvalues_pathAdjMatrix`: complete eigenvalue multiset of `A(P_k)` equals `pathSpectrum k`.
5. `pathAdjMatrix_mulVec_sine`: explicit sine eigenvectors `ψ_j(t) = sin((j+1)(t+1)π/(k+1))`.
-/

namespace ForMathlib

open Matrix Polynomial StellatedTower

/-- `pathAdjMatrix k` is real symmetric, hence Hermitian. -/
theorem pathAdjMatrix_isHermitian (k : ℕ) : (pathAdjMatrix k).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, pathAdjMatrix, of_apply]
  by_cases h : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
  · have h' : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := h.symm
    simp [h, h']
  · have h' : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := fun hc => h hc.symm
    simp [h, h']

/-- Submatrix identity: deleting row `0` and column `0` of `(pathAdjMatrix (k+1)).charmatrix`
gives `(pathAdjMatrix k).charmatrix`. -/
private theorem charmatrix_pathAdj_submatrix_succ (k : ℕ) :
    (pathAdjMatrix (k + 1)).charmatrix.submatrix Fin.succ Fin.succ =
      (pathAdjMatrix k).charmatrix := by
  refine Matrix.ext fun i j => ?_
  simp only [submatrix_apply, charmatrix, sub_apply, scalar_apply, map_apply, pathAdjMatrix, of_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ (i.1 + 1 + 1 = i.1 + 1 ∨ i.1 + 1 + 1 = i.1 + 1) := by omega
    have h2 : ¬ (i.1 + 1 = i.1 ∨ i.1 + 1 = i.1) := by omega
    simp [Matrix.diagonal_apply, h1, h2]
  · have hsucc : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
    have h1 : (i.1 + 1 + 1 = j.1 + 1 ∨ j.1 + 1 + 1 = i.1 + 1) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
      omega
    simp [Matrix.diagonal_apply, hij, hsucc, h1]

/-- Exact characteristic polynomial of `A(P_k)` is the monic Chebyshev polynomial `S ℝ k`. -/
theorem charpoly_pathAdjMatrix (k : ℕ) :
    (pathAdjMatrix k).charpoly = Polynomial.Chebyshev.S ℝ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Matrix.charpoly_isEmpty, Nat.cast_zero, Polynomial.Chebyshev.S_zero]
    | 1 =>
      have h0 : pathAdjMatrix 1 = 0 := by
        ext i j
        have hi : i.1 = 0 := by omega
        have hj : j.1 = 0 := by omega
        simp [pathAdjMatrix, hi, hj]
      rw [h0, Matrix.charpoly_zero, Fintype.card_fin, pow_one, Nat.cast_one, Polynomial.Chebyshev.S_one]
    | k + 2 =>
      unfold Matrix.charpoly
      set M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ[X] := (pathAdjMatrix (k + 2)).charmatrix
      rw [Matrix.det_succ_row_zero M]
      -- Only `j = 0` and `j = 1` are nonzero in row 0 of `M`!
      have hrow0 : ∀ j : Fin (k + 2),
          M 0 j = if j = 0 then Polynomial.X else if j = 1 then -1 else 0 := by
        intro j
        simp only [M, charmatrix, sub_apply, scalar_apply, diagonal_apply, map_apply,
          pathAdjMatrix, of_apply]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hj1 : j = 1
          · subst hj1
            have hne : (0 : Fin (k + 2)) ≠ 1 := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
          · have hne0 : (0 : Fin (k + 2)) ≠ j := fun h => hj0 h.symm
            have hne1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
            have hnot : ¬ ((0 : Fin (k + 2)).1 + 1 = j.1 ∨ j.1 + 1 = (0 : Fin (k + 2)).1) := by
              simp only [Fin.val_zero]; omega
            simp [hne0, hj0, hj1, Ne.symm hne1]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin k,
          (-1 : ℝ[X]) ^ ((j.succ.succ : ℕ)) * M 0 j.succ.succ *
            (M.submatrix Fin.succ j.succ.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne0 : j.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have hne1 : j.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [hrow0, if_neg hne0, if_neg hne1, mul_zero, zero_mul]
      rw [hrest, add_zero]
      -- Term `j = 0`
      have hM00 : M 0 0 = Polynomial.X := by rw [hrow0, if_pos rfl]
      have hterm0 : (-1 : ℝ[X]) ^ (0 : Fin (k + 2)).1 * M 0 0 *
          (M.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det =
          Polynomial.X * (pathAdjMatrix (k + 1)).charpoly := by
        rw [Fin.val_zero, pow_zero, one_mul, hM00, Fin.succAbove_zero]
        unfold Matrix.charpoly
        rw [charmatrix_pathAdj_submatrix_succ (k + 1)]
      -- Term `j = 1`
      have h1val : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
      have hM01 : M 0 (0 : Fin (k + 1)).succ = -1 := by
        have h10 : (1 : Fin (k + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
        rw [h1val, hrow0, if_neg h10, if_pos rfl]
      set N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ[X] :=
        M.submatrix Fin.succ ((0 : Fin (k + 1)).succ.succAbove)
      have hcol0 : ∀ i : Fin (k + 1), N i 0 = if i = 0 then -1 else 0 := by
        intro i
        have h0above : ((0 : Fin (k + 1)).succ.succAbove 0) = (0 : Fin (k + 2)) := by
          simp [Fin.succAbove]
        simp only [N, submatrix_apply, h0above, M, charmatrix, sub_apply, scalar_apply,
          diagonal_apply, map_apply, pathAdjMatrix, of_apply]
        by_cases hi0 : i = 0
        · subst hi0
          have hne : (0 : Fin (k + 1)).succ ≠ 0 := Fin.succ_ne_zero 0
          simp [hne]
        · have hne0 : i.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero i
          have hne1 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have hnot : ¬ (i.succ.1 + 1 = (0 : Fin (k + 2)).1 ∨ (0 : Fin (k + 2)).1 + 1 = i.succ.1) := by
            simp only [Fin.val_succ, Fin.val_zero]; omega
          simp [hne0, hnot, hi0]
      have hdetN : N.det = -(pathAdjMatrix k).charpoly := by
        rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
        have hrestN : ∑ i : Fin k,
            (-1 : ℝ[X]) ^ (i.succ : ℕ) * N i.succ 0 *
              (N.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcol0, if_neg (Fin.succ_ne_zero i), mul_zero, zero_mul]
        rw [hrestN, add_zero, Fin.val_zero, pow_zero, one_mul, hcol0, if_pos rfl,
          Fin.succAbove_zero]
        have hsubN : N.submatrix Fin.succ Fin.succ = (pathAdjMatrix k).charmatrix := by
          have h1 : ∀ j : Fin k, ((0 : Fin (k + 1)).succ.succAbove j.succ) = j.succ.succ := by
            intro j
            apply Fin.ext
            simp [Fin.succAbove, Fin.lt_def]
          refine Matrix.ext fun i j => ?_
          simp only [N, submatrix_apply, h1]
          have h2 := congrFun (congrFun (charmatrix_pathAdj_submatrix_succ (k + 1)) i.succ) j.succ
          have h3 := congrFun (congrFun (charmatrix_pathAdj_submatrix_succ k) i) j
          exact h2.trans h3
        rw [hsubN]
        unfold Matrix.charpoly
        ring
      have hterm1 : (-1 : ℝ[X]) ^ ((0 : Fin (k + 1)).succ : ℕ) * M 0 (0 : Fin (k + 1)).succ * N.det =
          -(pathAdjMatrix k).charpoly := by
        rw [hM01, hdetN]
        simp only [Fin.val_succ, Fin.val_zero, zero_add, pow_one]
        ring
      rw [hterm0, hterm1]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hcheb := Polynomial.Chebyshev.S_add_two ℝ (k : ℤ)
      have h1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [h1, h2, hcheb]
      ring

/-- Exact multiset of roots of the monic Chebyshev polynomial `S ℝ k` is `pathSpectrum k`. -/
theorem roots_S_real (k : ℕ) :
    (Polynomial.Chebyshev.S ℝ k).roots = pathSpectrum k := by
  have hnodup : (pathSpectrum k).Nodup := by
    unfold pathSpectrum
    refine (Finset.range k).nodup_map_iff_injOn.mpr ?_
    intro x hx y hy hxy
    have hcos : Real.cos (((x + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)) =
        Real.cos (((y + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)) := by linarith
    have hxmem : ((x + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      rw [Finset.mem_coe, Finset.mem_range] at hx
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hle : ((x + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show x + 1 ≤ k + 1 by omega)
      nlinarith [Real.pi_pos]
    have hymem : ((y + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      rw [Finset.mem_coe, Finset.mem_range] at hy
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hle : ((y + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show y + 1 ≤ k + 1 by omega)
      nlinarith [Real.pi_pos]
    have heq := Real.injOn_cos hxmem hymem hcos
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnum : ((x + 1 : ℕ) : ℝ) = ((y + 1 : ℕ) : ℝ) := by
      have := (div_left_inj' hk).1 heq
      exact mul_right_cancel₀ hpi this
    have : x + 1 = y + 1 := by exact_mod_cast hnum
    omega
  have hdeg : (Polynomial.Chebyshev.S ℝ k).degree = k := by
    rw [← charpoly_pathAdjMatrix k]
    simpa [Fintype.card_fin] using (pathAdjMatrix k).charpoly_degree_eq_dim
  have hfin : pathSpectrum k =
      ((Finset.range k).image fun j =>
        2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ))).val := by
    rw [Finset.image_val_of_injOn]
    · rfl
    · exact (Finset.range k).nodup_map_iff_injOn.mp hnodup
  rw [hfin]
  refine Polynomial.roots_eq_of_degree_eq_card (fun x hx => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj
    set θ : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)
    have hsin_pos : 0 < Real.sin θ := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ (by positivity)]
      have hlt : ((j + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 1 < k + 1 by omega)
      nlinarith [Real.pi_pos]
    have hprod : (Polynomial.Chebyshev.S ℝ k).eval (2 * Real.cos θ) * Real.sin θ = 0 := by
      rw [Polynomial.Chebyshev.S_two_mul_real_cos]
      have harg : (((k : ℤ) : ℝ) + 1) * θ = ((j + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [θ]; push_cast; field_simp
      rw [harg]
      exact Real.sin_nat_mul_pi (j + 1)
    exact (mul_eq_zero.1 hprod).resolve_right (ne_of_gt hsin_pos)
  · rw [Finset.card_image_of_injOn ((Finset.range k).nodup_map_iff_injOn.mp hnodup),
      Finset.card_range, hdeg]

/-- Every eigenvalue `E = 2 cos(π(j+1)/(k+1))` satisfies `U_k(E/2) = 0`. -/
theorem eval_U_path_root {k j : ℕ} (hj : j ∈ Finset.range k) :
    (Polynomial.Chebyshev.U ℝ k).eval
      (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ))) = 0 := by
  rw [Finset.mem_range] at hj
  set θ : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)
  have hsin_pos : 0 < Real.sin θ := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    have hlt : ((j + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 1 < k + 1 by omega)
    nlinarith [Real.pi_pos]
  have hprod : (Polynomial.Chebyshev.U ℝ k).eval (Real.cos θ) * Real.sin θ = 0 := by
    rw [Polynomial.Chebyshev.U_real_cos]
    have harg : (((k : ℤ) : ℝ) + 1) * θ = ((j + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [θ]; push_cast; field_simp
    rw [harg]
    exact Real.sin_nat_mul_pi (j + 1)
  exact (mul_eq_zero.1 hprod).resolve_right (ne_of_gt hsin_pos)

/-- Complete eigenvalue multiset of the Hermitian matrix `pathAdjMatrix k`. -/
theorem eigenvalues_pathAdjMatrix (k : ℕ) :
    Finset.univ.val.map (pathAdjMatrix_isHermitian k).eigenvalues = pathSpectrum k := by
  rw [← roots_S_real k, ← charpoly_pathAdjMatrix k]
  exact ((pathAdjMatrix_isHermitian k).roots_charpoly_eq_eigenvalues).symm

/-- Explicit sine eigenvector `ψ_j(t) = sin((j+1)(t+1)π/(k+1))` of `A(P_k)`. -/
noncomputable def pathSineVec (k j : ℕ) : Fin k → ℝ :=
  fun t => Real.sin (((j + 1 : ℕ) : ℝ) * ((t.1 + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ))

/-- Eigenvalue equation `A(P_k) ψ_j = (2 cos((j+1)π/(k+1))) • ψ_j`. -/
theorem pathAdjMatrix_mulVec_sine (k j : ℕ) :
    (pathAdjMatrix k).mulVec (pathSineVec k j) =
      (2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ))) • pathSineVec k j := by
  funext t
  set θ : ℝ := ((j + 1 : ℕ) : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)
  have hpsi : ∀ s : Fin k, pathSineVec k j s = Real.sin (((s.1 + 1 : ℕ) : ℝ) * θ) := by
    intro s; unfold pathSineVec; congr 1; dsimp [θ]; ring
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, pathAdjMatrix, of_apply]
  have htrig : 2 * Real.cos θ * Real.sin (((t.1 + 1 : ℕ) : ℝ) * θ) =
      Real.sin (((t.1 : ℕ) : ℝ) * θ) + Real.sin (((t.1 + 2 : ℕ) : ℝ) * θ) := by
    have hadd := Real.sin_add (((t.1 + 1 : ℕ) : ℝ) * θ) θ
    have hsub := Real.sin_sub (((t.1 + 1 : ℕ) : ℝ) * θ) θ
    have ha : ((t.1 + 1 : ℕ) : ℝ) * θ + θ = ((t.1 + 2 : ℕ) : ℝ) * θ := by push_cast; ring
    have hs : ((t.1 + 1 : ℕ) : ℝ) * θ - θ = ((t.1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [ha] at hadd
    rw [hs] at hsub
    linarith
  rw [hpsi t, htrig]
  -- Evaluate the sparse sum `∑ s : Fin k, (if t+1=s ∨ s+1=t then 1 else 0) * ψ(s)`
  have hsplit : ∑ s : Fin k, (if t.1 + 1 = s.1 ∨ s.1 + 1 = t.1 then (1 : ℝ) else 0) * pathSineVec k j s =
      (∑ s : Fin k, if s.1 + 1 = t.1 then pathSineVec k j s else 0) +
      (∑ s : Fin k, if t.1 + 1 = s.1 then pathSineVec k j s else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : s.1 + 1 = t.1
    · have h2 : ¬ (t.1 + 1 = s.1) := by omega
      simp [h1, h2]
    · by_cases h2 : t.1 + 1 = s.1
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hsplit]
  have hleft : (∑ s : Fin k, if s.1 + 1 = t.1 then pathSineVec k j s else 0) =
      Real.sin (((t.1 : ℕ) : ℝ) * θ) := by
    by_cases ht0 : t.1 = 0
    · simp [ht0]
    · let prev : Fin k := ⟨t.1 - 1, by omega⟩
      rw [Finset.sum_eq_single prev]
      · have hp : prev.1 + 1 = t.1 := by dsimp [prev]; omega
        rw [if_pos hp, hpsi prev]; congr 2; exact_mod_cast hp
      · intro s _ hne
        rw [if_neg]; intro hc; exact hne (Fin.ext (by dsimp [prev]; omega))
      · intro h; exact absurd (Finset.mem_univ prev) h
  have hright : (∑ s : Fin k, if t.1 + 1 = s.1 then pathSineVec k j s else 0) =
      Real.sin (((t.1 + 2 : ℕ) : ℝ) * θ) := by
    by_cases htlast : t.1 + 1 < k
    · let nxt : Fin k := ⟨t.1 + 1, htlast⟩
      rw [Finset.sum_eq_single nxt]
      · rw [if_pos rfl, hpsi nxt]
      · intro s _ hne
        rw [if_neg]; intro hc; exact hne (Fin.ext (by dsimp [nxt]; omega))
      · intro h; exact absurd (Finset.mem_univ nxt) h
    · have htk : t.1 + 1 = k := by omega
      have hzero : ∑ s : Fin k, (if t.1 + 1 = s.1 then pathSineVec k j s else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg]; omega
      rw [hzero]
      have harg : ((t.1 + 2 : ℕ) : ℝ) * θ = ((j + 1 : ℕ) : ℝ) * Real.pi := by
        have ht2 : t.1 + 2 = k + 1 := by omega
        rw [ht2]; dsimp [θ]; field_simp
      rw [harg, Real.sin_nat_mul_pi]
  rw [hleft, hright]

end ForMathlib
