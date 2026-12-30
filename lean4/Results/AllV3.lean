import StellatedTower.EhrhartGeometry
import StellatedTower.EhrhartCentered
import StellatedTower.EhrhartFiniteBase
import StellatedTower.EhrhartPhaseTransition

/-!
# Results.AllV3 — Verified Solution Module for ADOMAH v3.1 (Non-Convex Ehrhart Theory & Two-Sided Phase Transition, ALL `d ≥ 1`)

Zero `sorry`, zero `native_decide`, zero custom axioms, strictly
`{propext, Quot.sound, Classical.choice}`. Every signature matches `ChallengeV3.lean` identically.
-/

namespace ResultsV3

open StellatedTower.Ehrhart
open scoped BigOperators

theorem theorem9_geometry_integrality_and_reflexivity (d : ℕ) :
    ((fun _ : Fin (d + 1) => (1 : ℝ)) ∈ Q_poly d ∧
      Q_poly d ⊆ hyperplane d ∧
      ∀ v : Fin (d + 1) → ℝ,
        (∑ i, v i = 0) → (∀ i, |v i| ≤ 1) → (fun i => 1 + v i) ∈ Q_poly d) ∧
    (∀ x ∈ (Q_poly d).extremePoints ℝ,
      (∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2) ∧ (∀ i, ∃ n : ℤ, x i = (n : ℝ))) ∧
    (∀ t : ℕ,
      (T_lattice d t).card = L_T d t ∧
      ((Q_lattice d t).card : ℤ) = L_Q_int d t ∧
      ((Sigma_lattice d t).card : ℤ) = L_Sigma_int d t) ∧
    (∀ t : ℕ, 1 ≤ t →
      (T_interior d t).card = (T_lattice d (t - 1)).card ∧
      (Q_interior d t).card = (Q_lattice d (t - 1)).card) :=
  ⟨Q_poly_full_dim d,
   fun _ hx => Q_poly_extreme_integral d hx,
   fun t => ⟨T_lattice_card d t, Q_lattice_card d t, Sigma_lattice_card d t⟩,
   fun t ht => ⟨T_interior_card d t ht, Q_interior_card d t ht⟩⟩

theorem theorem9_ehrhart_reciprocity_and_palindromicity (d : ℕ) :
    (∀ t : ℕ,
      (ehrhartPoly_T d).eval (t : ℝ) = (L_T d t : ℝ) ∧
      (ehrhartPoly_Q d).eval (t : ℝ) = (L_Q_int d t : ℝ) ∧
      (ehrhartPoly_Sigma d).eval (t : ℝ) = (L_Sigma_int d t : ℝ)) ∧
    (∀ x : ℝ,
      (ehrhartPoly_T d).eval (-x) = (-1 : ℝ) ^ d * (ehrhartPoly_T d).eval (x - 1) ∧
      (ehrhartPoly_Q d).eval (-x) = (-1 : ℝ) ^ d * (ehrhartPoly_Q d).eval (x - 1) ∧
      (ehrhartPoly_Sigma d).eval (-x) = (-1 : ℝ) ^ d * (ehrhartPoly_Sigma d).eval (x - 1)) ∧
    hStar_Sigma d = Polynomial.C (2 : ℝ) * hStar_T d - hStar_Q d ∧
    IsPalindromic d (hStar_T d) ∧
    IsPalindromic d (hStar_Q d) ∧
    IsPalindromic d (hStar_Sigma d) ∧
    (∀ lam : ℝ, IsPalindromic d (hStar_pencil d lam)) ∧
    (2 ≤ d → hStar_Ray d = Polynomial.X * hStar_RayReduced d ∧ IsPalindromic (d - 2) (hStar_RayReduced d)) :=
  ⟨fun t => ⟨ehrhartPoly_T_eval_nat d t, ehrhartPoly_Q_eval_nat d t, ehrhartPoly_Sigma_eval_nat d t⟩,
   fun x => ⟨ehrhartPoly_T_reciprocity d x, ehrhartPoly_Q_reciprocity d x, ehrhartPoly_Sigma_reciprocity d x⟩,
   hStar_Sigma_eq_two_T_sub_Q d,
   hStar_T_palindromic d,
   hStar_Q_palindromic d,
   hStar_Sigma_palindromic d,
   fun lam => hStar_pencil_palindromic d lam,
   fun hd => ⟨hStar_Ray_eq_X_mul_reduced hd, hStar_RayReduced_palindromic hd⟩⟩

theorem theorem10_Q_centered_and_ehrhart_positivity (d : ℕ) (hd : 1 ≤ d) :
    (∃ q : ℕ → ℝ,
      (∀ m ≤ d / 2, 0 < q m) ∧
      ∀ s : ℝ, (ehrhartPoly_Q d).eval (s - 1 / 2) =
        ∑ m ∈ Finset.range (d / 2 + 1), q m * s ^ (d - 2 * m)) ∧
    (∀ k ≤ d, 0 < (ehrhartPoly_Q d).coeff k) :=
  ⟨⟨qCoeff d, fun _ hm => qCoeff_pos hd hm, ehrhartPoly_Q_centered d⟩,
   fun _ hk => ehrhartPoly_Q_coeff_pos hd hk⟩

theorem theorem11_semi_infinite_pencil (d : ℕ) (hd : 1 ≤ d) (lam : ℝ) (hlam : 1 ≤ lam) :
    HasDistinctNegRealRoots d (hStar_pencil d lam) ∧
    IsStrictlyGammaPositive d (hStar_pencil d lam) :=
  semi_infinite_pencil_real_rooted_and_gamma_pos d hd lam hlam

theorem theorem11_stellated_simplex_real_rooted_and_gamma_pos (d : ℕ) (hd : 1 ≤ d) :
    HasDistinctNegRealRoots d (hStar_Sigma d) ∧
    IsStrictlyGammaPositive d (hStar_Sigma d) :=
  stellated_simplex_real_rooted_and_gamma_pos d hd

theorem theorem11_protruding_ray_real_rooted_and_gamma_pos (d : ℕ) (hd : 2 ≤ d) :
    HasDistinctNegRealRoots (d - 2) (hStar_RayReduced d) ∧
    IsStrictlyGammaPositive (d - 2) (hStar_RayReduced d) :=
  protruding_ray_real_rooted_and_gamma_pos d hd

theorem theorem12a_quantitative_dominance_and_volume_decay :
    (∀ (d k : ℕ), 63 ≤ d → 1 ≤ k → k ≤ d / 2 →
      0 < (-1 : ℝ) ^ k * (hStar_T d).eval (trigPoint d k) ∧
      |(hStar_Q d).eval (trigPoint d k)| ≤
        (4 : ℝ) / 5 * Real.exp (-((529 : ℝ) / 3200 * ((d : ℝ) - 63))) *
          |(hStar_T d).eval (trigPoint d k)|) ∧
    (∀ d : ℕ, (hStar_T d).eval 1 = ((d + 1 : ℕ) : ℝ) ^ d) ∧
    (∀ d : ℕ, 1 ≤ d →
      0 < (hStar_Q d).eval 1 ∧
      (hStar_Q d).eval 1 / (hStar_T d).eval 1 ≤
        (4 / Real.pi) * Real.sqrt ((d + 1 : ℕ) : ℝ) * (2 / Real.exp 1) ^ d) :=
  ⟨fun _ _ hd hk1 hk2 => lemmaB_exponential_decay hd hk1 hk2,
   hStar_T_eval_one,
   fun _ hd => volume_ratio_decay hd⟩

theorem theorem12b_gamma_top_sign_from_root_signature (d : ℕ) (hd : 2 ≤ d)
    (P : Polynomial ℝ) (hpal : IsPalindromic d P) (hP0 : 0 < P.eval 0)
    (hmix : HasMixedRootSignature d P) :
    HasNegativeTopGamma d P :=
  gamma_top_sign_from_root_signature hd hpal hP0 hmix

theorem theorem12c_two_sided_asymptotic_phase_transition :
    (∀ lam : ℝ, 0 < lam →
      ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
        HasDistinctNegRealRoots d (hStar_pencil d lam) ∧
        IsStrictlyGammaPositive d (hStar_pencil d lam)) ∧
    (∀ lam : ℝ, lam < 0 →
      ∃ d₁ : ℕ, 2 ≤ d₁ ∧ ∀ d : ℕ, d₁ ≤ d →
        HasMixedRootSignature d (hStar_pencil d lam) ∧
        HasNegativeTopGamma d (hStar_pencil d lam)) :=
  two_sided_asymptotic_phase_transition

private lemma hStar_Sigma_coeff_eq_int (d k : ℕ) (hk : k ≤ d) :
    (hStar_Sigma d).coeff k = (hStarCoeff_int d (L_Sigma_int d) k : ℝ) := by
  unfold hStar_Sigma hStarPoly_R
  change (Polynomial.lcoeff ℝ k) _ = _
  rw [map_sum]
  have hterm : ∀ j : ℕ, (Polynomial.lcoeff ℝ k)
      (Polynomial.C (hStarCoeff_int d (L_Sigma_int d) j : ℝ) * Polynomial.X ^ j) =
      if k = j then (hStarCoeff_int d (L_Sigma_int d) j : ℝ) else 0 := fun j =>
    Polynomial.coeff_C_mul_X_pow _ _ _
  simp_rw [hterm]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]

theorem witness_v3_ehrhart_anchors :
    (hStar_Sigma 1).coeff 0 = 1 ∧ (hStar_Sigma 1).coeff 1 = 1 ∧
    (hStar_Sigma 2).coeff 0 = 1 ∧ (hStar_Sigma 2).coeff 1 = 10 ∧ (hStar_Sigma 2).coeff 2 = 1 ∧
    (hStar_Sigma 3).coeff 0 = 1 ∧ (hStar_Sigma 3).coeff 1 = 47 ∧
      (hStar_Sigma 3).coeff 2 = 47 ∧ (hStar_Sigma 3).coeff 3 = 1 ∧
    (hStar_Sigma 4).coeff 0 = 1 ∧ (hStar_Sigma 4).coeff 1 = 196 ∧
      (hStar_Sigma 4).coeff 2 = 626 ∧ (hStar_Sigma 4).coeff 3 = 196 ∧ (hStar_Sigma 4).coeff 4 = 1 ∧
    (T_lattice 3 1).card = 35 ∧
    (Q_lattice 3 1).card = 19 ∧
    (Sigma_lattice 3 1).card = 51 := by
  have h10 : hStarCoeff_int 1 (L_Sigma_int 1) 0 = 1 := by decide
  have h11 : hStarCoeff_int 1 (L_Sigma_int 1) 1 = 1 := by decide
  have h20 : hStarCoeff_int 2 (L_Sigma_int 2) 0 = 1 := by decide
  have h21 : hStarCoeff_int 2 (L_Sigma_int 2) 1 = 10 := by decide
  have h22 : hStarCoeff_int 2 (L_Sigma_int 2) 2 = 1 := by decide
  have h30 : hStarCoeff_int 3 (L_Sigma_int 3) 0 = 1 := by decide
  have h31 : hStarCoeff_int 3 (L_Sigma_int 3) 1 = 47 := by decide
  have h32 : hStarCoeff_int 3 (L_Sigma_int 3) 2 = 47 := by decide
  have h33 : hStarCoeff_int 3 (L_Sigma_int 3) 3 = 1 := by decide
  have h40 : hStarCoeff_int 4 (L_Sigma_int 4) 0 = 1 := by decide
  have h41 : hStarCoeff_int 4 (L_Sigma_int 4) 1 = 196 := by decide
  have h42 : hStarCoeff_int 4 (L_Sigma_int 4) 2 = 626 := by decide
  have h43 : hStarCoeff_int 4 (L_Sigma_int 4) 3 = 196 := by decide
  have h44 : hStarCoeff_int 4 (L_Sigma_int 4) 4 = 1 := by decide
  have hT31 : (T_lattice 3 1).card = 35 := by rw [T_lattice_card]; decide
  have hQ31 : (Q_lattice 3 1).card = 19 := by
    have hZ : ((Q_lattice 3 1).card : ℤ) = 19 := by rw [Q_lattice_card]; decide
    exact_mod_cast hZ
  have hS31 : (Sigma_lattice 3 1).card = 51 := by
    have hZ : ((Sigma_lattice 3 1).card : ℤ) = 51 := by rw [Sigma_lattice_card]; decide
    exact_mod_cast hZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT31, hQ31, hS31⟩
  · rw [hStar_Sigma_coeff_eq_int 1 0 (by omega), h10]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 1 1 (by omega), h11]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 2 0 (by omega), h20]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 2 1 (by omega), h21]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 2 2 (by omega), h22]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 3 0 (by omega), h30]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 3 1 (by omega), h31]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 3 2 (by omega), h32]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 3 3 (by omega), h33]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 4 0 (by omega), h40]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 4 1 (by omega), h41]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 4 2 (by omega), h42]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 4 3 (by omega), h43]; norm_num
  · rw [hStar_Sigma_coeff_eq_int 4 4 (by omega), h44]; norm_num

end ResultsV3
