import StellatedTower.Cardinality
import StellatedTower.Contractibility
import StellatedTower.MatrixSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# StellatedTower.WitnessM4

Concrete anchor (witness) theorems for the physical 8-period periodic system (`m = 4`),
eliminating any possibility of vacuous or drifted definitions:
  - `|S_8| = 120`, `|Core| = |Face| = |Ray| = 40` (20 orbitals per tetrahedron),
  - `|Eu| = 88`, `|Ev| = 80`, `|Ez| = 60`, `|E| = 228`,
  - `|Fuv| = 56`, `|Fuz| = 41`, `|Fvz| = 40`, `|F| = 137`,
  - `|Cubes(4)| = 28`, `|Cubes(5)| = 60` (60 matter orbitals embedded in `S_{10}`),
  - `|ProjUV(4)| = 32` (`2 · 4²`),
  - 40 chiral zero modes, and exact multiplicity 6 for golden-ratio eigenvalues
    `±(1 + √5)/2`, `±(√5 - 1)/2` originating from the six `P_4` chains.
-/

namespace StellatedTower

/-- Exact count of `2 cos(aπ/b)` in `pathSpectrum (2r)` when `0 < a < b` and `b` is odd. -/
private theorem count_cos_in_pathSpectrum {r a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (pathSpectrum (2 * r)).count (2 * Real.cos ((a : ℝ) * Real.pi / (b : ℝ))) =
      if b ∣ (a * (2 * r + 1)) ∧ 0 < a * (2 * r + 1) / b ∧ a * (2 * r + 1) / b ≤ 2 * r
      then 1 else 0 := by
  unfold pathSpectrum
  rw [Multiset.count_map]
  -- Filter `Finset.range (2 * r)` for `j` such that `2 cos((j+1)π/(2r+1)) = 2 cos(aπ/b)`
  have hiff : ∀ j ∈ Finset.range (2 * r),
      (2 * Real.cos ((a : ℝ) * Real.pi / (b : ℝ)) =
        2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ))) ↔
      a * (2 * r + 1) = b * (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hrpos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    have ha_mem : (a : ℝ) * Real.pi / (b : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hbpos]
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hab
      nlinarith [Real.pi_pos]
    have hj_mem : ((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hrpos]
      have : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 1 ≤ 2 * r + 1 by omega)
      nlinarith [Real.pi_pos]
    constructor
    · intro heq
      have hcos : Real.cos ((a : ℝ) * Real.pi / (b : ℝ)) =
          Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ)) := by linarith
      have harg := Real.injOn_cos ha_mem hj_mem hcos
      have hdiv : (a : ℝ) / (b : ℝ) = ((j + 1 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ) := by
        have h1 : (a : ℝ) / (b : ℝ) * Real.pi = ((j + 1 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
          linarith [show (a : ℝ) * Real.pi / (b : ℝ) = (a : ℝ) / (b : ℝ) * Real.pi by ring,
                    show ((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ) =
                         ((j + 1 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ) * Real.pi by ring]
        exact mul_right_cancel₀ Real.pi_ne_zero h1
      have hmul : (a : ℝ) * ((2 * r + 1 : ℕ) : ℝ) = (b : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hbpos) (ne_of_gt hrpos)] at hdiv
        linarith
      exact_mod_cast hmul
    · intro hnat
      have hmul : (a : ℝ) * ((2 * r + 1 : ℕ) : ℝ) = (b : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have harg : (a : ℝ) * Real.pi / (b : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ) := by
        rw [div_eq_div_iff (ne_of_gt hbpos) (ne_of_gt hrpos)]
        linear_combination Real.pi * hmul
      rw [harg]
  have hfilt : (Finset.range (2 * r)).val.filter
      (fun j => 2 * Real.cos ((a : ℝ) * Real.pi / (b : ℝ)) =
        2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((2 * r + 1 : ℕ) : ℝ))) =
      ((Finset.range (2 * r)).filter (fun j => a * (2 * r + 1) = b * (j + 1))).val := by
    change ((Finset.range (2 * r)).filter _).val = _
    congr 1
    exact Finset.filter_congr hiff
  rw [hfilt, Finset.card_val]
  split_ifs with hcond
  · rcases hcond with ⟨⟨k, hk⟩, hlo, hhi⟩
    have hk_eq : a * (2 * r + 1) / b = k := by
      rw [hk, Nat.mul_div_right k (by omega)]
    rw [hk_eq] at hlo hhi
    have hsing : (Finset.range (2 * r)).filter (fun j => a * (2 * r + 1) = b * (j + 1)) = {k - 1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, heq⟩
        have : b * (j + 1) = b * k := by omega
        have : j + 1 = k := Nat.eq_of_mul_eq_mul_left (by omega) this
        omega
      · rintro rfl
        refine ⟨by omega, ?_⟩
        rw [hk, Nat.sub_add_cancel hlo]
    rw [hsing, Finset.card_singleton]
  · have hemp : (Finset.range (2 * r)).filter (fun j => a * (2 * r + 1) = b * (j + 1)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hj heq
      apply hcond
      refine ⟨⟨j + 1, heq⟩, ?_, ?_⟩
      · rw [heq, Nat.mul_div_right _ (by omega)]; omega
      · rw [heq, Nat.mul_div_right _ (by omega)]; omega
    rw [hemp, Finset.card_empty]

/-- No even path `P_{2r}` has `0` as an eigenvalue (since `2(j+1) ≠ 2r+1`). -/
private theorem count_zero_pathSpectrum_even (r : ℕ) :
    (pathSpectrum (2 * r)).count 0 = 0 := by
  have h0 : (0 : ℝ) = 2 * Real.cos (((1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) := by
    simp [Real.cos_pi_div_two]
  rw [h0, count_cos_in_pathSpectrum (a := 1) (b := 2) (by omega) (by omega)]
  rw [if_neg]
  rintro ⟨⟨k, hk⟩, _, _⟩
  omega

/-- Exact trigonometric values for the four golden-ratio eigenvalues `2 cos(aπ/5)`. -/
private theorem two_cos_pi_div_five :
    2 * Real.cos ((1 : ℝ) * Real.pi / (5 : ℝ)) = (1 + Real.sqrt 5) / 2 := by
  rw [one_mul, Real.cos_pi_div_five]; ring

private theorem two_cos_two_pi_div_five :
    2 * Real.cos ((2 : ℝ) * Real.pi / (5 : ℝ)) = (Real.sqrt 5 - 1) / 2 := by
  have h2 : (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem two_cos_three_pi_div_five :
    2 * Real.cos ((3 : ℝ) * Real.pi / (5 : ℝ)) = -((Real.sqrt 5 - 1) / 2) := by
  have h3 : (3 : ℝ) * Real.pi / 5 = Real.pi - (2 : ℝ) * Real.pi / 5 := by ring
  rw [h3, Real.cos_pi_sub, ← two_cos_two_pi_div_five]; ring

private theorem two_cos_four_pi_div_five :
    2 * Real.cos ((4 : ℝ) * Real.pi / (5 : ℝ)) = -((1 + Real.sqrt 5) / 2) := by
  have h4 : (4 : ℝ) * Real.pi / 5 = Real.pi - (1 : ℝ) * Real.pi / 5 := by ring
  rw [h4, Real.cos_pi_sub, ← two_cos_pi_div_five]; ring

/-- For `a ∈ {1, 2, 3, 4}`, `2 cos(aπ/5)` occurs with exact multiplicity 6 in `chebyshevSpectrum 4`. -/
private theorem count_fifth_in_chebyshevSpectrum_4 {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    (chebyshevSpectrum 4).count (2 * Real.cos ((a : ℝ) * Real.pi / (5 : ℝ))) = 6 := by
  have hne0 : 2 * Real.cos ((a : ℝ) * Real.pi / (5 : ℝ)) ≠ 0 := by
    intro h0
    have hpi2 : Real.cos ((a : ℝ) * Real.pi / (5 : ℝ)) = Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]; linarith
    have hm1 : (a : ℝ) * Real.pi / (5 : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
      have : (a : ℝ) ≤ 5 := by exact_mod_cast (show a ≤ 5 by omega)
      nlinarith [Real.pi_pos]
    have hm2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩; linarith [Real.pi_pos]
    have heq := Real.injOn_cos hm1 hm2 hpi2
    have hlin : (2 * (a : ℝ) - 5) * Real.pi = 0 := by linarith
    have h2a : 2 * (a : ℝ) = 5 := by
      have := (mul_eq_zero.1 hlin).resolve_right Real.pi_ne_zero
      linarith
    have : 2 * a = 5 := by exact_mod_cast h2a
    omega
  unfold chebyshevSpectrum
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    Multiset.count_add, Multiset.count_nsmul, Multiset.count_replicate, if_neg hne0.symm, zero_add]
  have hc1 := count_cos_in_pathSpectrum (r := 1) (a := a) (b := 5) (by omega) (by omega)
  have hc2 := count_cos_in_pathSpectrum (r := 2) (a := a) (b := 5) (by omega) (by omega)
  have hc3 := count_cos_in_pathSpectrum (r := 3) (a := a) (b := 5) (by omega) (by omega)
  have hc4 := count_cos_in_pathSpectrum (r := 4) (a := a) (b := 5) (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hc1 hc2 hc3 hc4
  rw [hc1, hc2, hc3, hc4]
  have h1 : ¬ (5 ∣ a * (2 * 1 + 1) ∧ 0 < a * (2 * 1 + 1) / 5 ∧ a * (2 * 1 + 1) / 5 ≤ 2 * 1) := by
    rintro ⟨⟨k, hk⟩, _, _⟩; omega
  have h2 : 5 ∣ a * (2 * 2 + 1) ∧ 0 < a * (2 * 2 + 1) / 5 ∧ a * (2 * 2 + 1) / 5 ≤ 2 * 2 := by
    refine ⟨⟨a, by ring⟩, ?_, ?_⟩ <;> omega
  have h3 : ¬ (5 ∣ a * (2 * 3 + 1) ∧ 0 < a * (2 * 3 + 1) / 5 ∧ a * (2 * 3 + 1) / 5 ≤ 2 * 3) := by
    rintro ⟨⟨k, hk⟩, _, _⟩; omega
  have h4 : ¬ (5 ∣ a * (2 * 4 + 1) ∧ 0 < a * (2 * 4 + 1) / 5 ∧ a * (2 * 4 + 1) / 5 ≤ 2 * 4) := by
    rintro ⟨⟨k, hk⟩, _, _⟩; omega
  rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]

/-- Concrete witness theorem for `m = 4` (and `C(5) = 60`). -/
theorem witness_m4_anchors_proof :
    (SFinset 4).card = 120 ∧
    (CoreFinset 4).card = 40 ∧
    (FaceFinset 4).card = 40 ∧
    (RayFinset 4).card = 40 ∧
    (EuFinset 4).card = 88 ∧
    (EvFinset 4).card = 80 ∧
    (EzFinset 4).card = 60 ∧
    (EFinset 4).card = 228 ∧
    (FuvFinset 4).card = 56 ∧
    (FuzFinset 4).card = 41 ∧
    (FvzFinset 4).card = 40 ∧
    (FFinset 4).card = 137 ∧
    (CubesFinset 4).card = 28 ∧
    (CubesFinset 5).card = 60 ∧
    (ProjUV 4).card = 32 ∧
    (chebyshevSpectrum 4).count 0 = 40 ∧
    (chebyshevSpectrum 4).count ((1 + Real.sqrt 5) / 2) = 6 ∧
    (chebyshevSpectrum 4).count (-((1 + Real.sqrt 5) / 2)) = 6 ∧
    (chebyshevSpectrum 4).count ((Real.sqrt 5 - 1) / 2) = 6 ∧
    (chebyshevSpectrum 4).count (-((Real.sqrt 5 - 1) / 2)) = 6 := by
  obtain ⟨hC, hF, hR⟩ := theorem1_zone_cardinalities_proof 4
  obtain ⟨hS, hEu, hEv, hEz, hE, hFuv, hFvz, hFuz, hFF, hC4⟩ := theorem3_cell_polynomials_proof 4 (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, hC5⟩ := theorem3_cell_polynomials_proof 5 (by omega)
  have hProj := card_ProjUV 4
  have hch5 : Nat.choose 5 3 = 10 := by decide
  have hzero : (chebyshevSpectrum 4).count 0 = 40 := by
    unfold chebyshevSpectrum
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    have hz1 : (0 : ℝ) ∉ pathSpectrum 2 := Multiset.count_eq_zero.1 (count_zero_pathSpectrum_even 1)
    have hz2 : (0 : ℝ) ∉ pathSpectrum 4 := Multiset.count_eq_zero.1 (count_zero_pathSpectrum_even 2)
    have hz3 : (0 : ℝ) ∉ pathSpectrum 6 := Multiset.count_eq_zero.1 (count_zero_pathSpectrum_even 3)
    have hz4 : (0 : ℝ) ∉ pathSpectrum 8 := Multiset.count_eq_zero.1 (count_zero_pathSpectrum_even 4)
    simp [Multiset.count_add, Multiset.count_nsmul, hch5, hz1, hz2, hz3, hz4]
  have hphi1 : (chebyshevSpectrum 4).count ((1 + Real.sqrt 5) / 2) = 6 := by
    rw [← two_cos_pi_div_five]
    simpa only [Nat.cast_one] using count_fifth_in_chebyshevSpectrum_4 (a := 1) (by omega) (by omega)
  have hphi2 : (chebyshevSpectrum 4).count (-((1 + Real.sqrt 5) / 2)) = 6 := by
    rw [← two_cos_four_pi_div_five]
    simpa only [Nat.cast_ofNat] using count_fifth_in_chebyshevSpectrum_4 (a := 4) (by omega) (by omega)
  have hphi3 : (chebyshevSpectrum 4).count ((Real.sqrt 5 - 1) / 2) = 6 := by
    rw [← two_cos_two_pi_div_five]
    simpa only [Nat.cast_ofNat] using count_fifth_in_chebyshevSpectrum_4 (a := 2) (by omega) (by omega)
  have hphi4 : (chebyshevSpectrum 4).count (-((Real.sqrt 5 - 1) / 2)) = 6 := by
    rw [← two_cos_three_pi_div_five]
    simpa only [Nat.cast_ofNat] using count_fifth_in_chebyshevSpectrum_4 (a := 3) (by omega) (by omega)
  refine ⟨by omega, by simpa [hch5] using hC, by simpa using hF, by simpa [hch5] using hR,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by simpa using hProj, hzero, hphi1, hphi2, hphi3, hphi4⟩

end StellatedTower
