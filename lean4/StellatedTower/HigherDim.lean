import StellatedTower.DefsV2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# StellatedTower.HigherDim — Theorem 5: Double Uniqueness of `(d = 3, m = 4)`

Proves all four parts of Theorem 5:
  - `theorem5_hd_zone_formulas_proof`
  - `theorem5_hd_renorm_duality_proof`
  - `theorem5_double_uniqueness_d3_m4_proof`
  - `theorem5_continuous_simplex_uniqueness_proof`
-/

namespace StellatedTower

open scoped BigOperators

/-! ## Part 1: Membership & CPT Symmetry of `SFinsetHD q m` -/

lemma mem_SFinsetHD_iff (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    x ∈ SFinsetHD q m ↔ inSHD q m x := by
  simp only [SFinsetHD, Finset.mem_filter, boxSHD, Finset.mem_product, Fintype.mem_piFinset,
    intBoxHD, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  rcases h with ⟨_, _, _, hZ, hcond⟩
  have hZa : -(2 * (m : ℤ) - 1) ≤ x.2.2 ∧ x.2.2 ≤ 2 * (m : ℤ) - 1 := abs_le.mp hZ
  refine ⟨fun i => ?_, fun j => ?_, hZa⟩
  · by_cases h4 : (2 * (m : ℤ) - 1 - x.2.2) % 4 = 0
    · rw [if_pos h4] at hcond
      have hi := hcond.1 i
      have h1 : |x.1 i| ≤ 2 * (m : ℤ) - 1 := by omega
      exact abs_le.mp h1
    · rw [if_neg h4] at hcond
      have hi := hcond.1 i
      have h1 : |x.1 i| ≤ 2 * (m : ℤ) - 1 := by omega
      exact abs_le.mp h1
  · by_cases h4 : (2 * (m : ℤ) - 1 - x.2.2) % 4 = 0
    · rw [if_pos h4] at hcond
      have hj := hcond.2 j
      have h1 : |x.2.1 j| ≤ 2 * (m : ℤ) - 1 := by omega
      exact abs_le.mp h1
    · rw [if_neg h4] at hcond
      have hj := hcond.2 j
      have h1 : |x.2.1 j| ≤ 2 * (m : ℤ) - 1 := by omega
      exact abs_le.mp h1

/-- Central CPT inversion on `(Fin q → ℤ) × (Fin q → ℤ) × ℤ`. -/
def cptHD {q : ℕ} (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    (Fin q → ℤ) × (Fin q → ℤ) × ℤ :=
  (fun i => -(x.1 i), fun j => -(x.2.1 j), -x.2.2)

lemma cptHD_invol {q : ℕ} (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    cptHD (cptHD x) = x := by
  rcases x with ⟨U, V, Z⟩
  simp [cptHD]

lemma cptHD_mem_SFinsetHD {q m : ℕ} {x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ}
    (hx : x ∈ SFinsetHD q m) : cptHD x ∈ SFinsetHD q m := by
  rw [mem_SFinsetHD_iff] at hx ⊢
  rcases x with ⟨U, V, Z⟩
  rcases hx with ⟨hU, hV, hZ, hZb, hcond⟩
  unfold inSHD cptHD
  dsimp only at hU hV hZ hZb hcond ⊢
  refine ⟨fun i => by have := hU i; omega,
    fun j => by have := hV j; omega,
    by omega,
    by rwa [abs_neg], ?_⟩
  by_cases h4 : (2 * (m : ℤ) - 1 - Z) % 4 = 0
  · rw [if_pos h4] at hcond
    have h4' : (2 * (m : ℤ) - 1 - -Z) % 4 ≠ 0 := by omega
    rw [if_neg h4']
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [abs_neg]; have := hcond.1 i; omega
    · rw [abs_neg]; have := hcond.2 j; omega
  · rw [if_neg h4] at hcond
    have h4' : (2 * (m : ℤ) - 1 - -Z) % 4 = 0 := by omega
    rw [if_pos h4']
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [abs_neg]; have := hcond.1 i; omega
    · rw [abs_neg]; have := hcond.2 j; omega

lemma cptHD_inCoreHD {q m : ℕ} (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    inCoreHD q m (cptHD x) ↔ inCoreHD q m x := by
  simp [inCoreHD, cptHD, abs_neg]

lemma cptHD_inRayHD {q m : ℕ} (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    inRayHD q m (cptHD x) ↔ inRayHD q m x := by
  simp [inRayHD, cptHD, abs_neg]

lemma cptHD_inFaceHD {q m : ℕ} (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    inFaceHD q m (cptHD x) ↔ inFaceHD q m x := by
  simp [inFaceHD, cptHD_inCoreHD, cptHD_inRayHD]

lemma cptHD_vertDegHD {q m : ℕ} (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    vertDegHD q m (cptHD x) = vertDegHD q m x := by
  rcases x with ⟨U, V, Z⟩
  have hup : (fun i => -U i, fun j => -V j, -Z + 2) ∈ SFinsetHD q m ↔
      (U, V, Z - 2) ∈ SFinsetHD q m := by
    constructor
    · intro h
      have h' := cptHD_mem_SFinsetHD h
      convert h' using 1
      ext <;> simp [cptHD] <;> omega
    · intro h
      have h' := cptHD_mem_SFinsetHD h
      convert h' using 1
      ext <;> simp [cptHD] <;> omega
  have hdn : (fun i => -U i, fun j => -V j, -Z - 2) ∈ SFinsetHD q m ↔
      (U, V, Z + 2) ∈ SFinsetHD q m := by
    constructor
    · intro h
      have h' := cptHD_mem_SFinsetHD h
      convert h' using 1
      ext <;> simp [cptHD] <;> omega
    · intro h
      have h' := cptHD_mem_SFinsetHD h
      convert h' using 1
      ext <;> simp [cptHD] <;> omega
  unfold vertDegHD cptHD
  dsimp only
  simp only [hup, hdn]
  omega

/-! ## Part 2: Pointwise Zone ↔ Vertical Degree Identity in `d = 2q + 1` -/

private lemma zone_deg_matter_HD {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    {x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ} (hx : x ∈ SFinsetHD q m)
    (h4 : ((2 * (m : ℤ) - 1) - x.2.2) % 4 = 0) :
    (inCoreHD q m x ↔ vertDegHD q m x = 2) ∧
    (inFaceHD q m x ↔ vertDegHD q m x = 1) ∧
    (inRayHD q m x ↔ vertDegHD q m x = 0) := by
  rcases x with ⟨U, V, Z⟩
  rw [mem_SFinsetHD_iff] at hx
  rcases hx with ⟨hU, hV, hZ, hZb, hcond⟩
  dsimp only at hU hV h4 hZ hZb hcond
  rw [if_pos h4] at hcond
  rcases hcond with ⟨hUle, hVle⟩
  set B : ℤ := 2 * (m : ℤ) - 1 with hB
  have hBpos : 1 ≤ B := by omega
  let i0 : Fin q := ⟨0, by omega⟩
  have hup_iff : (U, V, Z + 2) ∈ SFinsetHD q m ↔
      (∀ i, 2 * |U i| ≤ B - Z - 2) ∧ (∀ j, 2 * |V j| ≤ B + Z + 2) := by
    rw [mem_SFinsetHD_iff]
    unfold inSHD; dsimp only
    have h4' : (B - (Z + 2)) % 4 ≠ 0 := by omega
    rw [if_neg h4']
    constructor
    · rintro ⟨_, _, _, _, h1, h2⟩
      exact ⟨fun i => by have := h1 i; omega, fun j => by have := h2 j; omega⟩
    · rintro ⟨h1, h2⟩
      have h0 := h1 i0
      have habs : 0 ≤ |U i0| := abs_nonneg _
      refine ⟨hU, hV, by omega, ?_, fun i => by have := h1 i; omega, fun j => by have := h2 j; omega⟩
      have := abs_le.mp hZb
      rw [abs_le]; omega
  have hdn_iff : (U, V, Z - 2) ∈ SFinsetHD q m ↔
      (∀ i, 2 * |U i| ≤ B - Z + 2) ∧ (∀ j, 2 * |V j| ≤ B + Z - 2) := by
    rw [mem_SFinsetHD_iff]
    unfold inSHD; dsimp only
    have h4' : (B - (Z - 2)) % 4 ≠ 0 := by omega
    rw [if_neg h4']
    constructor
    · rintro ⟨_, _, _, _, h1, h2⟩
      exact ⟨fun i => by have := h1 i; omega, fun j => by have := h2 j; omega⟩
    · rintro ⟨h1, h2⟩
      have h0 := h2 i0
      have habs : 0 ≤ |V i0| := abs_nonneg _
      refine ⟨hU, hV, by omega, ?_, fun i => by have := h1 i; omega, fun j => by have := h2 j; omega⟩
      have := abs_le.mp hZb
      rw [abs_le]; omega
  by_cases hZpos : 0 < Z
  · have hZabs : |Z| = Z := abs_of_pos hZpos
    have hCore_iff : inCoreHD q m (U, V, Z) ↔ ∀ i, 2 * |U i| ≤ B - Z - 2 := by
      unfold inCoreHD; dsimp only; rw [hZabs]
      constructor
      · intro hc i
        have hi := hc.1 i; have hUi := hU i
        have ha : |U i| % 2 = 1 := by
          rcases abs_choice (U i) with h | h <;> rw [h] <;> omega
        omega
      · intro h
        exact ⟨fun i => by have := h i; omega, fun j => by have := hVle j; omega⟩
    have hNotRay_iff : ¬ inRayHD q m (U, V, Z) ↔ ∀ i, 2 * |U i| ≤ B - Z + 2 := by
      unfold inRayHD; dsimp only; rw [hZabs]
      push_neg
      constructor
      · intro hn i
        have hi := hn.1 i; have hUi := hU i
        have ha : |U i| % 2 = 1 := by
          rcases abs_choice (U i) with h | h <;> rw [h] <;> omega
        omega
      · intro h
        exact ⟨fun i => by have := h i; omega, fun j => by have := hVle j; omega⟩
    have hup : (U, V, Z + 2) ∈ SFinsetHD q m ↔ inCoreHD q m (U, V, Z) := by
      rw [hup_iff, hCore_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j => by have := hVle j; omega⟩⟩
    have hdn : (U, V, Z - 2) ∈ SFinsetHD q m ↔ ¬ inRayHD q m (U, V, Z) := by
      rw [hdn_iff, hNotRay_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j => by have := hVle j; omega⟩⟩
    have hCore_imp_notRay : inCoreHD q m (U, V, Z) → ¬ inRayHD q m (U, V, Z) := by
      rw [hCore_iff, hNotRay_iff]; intro h i; have := h i; omega
    unfold vertDegHD inFaceHD; dsimp only
    simp only [hup, hdn]
    by_cases hc : inCoreHD q m (U, V, Z)
    · have hnr := hCore_imp_notRay hc
      simp [hc, hnr]
    · by_cases hr : inRayHD q m (U, V, Z)
      · simp [hc, hr]
      · simp [hc, hr]
  · have hZneg : Z < 0 := by omega
    have hZabs : |Z| = -Z := abs_of_neg hZneg
    have hCore_iff : inCoreHD q m (U, V, Z) ↔ ∀ j, 2 * |V j| ≤ B + Z - 2 := by
      unfold inCoreHD; dsimp only; rw [hZabs]
      constructor
      · intro hc j
        have hj := hc.2 j; have hVj := hV j
        have ha : |V j| % 2 = 0 := by
          rcases abs_choice (V j) with h | h <;> rw [h] <;> omega
        omega
      · intro h
        exact ⟨fun i => by have := hUle i; omega, fun j => by have := h j; omega⟩
    have hNotRay_iff : ¬ inRayHD q m (U, V, Z) ↔ ∀ j, 2 * |V j| ≤ B + Z + 2 := by
      unfold inRayHD; dsimp only; rw [hZabs]
      push_neg
      constructor
      · intro hn j
        have hj := hn.2 j; have hVj := hV j
        have ha : |V j| % 2 = 0 := by
          rcases abs_choice (V j) with h | h <;> rw [h] <;> omega
        omega
      · intro h
        exact ⟨fun i => by have := hUle i; omega, fun j => by have := h j; omega⟩
    have hdn : (U, V, Z - 2) ∈ SFinsetHD q m ↔ inCoreHD q m (U, V, Z) := by
      rw [hdn_iff, hCore_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun i => by have := hUle i; omega, h⟩⟩
    have hup : (U, V, Z + 2) ∈ SFinsetHD q m ↔ ¬ inRayHD q m (U, V, Z) := by
      rw [hup_iff, hNotRay_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun i => by have := hUle i; omega, h⟩⟩
    have hCore_imp_notRay : inCoreHD q m (U, V, Z) → ¬ inRayHD q m (U, V, Z) := by
      rw [hCore_iff, hNotRay_iff]; intro h j; have := h j; omega
    unfold vertDegHD inFaceHD; dsimp only
    simp only [hup, hdn]
    by_cases hc : inCoreHD q m (U, V, Z)
    · have hnr := hCore_imp_notRay hc
      simp [hc, hnr]
    · by_cases hr : inRayHD q m (U, V, Z)
      · simp [hc, hr]
      · simp [hc, hr]

lemma zone_deg_HD {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    {x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ} (hx : x ∈ SFinsetHD q m) :
    (inCoreHD q m x ↔ vertDegHD q m x = 2) ∧
    (inFaceHD q m x ↔ vertDegHD q m x = 1) ∧
    (inRayHD q m x ↔ vertDegHD q m x = 0) := by
  by_cases h4 : ((2 * (m : ℤ) - 1) - x.2.2) % 4 = 0
  · exact zone_deg_matter_HD hq hm hx h4
  · have hx' := cptHD_mem_SFinsetHD hx
    have hZ : x.2.2 % 2 ≠ 0 := ((mem_SFinsetHD_iff q m x).mp hx).2.2.1
    have h4' : ((2 * (m : ℤ) - 1) - (cptHD x).2.2) % 4 = 0 := by
      dsimp [cptHD]; omega
    have res := zone_deg_matter_HD hq hm hx' h4'
    rw [cptHD_inCoreHD, cptHD_inFaceHD, cptHD_inRayHD, cptHD_vertDegHD] at res
    exact res

/-! ## Part 3: Exact Layer Counting for `SFinsetHD`, `CoreFinsetHD`, `FaceFinsetHD` -/

private def oddSlice (r : ℕ) : Finset ℤ :=
  (Finset.range (2 * r)).image (fun i : ℕ => -(2 * (r : ℤ) - 1) + 2 * (i : ℤ))

private lemma mem_oddSlice_iff (r : ℕ) (u : ℤ) :
    u ∈ oddSlice r ↔ u % 2 ≠ 0 ∧ |u| ≤ 2 * (r : ℤ) - 1 := by
  unfold oddSlice
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    refine ⟨by omega, ?_⟩
    rw [abs_le]; omega
  · rintro ⟨hodd, hle⟩
    rw [abs_le] at hle
    refine ⟨((u + (2 * (r : ℤ) - 1)) / 2).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

private lemma card_oddSlice (r : ℕ) : (oddSlice r).card = 2 * r := by
  unfold oddSlice
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

private def evenSlice (r : ℕ) : Finset ℤ :=
  (Finset.range (2 * r + 1)).image (fun i : ℕ => -(2 * (r : ℤ)) + 2 * (i : ℤ))

private lemma mem_evenSlice_iff (r : ℕ) (v : ℤ) :
    v ∈ evenSlice r ↔ v % 2 = 0 ∧ |v| ≤ 2 * (r : ℤ) := by
  unfold evenSlice
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    refine ⟨by omega, ?_⟩
    rw [abs_le]; omega
  · rintro ⟨heven, hle⟩
    rw [abs_le] at hle
    refine ⟨((v + 2 * (r : ℤ)) / 2).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

private lemma card_evenSlice (r : ℕ) : (evenSlice r).card = 2 * r + 1 := by
  unfold evenSlice
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

private def evenSliceSub (r : ℕ) : Finset ℤ :=
  if r = 0 then ∅ else evenSlice (r - 1)

private lemma mem_evenSliceSub_iff (r : ℕ) (v : ℤ) :
    v ∈ evenSliceSub r ↔ v % 2 = 0 ∧ |v| ≤ 2 * (r : ℤ) - 2 := by
  unfold evenSliceSub
  split_ifs with hr
  · subst hr; simp only [Finset.notMem_empty, false_iff, not_and]
    intro _; have := abs_nonneg v; omega
  · rw [mem_evenSlice_iff]
    have : 2 * ((r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 2 := by omega
    rw [this]

private lemma card_evenSliceSub (r : ℕ) :
    (evenSliceSub r).card = if r = 0 then 0 else 2 * r - 1 := by
  unfold evenSliceSub
  split_ifs with hr
  · simp
  · rw [card_evenSlice]; omega

private lemma card_layer_prod (q : ℕ) (A B : Finset ℤ) (z : ℤ) :
    ((Fintype.piFinset (fun (_ : Fin q) => A)) ×ˢ
     ((Fintype.piFinset (fun (_ : Fin q) => B)) ×ˢ ({z} : Finset ℤ))).card =
    (A.card * B.card) ^ q := by
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, mul_one,
    Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]

private def SPlusHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (SFinsetHD q m).filter (fun x => ((2 * (m : ℤ) - 1) - x.2.2) % 4 = 0)

private def SMinusHD (q m : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (SFinsetHD q m).filter (fun x => ((2 * (m : ℤ) - 1) - x.2.2) % 4 ≠ 0)

private lemma card_filter_eq_two_mul_plus (q m : ℕ)
    (P : (Fin q → ℤ) × (Fin q → ℤ) × ℤ → Prop) [DecidablePred P]
    (hP : ∀ x, P (cptHD x) ↔ P x) :
    ((SFinsetHD q m).filter P).card = 2 * ((SPlusHD q m).filter P).card := by
  have hsplit : (SFinsetHD q m).filter P =
      ((SPlusHD q m).filter P) ∪ ((SMinusHD q m).filter P) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, SPlusHD, SMinusHD]
    tauto
  have hdisj : Disjoint ((SPlusHD q m).filter P) ((SMinusHD q m).filter P) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, SPlusHD, SMinusHD] at h1 h2
    exact h2.1.2 h1.1.2
  have heq : ((SMinusHD q m).filter P).card = ((SPlusHD q m).filter P).card := by
    refine Finset.card_nbij cptHD ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, SMinusHD, SPlusHD] at hx ⊢
      have hZ : x.2.2 % 2 ≠ 0 := ((mem_SFinsetHD_iff q m x).mp hx.1.1).2.2.1
      refine ⟨⟨cptHD_mem_SFinsetHD hx.1.1, ?_⟩, (hP x).mpr hx.2⟩
      dsimp [cptHD]; omega
    · intro x _ y _ hxy
      have := congrArg cptHD hxy
      simpa [cptHD_invol] using this
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, SPlusHD, SMinusHD] at hy ⊢
      have hZ : y.2.2 % 2 ≠ 0 := ((mem_SFinsetHD_iff q m y).mp hy.1.1).2.2.1
      refine ⟨cptHD y, ?_, cptHD_invol y⟩
      simp only [Finset.mem_coe, Finset.mem_filter, SMinusHD]
      exact ⟨⟨cptHD_mem_SFinsetHD hy.1.1, by dsimp [cptHD]; omega⟩, (hP y).mpr hy.2⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, heq, two_mul]

private def sLayerHD (q m l : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  (Fintype.piFinset (fun (_ : Fin q) => oddSlice (m - l))) ×ˢ
  ((Fintype.piFinset (fun (_ : Fin q) => evenSlice l)) ×ˢ {(2 * (m : ℤ) - 1) - 4 * (l : ℤ)})

private lemma SPlusHD_eq_biUnion (q m : ℕ) :
    SPlusHD q m = (Finset.range m).biUnion (sLayerHD q m) := by
  ext ⟨U, V, Z⟩
  simp only [SPlusHD, Finset.mem_filter, mem_SFinsetHD_iff, Finset.mem_biUnion,
    Finset.mem_range, sLayerHD, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_singleton, mem_oddSlice_iff, mem_evenSlice_iff]
  constructor
  · rintro ⟨⟨hU, hV, hZ, hZb, hcond⟩, h4⟩
    dsimp only at hU hV h4 hZ hZb hcond
    rw [if_pos h4] at hcond
    have hZle := abs_le.mp hZb
    refine ⟨(((2 * (m : ℤ) - 1) - Z) / 4).toNat, by omega, ?_, ?_, by omega⟩
    · intro i
      have hi := hcond.1 i
      exact ⟨hU i, by omega⟩
    · intro j
      have hj := hcond.2 j
      exact ⟨hV j, by omega⟩
  · rintro ⟨l, hl, hU, hV, rfl⟩
    have h4 : ((2 * (m : ℤ) - 1) - ((2 * (m : ℤ) - 1) - 4 * (l : ℤ))) % 4 = 0 := by omega
    refine ⟨⟨fun i => (hU i).1, fun j => (hV j).1, by dsimp only; omega, ?_, ?_⟩, h4⟩
    · dsimp only; rw [abs_le]; omega
    · dsimp only
      rw [if_pos h4]
      exact ⟨fun i => by have := (hU i).2; omega, fun j => by have := (hV j).2; omega⟩

private lemma card_SPlusHD (q m : ℕ) :
    (SPlusHD q m).card = ∑ l ∈ Finset.range m, ((2 * (m - l)) * (2 * l + 1)) ^ q := by
  rw [SPlusHD_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [sLayerHD, card_layer_prod, card_oddSlice, card_evenSlice]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x ha hb
    simp only [sLayerHD, Finset.mem_product, Finset.mem_singleton] at ha hb
    omega

lemma card_SFinsetHD (q m : ℕ) :
    (SFinsetHD q m).card = 2 * ∑ l ∈ Finset.range m, ((2 * (m - l)) * (2 * l + 1)) ^ q := by
  have h1 := card_filter_eq_two_mul_plus q m (fun _ => True) (fun _ => Iff.rfl)
  simp only [Finset.filter_true] at h1
  rw [h1, card_SPlusHD]

private def coreLayerHD (q m l : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  if 2 * l < m then
    (Fintype.piFinset (fun (_ : Fin q) => oddSlice l)) ×ˢ
    ((Fintype.piFinset (fun (_ : Fin q) => evenSlice l)) ×ˢ {(2 * (m : ℤ) - 1) - 4 * (l : ℤ)})
  else
    (Fintype.piFinset (fun (_ : Fin q) => oddSlice (m - l))) ×ˢ
    ((Fintype.piFinset (fun (_ : Fin q) => evenSliceSub (m - l))) ×ˢ {(2 * (m : ℤ) - 1) - 4 * (l : ℤ)})

private lemma corePlus_eq_biUnion (q m : ℕ) :
    (SPlusHD q m).filter (inCoreHD q m) = (Finset.range m).biUnion (coreLayerHD q m) := by
  ext ⟨U, V, Z⟩
  simp only [Finset.mem_filter, SPlusHD_eq_biUnion, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨l, hl, hlay⟩, hcore⟩
    refine ⟨l, hl, ?_⟩
    simp only [sLayerHD, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
      mem_oddSlice_iff, mem_evenSlice_iff] at hlay
    rcases hlay with ⟨hU, hV, rfl⟩
    unfold inCoreHD at hcore; dsimp only at hcore
    unfold coreLayerHD
    split_ifs with hlm
    · have hZpos : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = (2 * (m : ℤ) - 1) - 4 * (l : ℤ) :=
        abs_of_pos (by omega)
      rw [hZpos] at hcore
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSlice_iff]
      refine ⟨fun i => ⟨(hU i).1, ?_⟩, hV, trivial⟩
      have hi := hcore.1 i
      have ha : |U i| % 2 = 1 := by
        have := (hU i).1; rcases abs_choice (U i) with h | h <;> rw [h] <;> omega
      omega
    · have hZneg : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = 4 * (l : ℤ) - (2 * (m : ℤ) - 1) := by
        rw [abs_of_neg (by omega)]; ring
      rw [hZneg] at hcore
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSliceSub_iff]
      refine ⟨hU, fun j => ⟨(hV j).1, ?_⟩, trivial⟩
      have hj := hcore.2 j
      have ha : |V j| % 2 = 0 := by
        have := (hV j).1; rcases abs_choice (V j) with h | h <;> rw [h] <;> omega
      omega
  · rintro ⟨l, hl, hlay⟩
    unfold coreLayerHD at hlay
    split_ifs at hlay with hlm
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSlice_iff] at hlay
      rcases hlay with ⟨hU, hV, rfl⟩
      refine ⟨⟨l, hl, ?_⟩, ?_⟩
      · simp only [sLayerHD, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
          mem_oddSlice_iff, mem_evenSlice_iff]
        exact ⟨fun i => ⟨(hU i).1, by have := (hU i).2; omega⟩, hV, trivial⟩
      · unfold inCoreHD; dsimp only
        have hZpos : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = (2 * (m : ℤ) - 1) - 4 * (l : ℤ) :=
          abs_of_pos (by omega)
        rw [hZpos]
        exact ⟨fun i => by have := (hU i).2; omega, fun j => by have := (hV j).2; omega⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSliceSub_iff] at hlay
      rcases hlay with ⟨hU, hV, rfl⟩
      refine ⟨⟨l, hl, ?_⟩, ?_⟩
      · simp only [sLayerHD, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
          mem_oddSlice_iff, mem_evenSlice_iff]
        exact ⟨hU, fun j => ⟨(hV j).1, by have := (hV j).2; omega⟩, trivial⟩
      · unfold inCoreHD; dsimp only
        have hZneg : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = 4 * (l : ℤ) - (2 * (m : ℤ) - 1) := by
          rw [abs_of_neg (by omega)]; ring
        rw [hZneg]
        exact ⟨fun i => by have := (hU i).2; omega, fun j => by have := (hV j).2; omega⟩

private def notRayLayerHD (q m l : ℕ) : Finset ((Fin q → ℤ) × (Fin q → ℤ) × ℤ) :=
  if 2 * l < m then
    (Fintype.piFinset (fun (_ : Fin q) => oddSlice (l + 1))) ×ˢ
    ((Fintype.piFinset (fun (_ : Fin q) => evenSlice l)) ×ˢ {(2 * (m : ℤ) - 1) - 4 * (l : ℤ)})
  else
    (Fintype.piFinset (fun (_ : Fin q) => oddSlice (m - l))) ×ˢ
    ((Fintype.piFinset (fun (_ : Fin q) => evenSlice (m - l))) ×ˢ {(2 * (m : ℤ) - 1) - 4 * (l : ℤ)})

private lemma notRayPlus_eq_biUnion (q m : ℕ) :
    (SPlusHD q m).filter (fun x => ¬ inRayHD q m x) =
      (Finset.range m).biUnion (notRayLayerHD q m) := by
  ext ⟨U, V, Z⟩
  simp only [Finset.mem_filter, SPlusHD_eq_biUnion, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨l, hl, hlay⟩, hnr⟩
    refine ⟨l, hl, ?_⟩
    simp only [sLayerHD, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
      mem_oddSlice_iff, mem_evenSlice_iff] at hlay
    rcases hlay with ⟨hU, hV, rfl⟩
    unfold inRayHD at hnr; dsimp only at hnr; push_neg at hnr
    unfold notRayLayerHD
    split_ifs with hlm
    · have hZpos : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = (2 * (m : ℤ) - 1) - 4 * (l : ℤ) :=
        abs_of_pos (by omega)
      rw [hZpos] at hnr
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSlice_iff]
      refine ⟨fun i => ⟨(hU i).1, ?_⟩, hV, trivial⟩
      have hi := hnr.1 i
      have ha : |U i| % 2 = 1 := by
        have := (hU i).1; rcases abs_choice (U i) with h | h <;> rw [h] <;> omega
      omega
    · have hZneg : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = 4 * (l : ℤ) - (2 * (m : ℤ) - 1) := by
        rw [abs_of_neg (by omega)]; ring
      rw [hZneg] at hnr
      simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSlice_iff]
      refine ⟨hU, fun j => ⟨(hV j).1, ?_⟩, trivial⟩
      have hj := hnr.2 j
      have ha : |V j| % 2 = 0 := by
        have := (hV j).1; rcases abs_choice (V j) with h | h <;> rw [h] <;> omega
      omega
  · rintro ⟨l, hl, hlay⟩
    unfold notRayLayerHD at hlay
    split_ifs at hlay with hlm
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSlice_iff] at hlay
      rcases hlay with ⟨hU, hV, rfl⟩
      refine ⟨⟨l, hl, ?_⟩, ?_⟩
      · simp only [sLayerHD, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
          mem_oddSlice_iff, mem_evenSlice_iff]
        exact ⟨fun i => ⟨(hU i).1, by have := (hU i).2; omega⟩, hV, trivial⟩
      · unfold inRayHD; dsimp only; push_neg
        have hZpos : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = (2 * (m : ℤ) - 1) - 4 * (l : ℤ) :=
          abs_of_pos (by omega)
        rw [hZpos]
        exact ⟨fun i => by have := (hU i).2; omega, fun j => by have := (hV j).2; omega⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
        mem_oddSlice_iff, mem_evenSlice_iff] at hlay
      rcases hlay with ⟨hU, hV, rfl⟩
      refine ⟨⟨l, hl, ?_⟩, ?_⟩
      · simp only [sLayerHD, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
          mem_oddSlice_iff, mem_evenSlice_iff]
        exact ⟨hU, fun j => ⟨(hV j).1, by have := (hV j).2; omega⟩, trivial⟩
      · unfold inRayHD; dsimp only; push_neg
        have hZneg : |(2 * (m : ℤ) - 1) - 4 * (l : ℤ)| = 4 * (l : ℤ) - (2 * (m : ℤ) - 1) := by
          rw [abs_of_neg (by omega)]; ring
        rw [hZneg]
        exact ⟨fun i => by have := (hU i).2; omega, fun j => by have := (hV j).2; omega⟩

private def foldIdx (m l : ℕ) : ℕ :=
  if 2 * l < m then 2 * l else 2 * (m - 1 - l) + 1

private lemma sum_foldIdx (m : ℕ) (f : ℕ → ℕ) :
    ∑ l ∈ Finset.range m, f (foldIdx m l) = ∑ j ∈ Finset.range m, f j := by
  refine Finset.sum_nbij (foldIdx m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl
    rw [Finset.mem_range] at hl ⊢
    unfold foldIdx; split_ifs <;> omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    unfold foldIdx at hab
    split_ifs at hab <;> omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    by_cases hpar : j % 2 = 0
    · refine ⟨j / 2, by rw [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
      unfold foldIdx; split_ifs <;> omega
    · refine ⟨m - 1 - j / 2, by rw [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
      unfold foldIdx; split_ifs <;> omega

lemma card_CoreFinsetHD (q m : ℕ) :
    (CoreFinsetHD q m).card = 2 * ∑ j ∈ Finset.range m, (j * (j + 1)) ^ q := by
  unfold CoreFinsetHD
  rw [card_filter_eq_two_mul_plus q m (inCoreHD q m) cptHD_inCoreHD, corePlus_eq_biUnion]
  congr 1
  rw [Finset.card_biUnion]
  · rw [← sum_foldIdx m (fun j => (j * (j + 1)) ^ q)]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    unfold coreLayerHD foldIdx
    split_ifs with hlm
    · rw [card_layer_prod, card_oddSlice, card_evenSlice]
    · rw [card_layer_prod, card_oddSlice, card_evenSliceSub]
      have hne : m - l ≠ 0 := by omega
      rw [if_neg hne]
      congr 1
      rw [mul_comm]
      congr 1 <;> omega
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x ha hb
    unfold coreLayerHD at ha hb
    split_ifs at ha <;> split_ifs at hb <;>
      simp only [Finset.mem_product, Finset.mem_singleton] at ha hb <;> omega

private lemma card_notRayHD (q m : ℕ) :
    ((SFinsetHD q m).filter (fun x => ¬ inRayHD q m x)).card =
      2 * ∑ j ∈ Finset.range m, ((j + 1) * (j + 2)) ^ q := by
  rw [card_filter_eq_two_mul_plus q m (fun x => ¬ inRayHD q m x)
      (fun x => by simp [cptHD_inRayHD]), notRayPlus_eq_biUnion]
  congr 1
  rw [Finset.card_biUnion]
  · rw [← sum_foldIdx m (fun j => ((j + 1) * (j + 2)) ^ q)]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    unfold notRayLayerHD foldIdx
    split_ifs with hlm
    · rw [card_layer_prod, card_oddSlice, card_evenSlice]
      congr 1; ring
    · rw [card_layer_prod, card_oddSlice, card_evenSlice]
      congr 1
      have h1 : 2 * (m - 1 - l) + 1 + 1 = 2 * (m - l) := by omega
      have h2 : 2 * (m - 1 - l) + 1 + 2 = 2 * (m - l) + 1 := by omega
      rw [h1, h2]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x ha hb
    unfold notRayLayerHD at ha hb
    split_ifs at ha <;> split_ifs at hb <;>
      simp only [Finset.mem_product, Finset.mem_singleton] at ha hb <;> omega

lemma card_Core_add_Face_HD (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (CoreFinsetHD q m).card + (FaceFinsetHD q m).card =
      ((SFinsetHD q m).filter (fun x => ¬ inRayHD q m x)).card := by
  have hdisj : Disjoint (CoreFinsetHD q m) (FaceFinsetHD q m) := by
    rw [Finset.disjoint_left]
    intro x hc hf
    simp only [CoreFinsetHD, FaceFinsetHD, Finset.mem_filter, inFaceHD] at hc hf
    exact hf.2.1 hc.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [CoreFinsetHD, FaceFinsetHD, Finset.mem_union, Finset.mem_filter, inFaceHD]
  constructor
  · rintro (⟨hx, hc⟩ | ⟨hx, _, hnr⟩)
    · have hzd := zone_deg_HD hq hm hx
      exact ⟨hx, fun hr => by
        have h2 := hzd.1.mp hc
        have h0 := hzd.2.2.mp hr
        omega⟩
    · exact ⟨hx, hnr⟩
  · rintro ⟨hx, hnr⟩
    by_cases hc : inCoreHD q m x
    · exact Or.inl ⟨hx, hc⟩
    · exact Or.inr ⟨hx, hc, hnr⟩

lemma card_FaceFinsetHD (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (FaceFinsetHD q m).card = 2 * (m * (m + 1)) ^ q := by
  have hsum := card_Core_add_Face_HD q m hq hm
  rw [card_CoreFinsetHD, card_notRayHD] at hsum
  have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((j + 1) * (j + 2)) ^ q =
      ∑ j ∈ Finset.range n, (j * (j + 1)) ^ q + (n * (n + 1)) ^ q := by
    intro n
    induction n with
    | zero => simp [zero_pow (by omega : q ≠ 0)]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
  have := htele m
  omega

lemma card_zone_partition_HD (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (CoreFinsetHD q m).card + (FaceFinsetHD q m).card + (RayFinsetHD q m).card =
      (SFinsetHD q m).card := by
  rw [card_Core_add_Face_HD q m hq hm]
  unfold RayFinsetHD
  have hdisj : Disjoint ((SFinsetHD q m).filter (fun x => ¬ inRayHD q m x))
      ((SFinsetHD q m).filter (inRayHD q m)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h1.2 h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : inRayHD q m x <;> simp [h]

theorem theorem5_hd_zone_formulas_proof (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (∀ x ∈ SFinsetHD q m,
      (inCoreHD q m x ↔ vertDegHD q m x = 2) ∧
      (inFaceHD q m x ↔ vertDegHD q m x = 1) ∧
      (inRayHD q m x ↔ vertDegHD q m x = 0)) ∧
    (CoreFinsetHD q m).card = 2 * ∑ j ∈ Finset.range m, (j * (j + 1)) ^ q ∧
    (FaceFinsetHD q m).card = 2 * (m * (m + 1)) ^ q ∧
    (CoreFinsetHD q m).card + (FaceFinsetHD q m).card + (RayFinsetHD q m).card =
      (SFinsetHD q m).card :=
  ⟨fun _ hx => zone_deg_HD hq hm hx,
   card_CoreFinsetHD q m,
   card_FaceFinsetHD q m hq hm,
   card_zone_partition_HD q m hq hm⟩

/-! ## Part 4: Theorem 5b — `2q`-Plaquette Renormalization Duality in Every `d = 2q + 1` -/

private def D_uvHD_inv (q : ℕ) (y : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    (Fin q → ℤ) × (Fin q → ℤ) × ℤ :=
  (fun i => y.2.1 i - 1, fun j => -(y.1 j) - 1, y.2.2)

private lemma mem_FuvFinsetHD_iff (q m : ℕ) (x : (Fin q → ℤ) × (Fin q → ℤ) × ℤ) :
    x ∈ FuvFinsetHD q m ↔
      let B : ℤ := 2 * (m : ℤ) - 1
      let U := x.1; let V := x.2.1; let Z := x.2.2
      (∀ i, U i % 2 ≠ 0) ∧ (∀ j, V j % 2 = 0) ∧ Z % 2 ≠ 0 ∧ |Z| ≤ B ∧
      if (B - Z) % 4 = 0 then
        (∀ i, 2 * |U i| ≤ B + Z ∧ 2 * |U i + 2| ≤ B + Z) ∧
        (∀ j, 2 * |V j| ≤ B - Z ∧ 2 * |V j + 2| ≤ B - Z)
      else
        (∀ i, 2 * |U i| ≤ B - Z ∧ 2 * |U i + 2| ≤ B - Z) ∧
        (∀ j, 2 * |V j| ≤ B + Z ∧ 2 * |V j + 2| ≤ B + Z) := by
  unfold FuvFinsetHD
  rw [Finset.mem_filter]
  simp only [mem_SFinsetHD_iff]
  rcases x with ⟨U, V, Z⟩
  constructor
  · rintro ⟨hx, hall⟩
    have h1 := hall (fun _ => true) (fun _ => true)
    rcases hx with ⟨hU, hV, hZ, hZb, hcond0⟩
    rcases h1 with ⟨_, _, _, _, hcond1⟩
    refine ⟨hU, hV, hZ, hZb, ?_⟩
    dsimp only at hcond0 hcond1 ⊢
    by_cases h4 : (2 * (m : ℤ) - 1 - Z) % 4 = 0
    · rw [if_pos h4] at hcond0 hcond1 ⊢
      exact ⟨fun i => ⟨hcond0.1 i, by simpa using hcond1.1 i⟩,
             fun j => ⟨hcond0.2 j, by simpa using hcond1.2 j⟩⟩
    · rw [if_neg h4] at hcond0 hcond1 ⊢
      exact ⟨fun i => ⟨hcond0.1 i, by simpa using hcond1.1 i⟩,
             fun j => ⟨hcond0.2 j, by simpa using hcond1.2 j⟩⟩
  · rintro ⟨hU, hV, hZ, hZb, hcond⟩
    refine ⟨⟨hU, hV, hZ, hZb, ?_⟩, fun εU εV => ⟨?_, ?_, hZ, hZb, ?_⟩⟩
    · dsimp only at hcond ⊢
      by_cases h4 : (2 * (m : ℤ) - 1 - Z) % 4 = 0
      · rw [if_pos h4] at hcond ⊢
        exact ⟨fun i => (hcond.1 i).1, fun j => (hcond.2 j).1⟩
      · rw [if_neg h4] at hcond ⊢
        exact ⟨fun i => (hcond.1 i).1, fun j => (hcond.2 j).1⟩
    · intro i; have := hU i; dsimp only at this ⊢; split_ifs <;> omega
    · intro j; have := hV j; dsimp only at this ⊢; split_ifs <;> omega
    · dsimp only at hcond ⊢
      by_cases h4 : (2 * (m : ℤ) - 1 - Z) % 4 = 0
      · rw [if_pos h4] at hcond ⊢
        refine ⟨fun i => ?_, fun j => ?_⟩
        · cases εU i <;> simp [(hcond.1 i).1, (hcond.1 i).2]
        · cases εV j <;> simp [(hcond.2 j).1, (hcond.2 j).2]
      · rw [if_neg h4] at hcond ⊢
        refine ⟨fun i => ?_, fun j => ?_⟩
        · cases εU i <;> simp [(hcond.1 i).1, (hcond.1 i).2]
        · cases εV j <;> simp [(hcond.2 j).1, (hcond.2 j).2]

private lemma abs_shift_two_iff (a M : ℤ) :
    (2 * |a| ≤ M + 2 ∧ 2 * |a + 2| ≤ M + 2) ↔ 2 * |a + 1| ≤ M := by
  have h1 : ∀ t K : ℤ, 2 * |t| ≤ K ↔ (-K ≤ 2 * t ∧ 2 * t ≤ K) := by
    intro t K
    constructor
    · intro h
      have := abs_le.mp (show |2 * t| ≤ K by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; exact h)
      exact this
    · intro h
      have := abs_le.mpr h
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at this
  rw [h1, h1, h1]
  omega

theorem theorem5_hd_renorm_duality_proof (q m : ℕ) (hq : 1 ≤ q) (_hm : 1 ≤ m) :
    (∀ x ∈ FuvFinsetHD q (m + 1), D_uvHD q x ∈ SFinsetHD q m) ∧
    (∀ y ∈ SFinsetHD q m, ∃! x, x ∈ FuvFinsetHD q (m + 1) ∧ D_uvHD q x = y) := by
  let i0 : Fin q := ⟨0, by omega⟩
  have hfwd : ∀ x ∈ FuvFinsetHD q (m + 1), D_uvHD q x ∈ SFinsetHD q m := by
    intro x hx
    rw [mem_FuvFinsetHD_iff] at hx
    rw [mem_SFinsetHD_iff]
    rcases x with ⟨U, V, Z⟩
    rcases hx with ⟨hU, hV, hZ, hZb, hcond⟩
    unfold inSHD D_uvHD
    dsimp only at hU hV hZ hZb hcond ⊢
    have hB : 2 * ((m + 1 : ℕ) : ℤ) - 1 = (2 * (m : ℤ) - 1) + 2 := by push_cast; ring
    rw [hB] at hZb hcond
    have hZle : |Z| ≤ 2 * (m : ℤ) - 1 := by
      by_cases h4 : (2 * (m : ℤ) - 1 + 2 - Z) % 4 = 0
      · rw [if_pos h4] at hcond
        have h0 := (abs_shift_two_iff (U i0) ((2 * (m : ℤ) - 1) + Z)).mp (by
          have := hcond.1 i0; exact ⟨by omega, by omega⟩)
        have h1 := (abs_shift_two_iff (V i0) ((2 * (m : ℤ) - 1) - Z)).mp (by
          have := hcond.2 i0; exact ⟨by omega, by omega⟩)
        have := abs_nonneg (U i0 + 1); have := abs_nonneg (V i0 + 1)
        rw [abs_le]; omega
      · rw [if_neg h4] at hcond
        have h0 := (abs_shift_two_iff (U i0) ((2 * (m : ℤ) - 1) - Z)).mp (by
          have := hcond.1 i0; exact ⟨by omega, by omega⟩)
        have h1 := (abs_shift_two_iff (V i0) ((2 * (m : ℤ) - 1) + Z)).mp (by
          have := hcond.2 i0; exact ⟨by omega, by omega⟩)
        have := abs_nonneg (U i0 + 1); have := abs_nonneg (V i0 + 1)
        rw [abs_le]; omega
    refine ⟨fun i => by have := hV i; omega, fun j => by have := hU j; omega, hZ, hZle, ?_⟩
    by_cases h4 : (2 * (m : ℤ) - 1 + 2 - Z) % 4 = 0
    · rw [if_pos h4] at hcond
      have h4' : (2 * (m : ℤ) - 1 - Z) % 4 ≠ 0 := by omega
      rw [if_neg h4']
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [abs_neg]
        exact (abs_shift_two_iff (V i) ((2 * (m : ℤ) - 1) - Z)).mp (by
          have := hcond.2 i; exact ⟨by omega, by omega⟩)
      · exact (abs_shift_two_iff (U j) ((2 * (m : ℤ) - 1) + Z)).mp (by
          have := hcond.1 j; exact ⟨by omega, by omega⟩)
    · rw [if_neg h4] at hcond
      have h4' : (2 * (m : ℤ) - 1 - Z) % 4 = 0 := by omega
      rw [if_pos h4']
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [abs_neg]
        exact (abs_shift_two_iff (V i) ((2 * (m : ℤ) - 1) + Z)).mp (by
          have := hcond.2 i; exact ⟨by omega, by omega⟩)
      · exact (abs_shift_two_iff (U j) ((2 * (m : ℤ) - 1) - Z)).mp (by
          have := hcond.1 j; exact ⟨by omega, by omega⟩)
  refine ⟨hfwd, fun y hy => ?_⟩
  refine ⟨D_uvHD_inv q y, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_SFinsetHD_iff] at hy
    rw [mem_FuvFinsetHD_iff]
    rcases y with ⟨U', V', Z'⟩
    rcases hy with ⟨hU', hV', hZ', hZb', hcond⟩
    dsimp only [D_uvHD_inv] at hU' hV' hZ' hZb' hcond ⊢
    have hB : 2 * ((m + 1 : ℕ) : ℤ) - 1 = (2 * (m : ℤ) - 1) + 2 := by push_cast; ring
    rw [hB]
    refine ⟨fun i => by have := hV' i; omega, fun j => by have := hU' j; omega, hZ',
      by omega, ?_⟩
    by_cases h4 : (2 * (m : ℤ) - 1 - Z') % 4 = 0
    · rw [if_pos h4] at hcond
      have h4' : (2 * (m : ℤ) - 1 + 2 - Z') % 4 ≠ 0 := by omega
      rw [if_neg h4']
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have h := (abs_shift_two_iff (V' i - 1) ((2 * (m : ℤ) - 1) - Z')).mpr (by simpa using hcond.2 i)
        exact ⟨by omega, by omega⟩
      · have h := (abs_shift_two_iff (-U' j - 1) ((2 * (m : ℤ) - 1) + Z')).mpr (by
          have : -U' j - 1 + 1 = -U' j := by ring
          rw [this, abs_neg]; exact hcond.1 j)
        exact ⟨by omega, by omega⟩
    · rw [if_neg h4] at hcond
      have h4' : (2 * (m : ℤ) - 1 + 2 - Z') % 4 = 0 := by omega
      rw [if_pos h4']
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have h := (abs_shift_two_iff (V' i - 1) ((2 * (m : ℤ) - 1) + Z')).mpr (by simpa using hcond.2 i)
        exact ⟨by omega, by omega⟩
      · have h := (abs_shift_two_iff (-U' j - 1) ((2 * (m : ℤ) - 1) - Z')).mpr (by
          have : -U' j - 1 + 1 = -U' j := by ring
          rw [this, abs_neg]; exact hcond.1 j)
        exact ⟨by omega, by omega⟩
  · rcases y with ⟨U', V', Z'⟩
    ext i <;> simp [D_uvHD, D_uvHD_inv]
  · rintro x ⟨_, rfl⟩
    rcases x with ⟨U, V, Z⟩
    ext i <;> simp [D_uvHD, D_uvHD_inv]

/-! ## Part 5: Theorem 5c — Karamata Majorization & Double Uniqueness `(d = 3, m = 4)` -/

private lemma sub_pow_eq_mul_secant (a b : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    a ^ q - b ^ q = (a - b) * ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) := by
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hsub : ∑ i ∈ Finset.range (r + 2), a ^ i * b ^ (r + 1 - i) =
          a ^ (r + 1) + b * ∑ i ∈ Finset.range (r + 1), a ^ i * b ^ (r - i) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have he : r + 1 - i = (r - i) + 1 := by omega
        rw [he, pow_succ]; ring
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hsub, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ← ih (by omega)]
      ring

private lemma abel_sum_int (N : ℕ) (d diff : ℕ → ℤ)
    (hS : ∑ k ∈ Finset.range N, diff k = 0) :
    ∑ k ∈ Finset.range N, d k * diff k =
      ∑ r ∈ Finset.range N, (d r - d (r + 1)) * (∑ k ∈ Finset.range (r + 1), diff k) := by
  have hgen : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, d k * diff k =
        ∑ r ∈ Finset.range n, (d r - d (r + 1)) * (∑ k ∈ Finset.range (r + 1), diff k) +
          d n * (∑ k ∈ Finset.range n, diff k) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have h := hgen N
  rw [hS, mul_zero, add_zero] at h
  exact h

private def seqA (m j : ℕ) : ℕ :=
  if j < m then m * (m + 1) - j * (j + 1) else 0

private def seqB (m k : ℕ) : ℕ :=
  (m - (k + 1) / 2) * (m + 1 - (k + 1) / 2)

private lemma seqA_antitone (m : ℕ) : Antitone (seqA m) := by
  intro a b hab
  unfold seqA
  by_cases ha : a < m
  · rw [if_pos ha]
    by_cases hb : b < m
    · rw [if_pos hb]
      have : a * (a + 1) ≤ b * (b + 1) := by nlinarith
      omega
    · rw [if_neg hb]; exact Nat.zero_le _
  · rw [if_neg ha, if_neg (by omega)]

private lemma seqB_antitone (m : ℕ) : Antitone (seqB m) := by
  intro a b hab
  unfold seqB
  have h1 : (a + 1) / 2 ≤ (b + 1) / 2 := Nat.div_le_div_right (by omega)
  have h2 : m - (b + 1) / 2 ≤ m - (a + 1) / 2 := Nat.sub_le_sub_left h1 m
  have h3 : m + 1 - (b + 1) / 2 ≤ m + 1 - (a + 1) / 2 := Nat.sub_le_sub_left h1 (m + 1)
  exact Nat.mul_le_mul h2 h3

private lemma sum_seqA_eq_SPlus (q m : ℕ) (hq : 1 ≤ q) :
    ∑ k ∈ Finset.range (2 * m), (seqA m k) ^ q =
      ∑ l ∈ Finset.range m, ((2 * (m - l)) * (2 * l + 1)) ^ q := by
  have hsplit : ∑ k ∈ Finset.range (2 * m), (seqA m k) ^ q =
      ∑ j ∈ Finset.range m, (m * (m + 1) - j * (j + 1)) ^ q := by
    rw [show 2 * m = m + m by omega, Finset.sum_range_add]
    have hzero : ∑ i ∈ Finset.range m, (seqA m (m + i)) ^ q = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : seqA m (m + i) = 0 := by unfold seqA; rw [if_neg (by omega)]
      rw [this, zero_pow (by omega)]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold seqA; rw [if_pos hj]
  rw [hsplit]
  symm
  let g : ℕ → ℕ := fun l => if 2 * l < m then m - 1 - 2 * l else 2 * l - m
  refine Finset.sum_nbij g ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl ⊢
    dsimp [g]; split_ifs <;> omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp [g] at hab
    split_ifs at hab <;> omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    by_cases hpar : (m - 1 - j) % 2 = 0
    · refine ⟨(m - 1 - j) / 2, by rw [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
      dsimp [g]; split_ifs <;> omega
    · refine ⟨(m + j) / 2, by rw [Finset.mem_coe, Finset.mem_range]; omega, ?_⟩
      dsimp [g]; split_ifs <;> omega
  · intro l hl
    rw [Finset.mem_range] at hl
    congr 1
    dsimp [g]
    split_ifs with hlm
    · have hle : (m - 1 - 2 * l) * (m - 1 - 2 * l + 1) ≤ m * (m + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      zify [hle]
      have h1 : ((m - 1 - 2 * l : ℕ) : ℤ) = (m : ℤ) - 1 - 2 * (l : ℤ) := by omega
      have h2 : ((m - l : ℕ) : ℤ) = (m : ℤ) - (l : ℤ) := by omega
      push_cast [h1, h2]; ring
    · have hle : (2 * l - m) * (2 * l - m + 1) ≤ m * (m + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      zify [hle]
      have h1 : ((2 * l - m : ℕ) : ℤ) = 2 * (l : ℤ) - (m : ℤ) := by omega
      have h2 : ((m - l : ℕ) : ℤ) = (m : ℤ) - (l : ℤ) := by omega
      push_cast [h1, h2]; ring

private lemma sum_seqB_eq_core_plus_notRay (q m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), (seqB m k) ^ q =
      ∑ j ∈ Finset.range m, ((j + 1) * (j + 2)) ^ q +
      ∑ j ∈ Finset.range m, (j * (j + 1)) ^ q := by
  have hpair : ∀ t : ℕ, ∀ f : ℕ → ℕ,
      ∑ k ∈ Finset.range (2 * t), f k = ∑ r ∈ Finset.range t, (f (2 * r) + f (2 * r + 1)) := by
    intro t f
    induction t with
    | zero => simp
    | succ s ihs =>
      rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ihs, Finset.sum_range_succ]
      ring
  rw [hpair m (fun k => (seqB m k) ^ q), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect (fun j => ((j + 1) * (j + 2)) ^ q) m]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    unfold seqB
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    congr 1
    have h1 : m - 1 - r + 1 = m - r := by omega
    have h2 : m - 1 - r + 2 = m + 1 - r := by omega
    rw [h1, h2]
  · rw [← Finset.sum_range_reflect (fun j => (j * (j + 1)) ^ q) m]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    unfold seqB
    have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    rw [hdiv]
    congr 1
    congr 1 <;> omega

private lemma three_mul_sum_pronic (r : ℕ) :
    3 * ∑ j ∈ Finset.range r, j * (j + 1) = (r - 1) * r * (r + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ s => simp only [Nat.add_sub_cancel]; ring

private lemma three_mul_sum_pronic_int (r : ℕ) :
    3 * ∑ j ∈ Finset.range r, ((j : ℤ) * ((j : ℤ) + 1)) = ((r : ℤ) - 1) * (r : ℤ) * ((r : ℤ) + 1) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma seqA_majorizes_seqB (m : ℕ) :
    (∀ r ≤ 2 * m, ∑ k ∈ Finset.range r, seqB m k ≤ ∑ k ∈ Finset.range r, seqA m k) ∧
    ∑ k ∈ Finset.range (2 * m), seqB m k = ∑ k ∈ Finset.range (2 * m), seqA m k := by
  have hsum_eq : ∑ k ∈ Finset.range (2 * m), seqB m k = ∑ k ∈ Finset.range (2 * m), seqA m k := by
    have hB := sum_seqB_eq_core_plus_notRay 1 m
    simp only [pow_one] at hB
    have hA_split : ∑ k ∈ Finset.range (2 * m), seqA m k =
        ∑ j ∈ Finset.range m, (m * (m + 1) - j * (j + 1)) := by
      rw [show 2 * m = m + m by omega, Finset.sum_range_add]
      have hz : ∑ i ∈ Finset.range m, seqA m (m + i) = 0 :=
        Finset.sum_eq_zero fun i _ => by unfold seqA; rw [if_neg (by omega)]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj; unfold seqA; rw [if_pos hj]
    rw [hB, hA_split]
    have hle : ∀ j ∈ Finset.range m, j * (j + 1) ≤ m * (m + 1) := by
      intro j hj; rw [Finset.mem_range] at hj; nlinarith
    have h1 : 3 * ∑ j ∈ Finset.range m, j * (j + 1) = (m - 1) * m * (m + 1) := three_mul_sum_pronic m
    have h2 : 3 * ∑ j ∈ Finset.range m, (j + 1) * (j + 2) = m * (m + 1) * (m + 2) := by
      have := three_mul_sum_pronic (m + 1)
      rw [Finset.sum_range_succ'] at this
      simpa using this
    have h3 : 3 * ∑ j ∈ Finset.range m, (m * (m + 1) - j * (j + 1)) =
        3 * (m * (m * (m + 1))) - (m - 1) * m * (m + 1) := by
      rw [Finset.sum_tsub_distrib _ hle, Nat.mul_sub, ← h1]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htot : 3 * (∑ j ∈ Finset.range m, (j + 1) * (j + 2) + ∑ j ∈ Finset.range m, j * (j + 1)) =
        3 * ∑ j ∈ Finset.range m, (m * (m + 1) - j * (j + 1)) := by
      rw [mul_add, h1, h2, h3]
      cases m with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have hle2 : n * (n + 1) * (n + 2) ≤ 3 * ((n + 1) * ((n + 1) * (n + 2))) := by
          have h0 : n ≤ 3 * (n + 1) := by omega
          calc n * (n + 1) * (n + 2) ≤ (3 * (n + 1)) * (n + 1) * (n + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h0)
            _ = 3 * ((n + 1) * ((n + 1) * (n + 2))) := by ring
        zify [hle2]; ring
    omega
  refine ⟨fun r hr => ?_, hsum_eq⟩
  by_cases hrm : r ≤ m
  · have hB_upper_int : ∀ k ≤ m,
        4 * (seqB m k : ℤ) ≤ (2 * (m : ℤ) - (k : ℤ)) * (2 * (m : ℤ) + 2 - (k : ℤ)) := by
      intro k hk
      unfold seqB
      have ht : (k + 1) / 2 ≤ m := by omega
      have hsub1 : ((m - (k + 1) / 2 : ℕ) : ℤ) = (m : ℤ) - (((k + 1) / 2 : ℕ) : ℤ) := by omega
      have hsub2 : ((m + 1 - (k + 1) / 2 : ℕ) : ℤ) = (m : ℤ) + 1 - (((k + 1) / 2 : ℕ) : ℤ) := by omega
      push_cast [hsub1, hsub2]
      have h2t : (k : ℤ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℤ) := by omega
      have h2tm : 2 * (((k + 1) / 2 : ℕ) : ℤ) ≤ 2 * (m : ℤ) := by omega
      calc 4 * (((m : ℤ) - (((k + 1) / 2 : ℕ) : ℤ)) * ((m : ℤ) + 1 - (((k + 1) / 2 : ℕ) : ℤ)))
          = (2 * (m : ℤ) - 2 * (((k + 1) / 2 : ℕ) : ℤ)) *
            (2 * (m : ℤ) + 2 - 2 * (((k + 1) / 2 : ℕ) : ℤ)) := by ring
        _ ≤ (2 * (m : ℤ) - (k : ℤ)) * (2 * (m : ℤ) + 2 - (k : ℤ)) :=
            mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hsum_quad_int : ∀ n : ℕ,
        6 * ∑ k ∈ Finset.range n, (2 * (m : ℤ) - (k : ℤ)) * (2 * (m : ℤ) + 2 - (k : ℤ)) =
          24 * (n : ℤ) * (m : ℤ) * ((m : ℤ) + 1) +
            (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) -
            6 * (2 * (m : ℤ) + 1) * (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, mul_add, iht]; push_cast; ring
    have hA_int : 3 * ∑ k ∈ Finset.range r, (seqA m k : ℤ) =
        3 * (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1) - ((r : ℤ) - 1) * (r : ℤ) * ((r : ℤ) + 1) := by
      have h1 : ∑ k ∈ Finset.range r, (seqA m k : ℤ) =
          ∑ k ∈ Finset.range r, ((m : ℤ) * ((m : ℤ) + 1) - (k : ℤ) * ((k : ℤ) + 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        unfold seqA; rw [if_pos (by omega)]
        have hle : k * (k + 1) ≤ m * (m + 1) := by nlinarith
        zify [hle]
      rw [h1, Finset.sum_sub_distrib, mul_sub, ← three_mul_sum_pronic_int r]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    have h24B : 24 * ∑ k ∈ Finset.range r, (seqB m k : ℤ) ≤
        6 * ∑ k ∈ Finset.range r, (2 * (m : ℤ) - (k : ℤ)) * (2 * (m : ℤ) + 2 - (k : ℤ)) := by
      calc 24 * ∑ k ∈ Finset.range r, (seqB m k : ℤ)
          = 6 * ∑ k ∈ Finset.range r, (4 * (seqB m k : ℤ)) := by rw [← Finset.mul_sum]; ring
        _ ≤ 6 * ∑ k ∈ Finset.range r, (2 * (m : ℤ) - (k : ℤ)) * (2 * (m : ℤ) + 2 - (k : ℤ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
            rw [Finset.mem_range] at hk
            exact hB_upper_int k (by omega)
    have h24A : 24 * ∑ k ∈ Finset.range r, (seqA m k : ℤ) =
        8 * (3 * (r : ℤ) * (m : ℤ) * ((m : ℤ) + 1) - ((r : ℤ) - 1) * (r : ℤ) * ((r : ℤ) + 1)) := by
      rw [← hA_int]; ring
    have hdiff : 6 * ∑ k ∈ Finset.range r, (2 * (m : ℤ) - (k : ℤ)) * (2 * (m : ℤ) + 2 - (k : ℤ)) ≤
        24 * ∑ k ∈ Finset.range r, (seqA m k : ℤ) := by
      rw [hsum_quad_int r, h24A]
      have hrm' : (r : ℤ) ≤ (m : ℤ) := by exact_mod_cast hrm
      cases r with
      | zero => simp
      | succ s =>
        have hs : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
        push_cast at hrm' ⊢
        have hfac : 8 * (3 * ((s : ℤ) + 1) * (m : ℤ) * ((m : ℤ) + 1) -
            ((s : ℤ) + 1 - 1) * ((s : ℤ) + 1) * ((s : ℤ) + 1 + 1)) -
            (24 * ((s : ℤ) + 1) * (m : ℤ) * ((m : ℤ) + 1) +
            ((s : ℤ) + 1) * ((s : ℤ) + 1 - 1) * (2 * ((s : ℤ) + 1) - 1) -
            6 * (2 * (m : ℤ) + 1) * ((s : ℤ) + 1) * ((s : ℤ) + 1 - 1)) =
            ((s : ℤ) + 1) * (s : ℤ) * (12 * (m : ℤ) - 10 * (s : ℤ) - 11) := by ring
        have hnonneg : 0 ≤ ((s : ℤ) + 1) * (s : ℤ) * (12 * (m : ℤ) - 10 * (s : ℤ) - 11) :=
          mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
        linarith
    have hle_int : ∑ k ∈ Finset.range r, (seqB m k : ℤ) ≤ ∑ k ∈ Finset.range r, (seqA m k : ℤ) := by
      linarith
    exact_mod_cast hle_int
  · have hA_full : ∑ k ∈ Finset.range r, seqA m k = ∑ k ∈ Finset.range (2 * m), seqA m k := by
      have hsplit1 : 2 * m = r + (2 * m - r) := by omega
      rw [hsplit1, Finset.sum_range_add]
      have hzero : ∑ i ∈ Finset.range (2 * m - r), seqA m (r + i) = 0 :=
        Finset.sum_eq_zero fun i _ => by unfold seqA; rw [if_neg (by omega)]
      rw [hzero, add_zero]
    rw [hA_full, ← hsum_eq]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hr)

private lemma karamata_strict_AB (q m : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range (2 * m), (seqB m k) ^ q <
      ∑ k ∈ Finset.range (2 * m), (seqA m k) ^ q := by
  have hmaj := seqA_majorizes_seqB m
  let a : ℕ → ℤ := fun k => (seqA m k : ℤ)
  let b : ℕ → ℤ := fun k => (seqB m k : ℤ)
  let d : ℕ → ℤ := fun k => ∑ i ∈ Finset.range q, (a k) ^ i * (b k) ^ (q - 1 - i)
  have hdiff_sum : ∑ k ∈ Finset.range (2 * m), (a k - b k) = 0 := by
    rw [Finset.sum_sub_distrib]
    have : (∑ k ∈ Finset.range (2 * m), a k) = ∑ k ∈ Finset.range (2 * m), b k := by
      dsimp only [a, b]; exact_mod_cast hmaj.2.symm
    omega
  have hpow : ∑ k ∈ Finset.range (2 * m), ((a k) ^ q - (b k) ^ q) =
      ∑ r ∈ Finset.range (2 * m),
        (d r - d (r + 1)) * (∑ k ∈ Finset.range (r + 1), (a k - b k)) := by
    have h1 : ∑ k ∈ Finset.range (2 * m), ((a k) ^ q - (b k) ^ q) =
        ∑ k ∈ Finset.range (2 * m), d k * (a k - b k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_pow_eq_mul_secant (a k) (b k) q (by omega), mul_comm]
    rw [h1, abel_sum_int (2 * m) d (fun k => a k - b k) hdiff_sum]
  have hd_anti : ∀ r, d (r + 1) ≤ d r := by
    intro r
    refine Finset.sum_le_sum fun i _ => ?_
    have ha : a (r + 1) ≤ a r := by dsimp only [a]; exact_mod_cast seqA_antitone m (Nat.le_succ r)
    have hb : b (r + 1) ≤ b r := by dsimp only [b]; exact_mod_cast seqB_antitone m (Nat.le_succ r)
    have ha0 : 0 ≤ a (r + 1) := Nat.cast_nonneg _
    have hb0 : 0 ≤ b (r + 1) := Nat.cast_nonneg _
    exact mul_le_mul (pow_le_pow_left₀ ha0 ha i) (pow_le_pow_left₀ hb0 hb _)
      (pow_nonneg hb0 _) (pow_nonneg (le_trans ha0 ha) _)
  have hS_nonneg : ∀ r ∈ Finset.range (2 * m), 0 ≤ ∑ k ∈ Finset.range (r + 1), (a k - b k) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.sum_sub_distrib]
    have := hmaj.1 (r + 1) (by omega)
    have hcast : (∑ k ∈ Finset.range (r + 1), b k) ≤ ∑ k ∈ Finset.range (r + 1), a k := by
      dsimp only [a, b]; exact_mod_cast this
    omega
  have h1_mem : 1 ∈ Finset.range (2 * m) := by rw [Finset.mem_range]; omega
  have hS2_pos : 0 < ∑ k ∈ Finset.range 2, (a k - b k) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have ha0 : a 0 = (m : ℤ) * ((m : ℤ) + 1) := by
      dsimp [a, seqA]; rw [if_pos (by omega)]; push_cast; ring
    have hb0 : b 0 = (m : ℤ) * ((m : ℤ) + 1) := by
      simp [b, seqB]
    have ha1 : a 1 = (m : ℤ) * ((m : ℤ) + 1) - 2 := by
      dsimp [a, seqA]; rw [if_pos (by omega)]
      have hle : 2 ≤ m * (m + 1) := by nlinarith
      zify [hle]
    have hb1 : b 1 = ((m : ℤ) - 1) * (m : ℤ) := by
      dsimp [b, seqB]
      have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hsub2 : ((m + 1 - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
      push_cast [hsub, hsub2]; ring
    rw [ha0, hb0, ha1, hb1]; nlinarith
  have hd12_pos : d 2 < d 1 := by
    have ha21 : a 2 < a 1 := by
      dsimp [a, seqA]
      by_cases hm3 : 2 < m
      · rw [if_pos hm3, if_pos (by omega)]
        have h1 : 2 ≤ m * (m + 1) := by nlinarith
        have h2 : 6 ≤ m * (m + 1) := by nlinarith
        zify [h1, h2]; push_cast; omega
      · rw [if_neg hm3, if_pos (by omega)]
        have h1 : 2 < m * (m + 1) := by nlinarith
        zify [show 2 ≤ m * (m + 1) by omega] at h1 ⊢
        push_cast at h1 ⊢; omega
    have hb21 : b 2 ≤ b 1 := by dsimp only [b]; exact_mod_cast seqB_antitone m (by omega)
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨q - 1, by rw [Finset.mem_range]; omega, ?_⟩
    · have ha0 : 0 ≤ a 2 := Nat.cast_nonneg _
      have hb0 : 0 ≤ b 2 := Nat.cast_nonneg _
      exact mul_le_mul (pow_le_pow_left₀ ha0 (le_of_lt ha21) i) (pow_le_pow_left₀ hb0 hb21 _)
        (pow_nonneg hb0 _) (pow_nonneg (le_trans ha0 (le_of_lt ha21)) _)
    · simp only [Nat.sub_self, pow_zero, mul_one]
      have ha0 : 0 ≤ a 2 := Nat.cast_nonneg _
      exact pow_lt_pow_left₀ ha21 ha0 (by omega)
  have hterm_pos : 0 < (d 1 - d 2) * ∑ k ∈ Finset.range 2, (a k - b k) :=
    mul_pos (by omega) hS2_pos
  have hall_nonneg : ∀ r ∈ Finset.range (2 * m),
      0 ≤ (d r - d (r + 1)) * ∑ k ∈ Finset.range (r + 1), (a k - b k) := fun r hr =>
    mul_nonneg (by have := hd_anti r; omega) (hS_nonneg r hr)
  have htotal_pos : 0 < ∑ k ∈ Finset.range (2 * m), ((a k) ^ q - (b k) ^ q) := by
    rw [hpow]
    calc (0 : ℤ) < (d 1 - d 2) * ∑ k ∈ Finset.range 2, (a k - b k) := hterm_pos
      _ ≤ ∑ r ∈ Finset.range (2 * m),
            (d r - d (r + 1)) * ∑ k ∈ Finset.range (r + 1), (a k - b k) :=
          Finset.single_le_sum hall_nonneg h1_mem
  rw [Finset.sum_sub_distrib] at htotal_pos
  have hlt : (∑ k ∈ Finset.range (2 * m), ((seqB m k : ℤ) ^ q)) <
      (∑ k ∈ Finset.range (2 * m), ((seqA m k : ℤ) ^ q)) := sub_pos.mp htotal_pos
  exact_mod_cast hlt

theorem theorem5_double_uniqueness_d3_m4_proof (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (2 ≤ m → ((CoreFinsetHD q m).card = (RayFinsetHD q m).card ↔ q = 1)) ∧
    (2 ≤ q → 2 ≤ m → (CoreFinsetHD q m).card < (RayFinsetHD q m).card) ∧
    (((CoreFinsetHD q m).card = (FaceFinsetHD q m).card ∧
      (FaceFinsetHD q m).card = (RayFinsetHD q m).card) ↔ (q = 1 ∧ m = 4)) := by
  have hpart := card_zone_partition_HD q m hq hm
  have hcf := card_Core_add_Face_HD q m hq hm
  have hcore := card_CoreFinsetHD q m
  have hface := card_FaceFinsetHD q m hq hm
  have hS := card_SFinsetHD q m
  have hnr := card_notRayHD q m
  have h_core_add_notRay :
      (CoreFinsetHD q m).card + ((CoreFinsetHD q m).card + (FaceFinsetHD q m).card) =
        2 * ∑ k ∈ Finset.range (2 * m), (seqB m k) ^ q := by
    rw [hcf, hcore, hnr, sum_seqB_eq_core_plus_notRay]; ring
  have h_S_eq : (SFinsetHD q m).card = 2 * ∑ k ∈ Finset.range (2 * m), (seqA m k) ^ q := by
    rw [hS, sum_seqA_eq_SPlus q m hq]
  have hlt : 2 ≤ q → 2 ≤ m → (CoreFinsetHD q m).card < (RayFinsetHD q m).card := by
    intro hq2 hm2
    have hkar := karamata_strict_AB q m hq2 hm2
    omega
  have hq1_eq : q = 1 → (CoreFinsetHD q m).card = (RayFinsetHD q m).card := by
    intro hq1; subst hq1
    have hmaj := (seqA_majorizes_seqB m).2
    simp only [pow_one] at h_core_add_notRay h_S_eq
    omega
  have hdim : 2 ≤ m → ((CoreFinsetHD q m).card = (RayFinsetHD q m).card ↔ q = 1) := by
    intro hm2
    constructor
    · intro heq
      by_contra hne
      have hq2 : 2 ≤ q := by omega
      have := hlt hq2 hm2
      omega
    · exact hq1_eq
  refine ⟨hdim, hlt, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by omega
      subst hm1
      rw [hcore, hface] at h1
      have h0q : (0 : ℕ) ^ q = 0 := zero_pow (by omega)
      simp only [Finset.sum_range_one, zero_mul, h0q, mul_zero] at h1
      have : 0 < 2 * (1 * (1 + 1)) ^ q := by positivity
      omega
    have hq1 : q = 1 := (hdim hm2).mp (h1.trans h2)
    subst hq1
    rw [hcore, hface] at h1
    simp only [pow_one] at h1
    have h3 := three_mul_sum_pronic m
    have hmul : (m - 1) * m * (m + 1) = 3 * (m * (m + 1)) := by omega
    have hpos : 0 < m * (m + 1) := by positivity
    have : m - 1 = 3 := by nlinarith
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    have hcr := hq1_eq rfl
    rw [hcore, hface]
    have hcalc : 2 * ∑ j ∈ Finset.range 4, (j * (j + 1)) ^ 1 = 2 * (4 * (4 + 1)) ^ 1 := by decide
    refine ⟨hcalc, ?_⟩
    rw [← hcalc, ← hcore]
    exact hcr

/-! ## Part 6: Theorem 5d — Continuous Regular `d`-Simplex Uniqueness via Irwin–Hall -/

private noncomputable def posPow (m : ℕ) (t : ℝ) : ℝ :=
  (max (0 : ℝ) t) ^ m

private lemma hasDerivAt_posPow_succ (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (fun x => posPow (m + 1) x / ((m + 1 : ℕ) : ℝ)) (posPow m t) t := by
  have hmpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases ht : 0 < t
  · have hEq : (fun x => posPow (m + 1) x / ((m + 1 : ℕ) : ℝ)) =ᶠ[nhds t]
        (fun x => x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
      filter_upwards [lt_mem_nhds ht] with x hx
      simp [posPow, max_eq_right (le_of_lt hx)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have h1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      simpa using hasDerivAt_pow (m + 1) t
    have h2 := h1.div_const ((m + 1 : ℕ) : ℝ)
    have hmul : ((m + 1 : ℕ) : ℝ) * t ^ m / ((m + 1 : ℕ) : ℝ) = t ^ m :=
      mul_div_cancel_left₀ _ hmpos
    rw [hmul] at h2
    simpa [posPow, max_eq_right (le_of_lt ht)] using h2
  · by_cases ht0 : t < 0
    · have hEq : (fun x => posPow (m + 1) x / ((m + 1 : ℕ) : ℝ)) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds ht0] with x hx
        simp [posPow, max_eq_left (le_of_lt hx), zero_pow (by omega : m + 1 ≠ 0)]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
      simpa [posPow, max_eq_left (le_of_lt ht0), zero_pow (by omega : m ≠ 0)] using
        hasDerivAt_const t (0 : ℝ)
    · have ht_eq : t = 0 := by linarith
      subst ht_eq
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : posPow m 0 = 0 := by simp [posPow, zero_pow (by omega : m ≠ 0)]
      have h0' : posPow (m + 1) 0 = 0 := by simp [posPow, zero_pow (by omega : m + 1 ≠ 0)]
      rw [h0]
      refine squeeze_zero_norm' (a := fun h : ℝ => |h| ^ m / ((m + 1 : ℕ) : ℝ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with h _
        simp only [zero_add, h0', zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_inv, abs_div, Nat.abs_cast]
        by_cases hh : 0 ≤ h
        · have hmax : max (0 : ℝ) h = h := max_eq_right hh
          rw [posPow, hmax, abs_pow, abs_of_nonneg hh, pow_succ']
          have h1 : h⁻¹ * (h * h ^ m / ((m + 1 : ℕ) : ℝ)) =
              (h⁻¹ * h) * (h ^ m / ((m + 1 : ℕ) : ℝ)) := by ring
          by_cases hzero : h = 0
          · subst hzero; simp [zero_pow (by omega : m ≠ 0)]
          · rw [h1, inv_mul_cancel₀ hzero, one_mul]
        · have hmax : max (0 : ℝ) h = 0 := max_eq_left (le_of_lt (not_le.mp hh))
          rw [posPow, hmax, zero_pow (by omega : m + 1 ≠ 0), abs_zero, zero_div, mul_zero]
          positivity
      · have hlim : Filter.Tendsto (fun h : ℝ => |h| ^ m) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
          have : Filter.Tendsto (fun h : ℝ => |h| ^ m) (nhds 0) (nhds (|0| ^ m)) :=
            (continuous_abs.pow m).continuousAt.tendsto
          rw [abs_zero, zero_pow (by omega : m ≠ 0)] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa using hlim.div_const ((m + 1 : ℕ) : ℝ)

private noncomputable def irwinHall (n : ℕ) (t : ℝ) : ℝ :=
  (1 / ((Nat.factorial (n - 1) : ℕ) : ℝ)) *
    ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k) * (Nat.choose n k : ℝ) * posPow (n - 1) (t - (k : ℝ))

private lemma irwinHall_two_le_one (t : ℝ) : irwinHall 2 t ≤ 1 := by
  unfold irwinHall posPow
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  rcases max_cases (0 : ℝ) t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases max_cases (0 : ℝ) (t - 1) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases max_cases (0 : ℝ) (t - 2) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    linarith

private lemma irwinHall_continuous (n : ℕ) : Continuous (irwinHall n) := by
  unfold irwinHall posPow
  have hsum : Continuous (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k) * (Nat.choose n k : ℝ) * (max (0 : ℝ) (t - (k : ℝ))) ^ (n - 1)) := by
    have hgen : ∀ s : Finset ℕ, Continuous (fun t : ℝ => ∑ k ∈ s,
        ((-1 : ℝ) ^ k) * (Nat.choose n k : ℝ) * (max (0 : ℝ) (t - (k : ℝ))) ^ (n - 1)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [continuous_const]
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul ((continuous_const.max (continuous_id.sub continuous_const)).pow _)).add ih
    exact hgen (Finset.range (n + 1))
  exact continuous_const.mul hsum

private lemma integral_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j t hj ih =>
    have hf_j := hf j (Finset.mem_insert_self j t)
    have hf_t : ∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
      clear ih hf hf_j hj
      induction t using Finset.induction with
      | empty => simp [intervalIntegrable_const]
      | insert a' t' ha' iht' =>
        have h1 := hf_t a' (Finset.mem_insert_self _ _)
        have h2 := iht' (fun i hi => hf_t i (Finset.mem_insert_of_mem hi))
        simpa [Finset.sum_insert ha'] using h1.add h2
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add hf_j hsum_int, ih hf_t]

private lemma irwinHall_integral_step (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    ∫ s in (t - 1)..t, irwinHall n s = irwinHall (n + 1) t := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hsub : n - 1 + 1 = n := by omega
  have hterm : ∀ k : ℕ,
      ∫ s in (t - 1)..t, posPow (n - 1) (s - (k : ℝ)) =
        (posPow n (t - (k : ℝ)) - posPow n (t - ((k + 1 : ℕ) : ℝ))) / (n : ℝ) := by
    intro k
    have hderiv : ∀ x ∈ Set.uIcc (t - 1) t,
        HasDerivAt (fun s => posPow (n - 1 + 1) (s - (k : ℝ)) / ((n - 1 + 1 : ℕ) : ℝ))
          (posPow (n - 1) (x - (k : ℝ))) x := by
      intro x _
      have h1 := hasDerivAt_posPow_succ (n - 1) hm1 (x - (k : ℝ))
      have h2 : HasDerivAt (fun s : ℝ => s - (k : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
      simpa [Function.comp_def] using h1.comp x h2
    have hcont : IntervalIntegrable (fun s => posPow (n - 1) (s - (k : ℝ))) MeasureTheory.volume (t - 1) t :=
      ((continuous_const.max (continuous_id.sub continuous_const)).pow _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    rw [hsub]
    have hshift : t - 1 - (k : ℝ) = t - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hshift, sub_div]
  unfold irwinHall
  rw [intervalIntegral.integral_const_mul, integral_finset_sum_local]
  · simp_rw [intervalIntegral.integral_const_mul, hterm]
    have hfac : ((Nat.factorial n : ℕ) : ℝ) = (n : ℝ) * ((Nat.factorial (n - 1) : ℕ) : ℝ) := by
      have : Nat.factorial n = n * Nat.factorial (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      exact_mod_cast this
    simp only [Nat.add_sub_cancel, hfac]
    have hfactor :
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
            ((posPow n (t - (k : ℝ)) - posPow n (t - ((k + 1 : ℕ) : ℝ))) / (n : ℝ)) =
        (1 / (n : ℝ)) *
          ∑ k ∈ Finset.range (n + 2),
            (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * posPow n (t - (k : ℝ)) := by
      have h1 : ∀ k, (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) *
          ((posPow n (t - (k : ℝ)) - posPow n (t - ((k + 1 : ℕ) : ℝ))) / (n : ℝ)) =
          (1 / (n : ℝ)) * ((-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * posPow n (t - (k : ℝ)) -
            (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * posPow n (t - ((k + 1 : ℕ) : ℝ))) := fun k => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib]
      have hRHS :
          ∑ k ∈ Finset.range (n + 2),
            (-1 : ℝ) ^ k * (Nat.choose (n + 1) k : ℝ) * posPow n (t - (k : ℝ)) =
          posPow n t +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℝ) * posPow n (t - ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      rw [hRHS]
      have hLHS1 :
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * posPow n (t - (k : ℝ)) =
          posPow n t +
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) * posPow n (t - ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have hpad :
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) * posPow n (t - ((k + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) * posPow n (t - ((k + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_range_succ]
        simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      rw [hLHS1, hpad, add_sub_assoc]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      rw [pow_succ]
      ring
    rw [hfactor]
    ring
  · intro k _
    exact (continuous_const.mul ((continuous_const.max (continuous_id.sub continuous_const)).pow _)).intervalIntegrable _ _

private lemma irwinHall_le_one (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : irwinHall n t ≤ 1 := by
  induction n, hn using Nat.le_induction generalizing t with
  | base => exact irwinHall_two_le_one t
  | succ k hk ih =>
    rw [← irwinHall_integral_step k hk t]
    have hle : ∫ s in (t - 1)..t, irwinHall k s ≤ ∫ _s in (t - 1)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const (fun s _ => ih s)
      exact (irwinHall_continuous k).intervalIntegrable _ _
    simpa using hle

private lemma simplexCoreVolFrac_eq_irwinHall (d : ℕ) :
    (simplexCoreVolFrac d : ℝ) =
      (2 / ((d : ℝ) + 1)) ^ d * (Nat.factorial d : ℝ) *
        irwinHall (d + 1) (((d : ℝ) + 1) / 2) := by
  unfold simplexCoreVolFrac irwinHall posPow
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hfac_ne : ((Nat.factorial d : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_natCast, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_add]
  have hcancel : (2 / ((d : ℝ) + 1)) ^ d * (Nat.factorial d : ℝ) * (1 / (Nat.factorial d : ℝ)) =
      (2 / ((d : ℝ) + 1)) ^ d := by
    field_simp
  rw [← mul_assoc, hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmax : (2 / ((d : ℝ) + 1)) * max (0 : ℝ) (((d : ℝ) + 1) / 2 - (k : ℝ)) =
      max (0 : ℝ) (1 - 2 * (k : ℝ) / ((d : ℝ) + 1)) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1; field_simp
  calc ((-1 : ℝ) ^ k * (Nat.choose (d + 1) k : ℝ) *
          max (0 : ℝ) (1 - 2 * (k : ℝ) / ((d : ℝ) + 1)) ^ d)
      = (-1 : ℝ) ^ k * (Nat.choose (d + 1) k : ℝ) *
          ((2 / ((d : ℝ) + 1)) * max (0 : ℝ) (((d : ℝ) + 1) / 2 - (k : ℝ))) ^ d := by rw [hmax]
    _ = (2 / ((d : ℝ) + 1)) ^ d *
          ((-1 : ℝ) ^ k * (Nat.choose (d + 1) k : ℝ) *
            max (0 : ℝ) (((d : ℝ) + 1) / 2 - (k : ℝ)) ^ d) := by rw [mul_pow]; ring

private lemma upper_bound_lt_half (d : ℕ) (hd : 5 ≤ d) :
    (2 / ((d : ℝ) + 1)) ^ d * (Nat.factorial d : ℝ) < 1 / 2 := by
  induction d, hd using Nat.le_induction with
  | base =>
    norm_num [Nat.factorial]
  | succ k hk ih =>
    have hstep : (2 / ((k + 1 : ℕ) + 1 : ℝ)) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) <
        (2 / ((k : ℝ) + 1)) ^ k * (Nat.factorial k : ℝ) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hratio : 2 * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 1) < 1 := by
        have hbin : (2 : ℝ) < (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) := by
          have h2 : ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 0 < x →
              1 + (n : ℝ) * x + (n * (n - 1) / 2 : ℝ) * x ^ 2 ≤ (1 + x) ^ n := by
            intro n hn x hx
            induction n, hn using Nat.le_induction with
            | base =>
              norm_num; nlinarith
            | succ m hm ihm =>
              rw [pow_succ]
              have h1x : 0 < 1 + x := by linarith
              calc 1 + ((m + 1 : ℕ) : ℝ) * x + (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) - 1) / 2) * x ^ 2
                  ≤ (1 + (m : ℝ) * x + ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 2) * (1 + x) := by
                    push_cast
                    have hcube : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * x ^ 3 := by
                      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
                      positivity
                    nlinarith
                _ ≤ (1 + x) ^ m * (1 + x) := mul_le_mul_of_nonneg_right ihm (le_of_lt h1x)
          have hge := h2 (k + 1) (by omega) (1 / ((k : ℝ) + 1)) (by positivity)
          have hstrict : (2 : ℝ) < 1 + ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) +
              (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * (1 / ((k : ℝ) + 1)) ^ 2 := by
            push_cast
            have h1 : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
            rw [h1]
            have hpos : 0 < ((k : ℝ) + 1) * (k : ℝ) / 2 * (1 / ((k : ℝ) + 1)) ^ 2 := by
              have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              positivity
            linarith
          exact lt_of_lt_of_le hstrict hge
        have hinv : (((k : ℝ) + 1) / ((k : ℝ) + 2)) = (1 + 1 / ((k : ℝ) + 1))⁻¹ := by
          field_simp; ring
        rw [hinv, inv_pow]
        have hpos : (0 : ℝ) < (1 + 1 / ((k : ℝ) + 1)) ^ (k + 1) := by positivity
        rw [mul_inv_lt_iff₀ hpos, one_mul]
        exact hbin
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have heq : (2 / ((k + 1 : ℕ) + 1 : ℝ)) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) =
          (2 * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 1)) *
            ((2 / ((k : ℝ) + 1)) ^ k * (Nat.factorial k : ℝ)) := by
        rw [hfac]; push_cast
        rw [div_pow, div_pow, div_pow, pow_succ, pow_succ, pow_succ]
        field_simp; ring
      rw [heq]
      have hpos : 0 < (2 / ((k : ℝ) + 1)) ^ k * (Nat.factorial k : ℝ) := by positivity
      nlinarith
    exact lt_trans hstep ih

theorem theorem5_continuous_simplex_uniqueness_proof :
    simplexCoreVolFrac 1 = 1 ∧
    simplexCoreVolFrac 2 = 2 / 3 ∧
    simplexCoreVolFrac 3 = 1 / 2 ∧
    simplexCoreVolFrac 4 = 46 / 125 ∧
    simplexCoreVolFrac 5 = 22 / 81 ∧
    (∀ d : ℕ, 4 ≤ d → simplexCoreVolFrac d < 1 / 2) ∧
    (∀ d : ℕ, 1 ≤ d → (simplexCoreVolFrac d = 1 / 2 ↔ d = 3)) := by
  have h1 : simplexCoreVolFrac 1 = 1 := by
    unfold simplexCoreVolFrac; norm_num [Finset.sum_range_succ, Nat.choose]
  have h2 : simplexCoreVolFrac 2 = 2 / 3 := by
    unfold simplexCoreVolFrac; norm_num [Finset.sum_range_succ, Nat.choose]
  have h3 : simplexCoreVolFrac 3 = 1 / 2 := by
    unfold simplexCoreVolFrac; norm_num [Finset.sum_range_succ, Nat.choose]
  have h4 : simplexCoreVolFrac 4 = 46 / 125 := by
    unfold simplexCoreVolFrac; norm_num [Finset.sum_range_succ, Nat.choose]
  have h5 : simplexCoreVolFrac 5 = 22 / 81 := by
    unfold simplexCoreVolFrac; norm_num [Finset.sum_range_succ, Nat.choose]
  have hlt : ∀ d : ℕ, 4 ≤ d → simplexCoreVolFrac d < 1 / 2 := by
    intro d hd
    by_cases hd4 : d = 4
    · subst hd4; rw [h4]; norm_num
    · have hd5 : 5 ≤ d := by omega
      have hR : (simplexCoreVolFrac d : ℝ) < (1 / 2 : ℝ) := by
        rw [simplexCoreVolFrac_eq_irwinHall d]
        have hih := irwinHall_le_one (d + 1) (by omega) (((d : ℝ) + 1) / 2)
        have hub := upper_bound_lt_half d hd5
        have hpos : 0 ≤ (2 / ((d : ℝ) + 1)) ^ d * (Nat.factorial d : ℝ) := by positivity
        nlinarith
      have hR' : (simplexCoreVolFrac d : ℝ) < ((1 / 2 : ℚ) : ℝ) := by simpa using hR
      exact Rat.cast_lt.mp hR'
  refine ⟨h1, h2, h3, h4, h5, hlt, fun d hd => ?_⟩
  constructor
  · intro heq
    match d with
    | 0 => omega
    | 1 => rw [h1] at heq; norm_num at heq
    | 2 => rw [h2] at heq; norm_num at heq
    | 3 => rfl
    | d' + 4 =>
      have := hlt (d' + 4) (by omega)
      linarith
  · rintro rfl; exact h3

end StellatedTower
