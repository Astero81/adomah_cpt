import StellatedTower.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# StellatedTower.Equipartition

Theorem 1:
1. Exact pointwise identity between geometric octahedral zones (`Core`, `Face`, `Ray`)
   and vertical matter–antimatter dipole degree `vertDeg ∈ {2, 1, 0}`.
2. Exact `Finset.card` formulas for `CoreFinset`, `FaceFinset`, `RayFinset`:
   `|Core| = |Ray| = 4·C(m+1, 3)` and `|Face| = 2·m·(m+1)`.
3. Uniqueness of `m = 4` (4 orbital blocks `s, p, d, f`, 8 periods, 120 elements)
   for triple equipartition `|Core| = |Face| = |Ray|`.
-/

namespace StellatedTower

theorem inCore_eq_true_iff {m : ℕ} {x : Coord} :
    inCore m x = true ↔
      x ∈ SFinset m ∧
      2 * |x.1| + |x.2.2| ≤ 2 * (m : ℤ) - 1 ∧
      2 * |x.2.1| + |x.2.2| ≤ 2 * (m : ℤ) - 1 := by
  simp [inCore, mem_SFinset_iff]

theorem inRay_eq_true_iff {m : ℕ} {x : Coord} :
    inRay m x = true ↔
      x ∈ SFinset m ∧
      (2 * |x.1| + |x.2.2| ≥ 2 * (m : ℤ) - 1 + 4 ∨
       2 * |x.2.1| + |x.2.2| ≥ 2 * (m : ℤ) - 1 + 4) := by
  simp [inRay, mem_SFinset_iff]

theorem inFace_eq_true_iff {m : ℕ} {x : Coord} :
    inFace m x = true ↔ x ∈ SFinset m ∧ inCore m x ≠ true ∧ inRay m x ≠ true := by
  simp [inFace, mem_SFinset_iff, and_assoc]

/-- Pointwise identity between geometric zones and vertical dipole degree `vertDeg`. -/
theorem theorem1_zone_degree_identity_proof (m : ℕ) (x : Coord) (hx : x ∈ SFinset m) :
    (x ∈ CoreFinset m ↔ vertDeg m x = 2) ∧
    (x ∈ FaceFinset m ↔ vertDeg m x = 1) ∧
    (x ∈ RayFinset m ↔ vertDeg m x = 0) := by
  rcases x with ⟨U, V, Z⟩
  have hprop := mem_SFinset_prop.1 hx
  have ha : 0 ≤ |U| := abs_nonneg U
  have hb : 0 ≤ |V| := abs_nonneg V
  have ha_odd : |U| % 2 = 1 := by
    have hU := hprop.1; simp only [zabs]; omega
  have hb_even : |V| % 2 = 0 := by
    have hV := hprop.2.1; simp only [zabs]; omega
  have hdeg_le : vertDeg m (U, V, Z) ≤ 2 := by
    unfold vertDeg; split_ifs <;> omega
  have hCR : (inCore m (U, V, Z) = true ↔ vertDeg m (U, V, Z) = 2) ∧
             (inRay m (U, V, Z) = true ↔ vertDeg m (U, V, Z) = 0) := by
    rw [inCore_eq_true_iff, inRay_eq_true_iff]
    simp only [hx, true_and]
    unfold vertDeg
    by_cases hmod : (2 * (m : ℤ) - 1 - Z) % 4 = 0
    · rw [if_pos hmod] at hprop
      have hmodU : ¬ ((2 * (m : ℤ) - 1 - (Z + 2)) % 4 = 0) := by omega
      have hmodD : ¬ ((2 * (m : ℤ) - 1 - (Z - 2)) % 4 = 0) := by omega
      have hup : (U, V, Z + 2) ∈ SFinset m ↔
          |Z + 2| ≤ 2 * (m : ℤ) - 1 ∧ 2 * |U| ≤ 2 * (m : ℤ) - 1 - (Z + 2) ∧
          2 * |V| ≤ 2 * (m : ℤ) - 1 + (Z + 2) := by
        rw [mem_SFinset_prop, if_neg hmodU]
        constructor
        · intro h; exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        · intro h; exact ⟨hprop.1, hprop.2.1, by omega, h.1, h.2.1, h.2.2⟩
      have hdn : (U, V, Z - 2) ∈ SFinset m ↔
          |Z - 2| ≤ 2 * (m : ℤ) - 1 ∧ 2 * |U| ≤ 2 * (m : ℤ) - 1 - (Z - 2) ∧
          2 * |V| ≤ 2 * (m : ℤ) - 1 + (Z - 2) := by
        rw [mem_SFinset_prop, if_neg hmodD]
        constructor
        · intro h; exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        · intro h; exact ⟨hprop.1, hprop.2.1, by omega, h.1, h.2.1, h.2.2⟩
      generalize |U| = a at ha ha_odd hprop hup hdn ⊢
      generalize |V| = b at hb hb_even hprop hup hdn ⊢
      simp only [zabs] at hprop hup hdn ⊢
      by_cases hu : (U, V, Z + 2) ∈ SFinset m <;> by_cases hd : (U, V, Z - 2) ∈ SFinset m
      · rw [if_pos hu, if_pos hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
      · rw [if_pos hu, if_neg hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
      · rw [if_neg hu, if_pos hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
      · rw [if_neg hu, if_neg hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
    · rw [if_neg hmod] at hprop
      have hmodU : (2 * (m : ℤ) - 1 - (Z + 2)) % 4 = 0 := by omega
      have hmodD : (2 * (m : ℤ) - 1 - (Z - 2)) % 4 = 0 := by omega
      have hup : (U, V, Z + 2) ∈ SFinset m ↔
          |Z + 2| ≤ 2 * (m : ℤ) - 1 ∧ 2 * |U| ≤ 2 * (m : ℤ) - 1 + (Z + 2) ∧
          2 * |V| ≤ 2 * (m : ℤ) - 1 - (Z + 2) := by
        rw [mem_SFinset_prop, if_pos hmodU]
        constructor
        · intro h; exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        · intro h; exact ⟨hprop.1, hprop.2.1, by omega, h.1, h.2.1, h.2.2⟩
      have hdn : (U, V, Z - 2) ∈ SFinset m ↔
          |Z - 2| ≤ 2 * (m : ℤ) - 1 ∧ 2 * |U| ≤ 2 * (m : ℤ) - 1 + (Z - 2) ∧
          2 * |V| ≤ 2 * (m : ℤ) - 1 - (Z - 2) := by
        rw [mem_SFinset_prop, if_pos hmodD]
        constructor
        · intro h; exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
        · intro h; exact ⟨hprop.1, hprop.2.1, by omega, h.1, h.2.1, h.2.2⟩
      generalize |U| = a at ha ha_odd hprop hup hdn ⊢
      generalize |V| = b at hb hb_even hprop hup hdn ⊢
      simp only [zabs] at hprop hup hdn ⊢
      by_cases hu : (U, V, Z + 2) ∈ SFinset m <;> by_cases hd : (U, V, Z - 2) ∈ SFinset m
      · rw [if_pos hu, if_pos hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
      · rw [if_pos hu, if_neg hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
      · rw [if_neg hu, if_pos hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
      · rw [if_neg hu, if_neg hd]; rw [hup] at hu; rw [hdn] at hd; constructor <;> omega
  simp only [CoreFinset, FaceFinset, RayFinset, Finset.mem_filter, hx, true_and, and_true,
    inFace_eq_true_iff, ne_eq, hCR.1, hCR.2]
  constructor <;> omega

/-- Exact rectangle of Core nodes on a given layer `(p, l)` of `S_{2m}`. -/
def coreLayerFinset (m : ℕ) (p : Bool) (l : ℕ) : Finset Coord :=
  let Z : ℤ := paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))
  if 2 * l < m then
    (oddIcc l ×ˢ evenIcc l).image (fun uv => (uv.1, uv.2, Z))
  else
    (oddIcc (m - l) ×ˢ evenIcc (m - l - 1)).image (fun uv => (uv.1, uv.2, Z))

/-- Exact rectangle of Core+Face (i.e. `vertDeg ≥ 1`) nodes on layer `(p, l)`. -/
def coreFaceLayerFinset (m : ℕ) (p : Bool) (l : ℕ) : Finset Coord :=
  let Z : ℤ := paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))
  if 2 * l < m then
    (oddIcc (l + 1) ×ˢ evenIcc l).image (fun uv => (uv.1, uv.2, Z))
  else
    (oddIcc (m - l) ×ˢ evenIcc (m - l)).image (fun uv => (uv.1, uv.2, Z))

theorem card_coreLayerFinset {m : ℕ} (p : Bool) {l : ℕ} (_hl : l < m) :
    (coreLayerFinset m p l).card =
      if 2 * l < m then 2 * l * (2 * l + 1)
      else 2 * (m - l) * (2 * (m - l - 1) + 1) := by
  unfold coreLayerFinset
  split_ifs
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, card_oddIcc, card_evenIcc]
    · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, card_oddIcc, card_evenIcc]
    · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1

theorem card_coreFaceLayerFinset {m : ℕ} (p : Bool) {l : ℕ} (_hl : l < m) :
    (coreFaceLayerFinset m p l).card =
      if 2 * l < m then 2 * (l + 1) * (2 * l + 1)
      else 2 * (m - l) * (2 * (m - l) + 1) := by
  unfold coreFaceLayerFinset
  split_ifs
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, card_oddIcc, card_evenIcc]
    · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1
  · rw [Finset.card_image_of_injective]
    · rw [Finset.card_product, card_oddIcc, card_evenIcc]
    · intro a b hab; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2.1

theorem coreLayerFinset_eq_filter {m : ℕ} (p : Bool) {l : ℕ} (hl : l < m) :
    coreLayerFinset m p l = (layerFinset m p l).filter (fun x => inCore m x) := by
  ext ⟨U, V, Z⟩
  simp only [Finset.mem_filter, mem_layerFinset, inCore_eq_true_iff, zabs]
  unfold coreLayerFinset
  split_ifs with h2l
  · simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_oddIcc, mem_evenIcc, zabs]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, rfl⟩
      have hmem : (u, v, paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))) ∈ SFinset m := by
        rw [SFinset_eq_biUnion_layers]
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_range, mem_layerFinset, mem_oddIcc, mem_evenIcc, zabs]
        exact ⟨(p, l), hl, ⟨hu1, by omega⟩, ⟨hv1, hv2⟩, rfl⟩
      refine ⟨⟨⟨hu1, by omega⟩, ⟨hv1, hv2⟩, rfl⟩, hmem, ?_, ?_⟩ <;>
        cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] <;> omega
    · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hZ⟩, _, hc1, hc2⟩
      refine ⟨(U, V), ⟨⟨hu1, ?_⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, hZ.symm⟩
      cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] at hZ <;> omega
  · simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_oddIcc, mem_evenIcc, zabs]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, rfl⟩
      have hmem : (u, v, paritySign p * (2 * (m : ℤ) - 1 - 4 * (l : ℤ))) ∈ SFinset m := by
        rw [SFinset_eq_biUnion_layers]
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_range, mem_layerFinset, mem_oddIcc, mem_evenIcc, zabs]
        exact ⟨(p, l), hl, ⟨hu1, hu2⟩, ⟨hv1, by omega⟩, rfl⟩
      refine ⟨⟨⟨hu1, hu2⟩, ⟨hv1, by omega⟩, rfl⟩, hmem, ?_, ?_⟩ <;>
        cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] <;> omega
    · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hZ⟩, _, hc1, hc2⟩
      refine ⟨(U, V), ⟨⟨hu1, hu2⟩, ⟨hv1, ?_⟩⟩, rfl, rfl, hZ.symm⟩
      cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] at hZ <;> omega

theorem coreFaceLayerFinset_eq_filter {m : ℕ} (p : Bool) {l : ℕ} (hl : l < m) :
    coreFaceLayerFinset m p l = (layerFinset m p l).filter (fun x => !inRay m x) := by
  ext ⟨U, V, Z⟩
  simp only [Finset.mem_filter, mem_layerFinset, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, inRay_eq_true_iff, zabs]
  unfold coreFaceLayerFinset
  split_ifs with h2l
  · simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_oddIcc, mem_evenIcc, zabs]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, rfl⟩
      refine ⟨⟨⟨hu1, by omega⟩, ⟨hv1, hv2⟩, rfl⟩, ?_⟩
      rintro ⟨_, hge⟩
      cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] at hge <;> omega
    · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hZ⟩, hnr⟩
      have hmem : (U, V, Z) ∈ SFinset m := by
        rw [SFinset_eq_biUnion_layers]
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_range, mem_layerFinset, mem_oddIcc, mem_evenIcc, zabs]
        exact ⟨(p, l), hl, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hZ⟩
      refine ⟨(U, V), ⟨⟨hu1, ?_⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, hZ.symm⟩
      have hnot : ¬ (2 * max U (-U) + max Z (-Z) ≥ 2 * (m : ℤ) - 1 + 4 ∨
                     2 * max V (-V) + max Z (-Z) ≥ 2 * (m : ℤ) - 1 + 4) :=
        fun hc => hnr ⟨hmem, hc⟩
      cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] at hZ <;> omega
  · simp only [Finset.mem_image, Finset.mem_product, Prod.mk.injEq, mem_oddIcc, mem_evenIcc, zabs]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl, rfl, rfl⟩
      refine ⟨⟨⟨hu1, hu2⟩, ⟨hv1, by omega⟩, rfl⟩, ?_⟩
      rintro ⟨_, hge⟩
      cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] at hge <;> omega
    · rintro ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hZ⟩, hnr⟩
      have hmem : (U, V, Z) ∈ SFinset m := by
        rw [SFinset_eq_biUnion_layers]
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_range, mem_layerFinset, mem_oddIcc, mem_evenIcc, zabs]
        exact ⟨(p, l), hl, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hZ⟩
      refine ⟨(U, V), ⟨⟨hu1, hu2⟩, ⟨hv1, ?_⟩⟩, rfl, rfl, hZ.symm⟩
      have hnot : ¬ (2 * max U (-U) + max Z (-Z) ≥ 2 * (m : ℤ) - 1 + 4 ∨
                     2 * max V (-V) + max Z (-Z) ≥ 2 * (m : ℤ) - 1 + 4) :=
        fun hc => hnr ⟨hmem, hc⟩
      cases p <;> simp only [paritySign_true, paritySign_false, one_mul, neg_one_mul] at hZ <;> omega

/-- Arithmetic identity `6 * C(m+1, 3) = (m - 1) * m * (m + 1)`. -/
theorem six_mul_choose_three (m : ℕ) :
    6 * Nat.choose (m + 1) 3 = (m - 1) * m * (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hch : Nat.choose (k + 2) 3 = Nat.choose (k + 1) 2 + Nat.choose (k + 1) 3 :=
      Nat.choose_succ_succ (k + 1) 2
    have hch2 : 2 * Nat.choose (k + 1) 2 = k * (k + 1) := by
      rw [Nat.choose_two_right]
      simp only [Nat.add_sub_cancel]
      have hdvd : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(2 * t + 1) * t, by ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      have := Nat.mul_div_cancel' hdvd
      nlinarith
    cases k with
    | zero => decide
    | succ j =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith

/-- Direct bijection proving the Core layer sum equals `∑ j ∈ range m, j * (j + 1)`. -/
private theorem sum_core_eq_sum_pronic (m : ℕ) :
    ∑ l ∈ Finset.range m,
      (if 2 * l < m then 2 * l * (2 * l + 1) else 2 * (m - l) * (2 * (m - l - 1) + 1)) =
    ∑ j ∈ Finset.range m, j * (j + 1) := by
  refine Finset.sum_nbij'
    (fun l => if 2 * l < m then 2 * l else 2 * (m - l) - 1)
    (fun j => if j % 2 = 0 then j / 2 else m - (j + 1) / 2)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl; simp only [Finset.mem_range] at hl ⊢; split_ifs <;> omega
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; split_ifs <;> omega
  · intro l hl; simp only [Finset.mem_range] at hl; split_ifs <;> omega
  · intro j hj; simp only [Finset.mem_range] at hj; split_ifs <;> omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    split_ifs with h2l
    · rfl
    · have h1 : 2 * (m - l - 1) + 1 = 2 * (m - l) - 1 := by omega
      have h2 : 2 * (m - l) - 1 + 1 = 2 * (m - l) := by omega
      rw [h1, h2, mul_comm]

private theorem three_mul_sum_pronic (m : ℕ) :
    3 * ∑ j ∈ Finset.range m, j * (j + 1) = (m - 1) * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Exact layer sum for `Core ∪ Face` equals `∑ j ∈ range m, (j + 1) * (j + 2)`. -/
private theorem sum_coreFace_eq_sum_pronic_shift (m : ℕ) :
    ∑ l ∈ Finset.range m,
      (if 2 * l < m then 2 * (l + 1) * (2 * l + 1) else 2 * (m - l) * (2 * (m - l) + 1)) =
    ∑ j ∈ Finset.range m, (j + 1) * (j + 2) := by
  refine Finset.sum_nbij'
    (fun l => if 2 * l < m then 2 * l else 2 * (m - l) - 1)
    (fun j => if j % 2 = 0 then j / 2 else m - (j + 1) / 2)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl; simp only [Finset.mem_range] at hl ⊢; split_ifs <;> omega
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; split_ifs <;> omega
  · intro l hl; simp only [Finset.mem_range] at hl; split_ifs <;> omega
  · intro j hj; simp only [Finset.mem_range] at hj; split_ifs <;> omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    split_ifs with h2l
    · ring
    · have h1 : 2 * (m - l) - 1 + 1 = 2 * (m - l) := by omega
      have h2 : 2 * (m - l) - 1 + 2 = 2 * (m - l) + 1 := by omega
      rw [h1, h2]

private theorem three_mul_sum_pronic_shift (m : ℕ) :
    3 * ∑ j ∈ Finset.range m, (j + 1) * (j + 2) = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Exact cardinality of `SFinset m`: `3 * |S_{2m}| = 2m(m+1)(2m+1)`. -/
theorem three_mul_card_SFinset (m : ℕ) :
    3 * (SFinset m).card = 2 * m * (m + 1) * (2 * m + 1) := by
  rw [SFinset_eq_biUnion_layers, Finset.card_biUnion (pairwiseDisjoint_layers m)]
  simp only [Finset.sum_product, card_layerFinset, Fintype.sum_bool]
  have hsum : ∀ n : ℕ, 3 * ∑ l ∈ Finset.range n, (2 * (n - l) * (2 * l + 1)) =
      n * (n + 1) * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hsplit : ∑ l ∈ Finset.range (k + 1), 2 * (k + 1 - l) * (2 * l + 1) =
          (∑ l ∈ Finset.range k, 2 * (k - l) * (2 * l + 1)) +
          ∑ l ∈ Finset.range (k + 1), 2 * (2 * l + 1) := by
        rw [Finset.sum_range_succ]
        have : ∑ l ∈ Finset.range k, 2 * (k + 1 - l) * (2 * l + 1) =
            ∑ l ∈ Finset.range k, (2 * (k - l) * (2 * l + 1) + 2 * (2 * l + 1)) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_range] at hl
          have hsub : k + 1 - l = (k - l) + 1 := by omega
          rw [hsub]; ring
        rw [this, Finset.sum_add_distrib, Finset.sum_range_succ]
        simp [Nat.add_assoc]
      have hodd : ∑ l ∈ Finset.range (k + 1), (2 * l + 1) = (k + 1) ^ 2 := by
        clear ih hsplit
        induction k with
        | zero => simp
        | succ j ihj => rw [Finset.sum_range_succ, ihj]; ring
      have hodd2 : ∑ l ∈ Finset.range (k + 1), 2 * (2 * l + 1) = 2 * (k + 1) ^ 2 := by
        rw [← Finset.mul_sum, hodd]
      rw [hsplit, hodd2, Nat.mul_add, ih]
      ring
  have := hsum m
  linarith

/-- Exact cardinality of `CoreFinset m`. -/
theorem card_CoreFinset (m : ℕ) : (CoreFinset m).card = 4 * Nat.choose (m + 1) 3 := by
  have hCore : CoreFinset m =
      ((Finset.univ : Finset Bool) ×ˢ Finset.range m).biUnion
        (fun pl : Bool × ℕ => coreLayerFinset m pl.1 pl.2) := by
    unfold CoreFinset
    rw [SFinset_eq_biUnion_layers, Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun ⟨p, l⟩ hpl => ?_
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hpl
    exact (coreLayerFinset_eq_filter p hpl).symm
  have hdisj : Set.PairwiseDisjoint (↑((Finset.univ : Finset Bool) ×ˢ Finset.range m) : Set (Bool × ℕ))
      (fun pl : Bool × ℕ => coreLayerFinset m pl.1 pl.2) := by
    intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range] at ha hb
    change Disjoint (coreLayerFinset m a.1 a.2) (coreLayerFinset m b.1 b.2)
    rw [coreLayerFinset_eq_filter a.1 ha, coreLayerFinset_eq_filter b.1 hb]
    exact (pairwiseDisjoint_layers m (by simpa using ha) (by simpa using hb) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hCore, Finset.card_biUnion hdisj]
  simp only [Finset.sum_product]
  have h1 : ∀ p : Bool,
      ∑ l ∈ Finset.range m, (coreLayerFinset m p l).card = ∑ j ∈ Finset.range m, j * (j + 1) := by
    intro p
    rw [← sum_core_eq_sum_pronic m]
    exact Finset.sum_congr rfl fun l hl => card_coreLayerFinset p (Finset.mem_range.1 hl)
  simp only [h1, Fintype.sum_bool]
  have hp := three_mul_sum_pronic m
  have hc := six_mul_choose_three m
  linarith

/-- Exact cardinality of `CoreFinset m ∪ FaceFinset m` (i.e. `¬ inRay`). -/
theorem card_notRayFinset (m : ℕ) :
    3 * ((SFinset m).filter (fun x => !inRay m x)).card = 2 * m * (m + 1) * (m + 2) := by
  have hCF : (SFinset m).filter (fun x => !inRay m x) =
      ((Finset.univ : Finset Bool) ×ˢ Finset.range m).biUnion
        (fun pl : Bool × ℕ => coreFaceLayerFinset m pl.1 pl.2) := by
    rw [SFinset_eq_biUnion_layers, Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun ⟨p, l⟩ hpl => ?_
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hpl
    exact (coreFaceLayerFinset_eq_filter p hpl).symm
  have hdisj : Set.PairwiseDisjoint (↑((Finset.univ : Finset Bool) ×ˢ Finset.range m) : Set (Bool × ℕ))
      (fun pl : Bool × ℕ => coreFaceLayerFinset m pl.1 pl.2) := by
    intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range] at ha hb
    change Disjoint (coreFaceLayerFinset m a.1 a.2) (coreFaceLayerFinset m b.1 b.2)
    rw [coreFaceLayerFinset_eq_filter a.1 ha, coreFaceLayerFinset_eq_filter b.1 hb]
    exact (pairwiseDisjoint_layers m (by simpa using ha) (by simpa using hb) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hCF, Finset.card_biUnion hdisj]
  simp only [Finset.sum_product]
  have h1 : ∀ p : Bool,
      ∑ l ∈ Finset.range m, (coreFaceLayerFinset m p l).card =
        ∑ j ∈ Finset.range m, (j + 1) * (j + 2) := by
    intro p
    rw [← sum_coreFace_eq_sum_pronic_shift m]
    exact Finset.sum_congr rfl fun l hl => card_coreFaceLayerFinset p (Finset.mem_range.1 hl)
  simp only [h1, Fintype.sum_bool]
  have hp := three_mul_sum_pronic_shift m
  linarith

/-- Exact zone cardinalities for all `m : ℕ`. -/
theorem theorem1_zone_cardinalities_proof (m : ℕ) :
    (CoreFinset m).card = 4 * Nat.choose (m + 1) 3 ∧
    (FaceFinset m).card = 2 * m * (m + 1) ∧
    (RayFinset m).card = 4 * Nat.choose (m + 1) 3 := by
  have hCore := card_CoreFinset m
  have hS := three_mul_card_SFinset m
  have hCF := card_notRayFinset m
  have hDisjCF : Disjoint (CoreFinset m) (FaceFinset m) := by
    rw [Finset.disjoint_left]
    intro x hc hf
    simp only [CoreFinset, FaceFinset, Finset.mem_filter, inFace_eq_true_iff] at hc hf
    exact hf.2.2.1 hc.2
  have hUnionCF : CoreFinset m ∪ FaceFinset m = (SFinset m).filter (fun x => !inRay m x) := by
    ext x
    simp only [Finset.mem_union, CoreFinset, FaceFinset, Finset.mem_filter,
      inFace_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    constructor
    · rintro (⟨hx, hc⟩ | ⟨hx, _, _, hnr⟩)
      · refine ⟨hx, ?_⟩
        rw [inCore_eq_true_iff] at hc
        rw [inRay_eq_true_iff]
        simp only [zabs] at hc ⊢
        omega
      · exact ⟨hx, hnr⟩
    · rintro ⟨hx, hnr⟩
      by_cases hc : inCore m x = true
      · exact Or.inl ⟨hx, hc⟩
      · exact Or.inr ⟨hx, hx, hc, hnr⟩
  have hCardCF : (CoreFinset m).card + (FaceFinset m).card =
      ((SFinset m).filter (fun x => !inRay m x)).card := by
    rw [← Finset.card_union_of_disjoint hDisjCF, hUnionCF]
  have hCardAll : ((SFinset m).filter (fun x => !inRay m x)).card + (RayFinset m).card =
      (SFinset m).card := by
    have hdisj : Disjoint ((SFinset m).filter (fun x => !inRay m x)) (RayFinset m) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [RayFinset, Finset.mem_filter, Bool.not_eq_true'] at h1 h2
      rw [h2.2] at h1; exact Bool.noConfusion h1.2
    have hunion : (SFinset m).filter (fun x => !inRay m x) ∪ RayFinset m = SFinset m := by
      ext x; simp only [Finset.mem_union, RayFinset, Finset.mem_filter]
      cases inRay m x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hch := six_mul_choose_three m
  refine ⟨hCore, ?_, ?_⟩
  · cases m with
    | zero =>
      simp only [Nat.choose, Nat.mul_zero, Nat.zero_mul] at hCF hCore
      omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at hch
      have h1 : 3 * (CoreFinset (k + 1)).card = 2 * k * (k + 1) * (k + 2) := by nlinarith
      have h2 : 3 * ((CoreFinset (k + 1)).card + (FaceFinset (k + 1)).card) =
          2 * (k + 1) * (k + 2) * (k + 3) := by rw [hCardCF]; exact hCF
      nlinarith
  · cases m with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_mul] at hS hCF
      omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at hch
      have h1 : 3 * (4 * Nat.choose (k + 2) 3) = 2 * k * (k + 1) * (k + 2) := by nlinarith
      nlinarith

/-- Uniqueness of `m = 4` for triple equipartition `|Core| = |Face| = |Ray|`. -/
theorem theorem1_uniqueness_m_eq_4_proof (m : ℕ) (hm : 1 ≤ m) :
    ((CoreFinset m).card = (FaceFinset m).card ∧
     (FaceFinset m).card = (RayFinset m).card) ↔ m = 4 := by
  obtain ⟨hC, hF, hR⟩ := theorem1_zone_cardinalities_proof m
  have hch := six_mul_choose_three m
  rw [hC, hF, hR]
  constructor
  · rintro ⟨h1, _⟩
    have h2 : 4 * ((m - 1) * m * (m + 1)) = 12 * m * (m + 1) := by nlinarith
    have hpos : 0 < m * (m + 1) := by positivity
    have h3 : (m - 1) * (m * (m + 1)) = 3 * (m * (m + 1)) := by nlinarith
    have h4 : m - 1 = 3 := Nat.eq_of_mul_eq_mul_right hpos h3
    omega
  · rintro rfl
    decide

end StellatedTower
