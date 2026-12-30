import StellatedTower.Equipartition

/-!
# StellatedTower.FiberDecomposition

Theorem 4a & 4b:
1. Vertical projection `π_{uv}(S_{2m}) = {(U odd, V even) | |U| + |V| ≤ 2m - 1}`
   has exact cardinality `2m²` (Bohr shell capacity).
2. Every node of `S_{2m}` belongs either to `RayFinset m` (isolated vertex `P₁`
   in `G_z`, count `4·C(m+1, 3)`), or to the unique symmetric vertical chain
   in its column `(U, V)` of strictly even length `2r` where `r = m + 1 - max(|U|, |V|)`
   (`2(m + 1 - r)` chains for each `r ∈ {1, ..., m}`).
-/

namespace StellatedTower

/-- Exact characterization of the vertical projection `ProjUV m`. -/
theorem mem_ProjUV_iff {m : ℕ} {U V : ℤ} :
    (U, V) ∈ ProjUV m ↔ U % 2 ≠ 0 ∧ V % 2 = 0 ∧ |U| + |V| ≤ 2 * (m : ℤ) - 1 := by
  unfold ProjUV
  simp only [Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v, Z⟩, h, rfl, rfl⟩
    rw [mem_SFinset_prop] at h
    simp only [zabs] at h ⊢
    split_ifs at h <;> omega
  · rintro ⟨hU, hV, hsum⟩
    simp only [zabs] at hsum
    by_cases hmod : (2 * (m : ℤ) - 1 - (|U| - |V|)) % 4 = 0
    · refine ⟨(U, V, |U| - |V|), ?_, rfl, rfl⟩
      rw [mem_SFinset_prop, if_pos hmod]
      simp only [zabs] at hmod ⊢
      omega
    · have hmod2 : (2 * (m : ℤ) - 1 - (|U| - |V| + 2)) % 4 = 0 := by
        simp only [zabs] at hmod ⊢; omega
      refine ⟨(U, V, |U| - |V| + 2), ?_, rfl, rfl⟩
      rw [mem_SFinset_prop, if_pos hmod2]
      simp only [zabs] at hmod hmod2 ⊢
      omega

/-- Theorem 4a: `|ProjUV m| = 2m²` (Bohr shell capacity). -/
theorem card_ProjUV (m : ℕ) : (ProjUV m).card = 2 * m ^ 2 := by
  have hbi : ProjUV m =
      (Finset.range m).biUnion fun k =>
        ({2 * (k : ℤ) + 1, -(2 * (k : ℤ) + 1)} : Finset ℤ) ×ˢ evenIcc (m - 1 - k) := by
    ext ⟨U, V⟩
    simp only [mem_ProjUV_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton, mem_evenIcc, zabs]
    constructor
    · rintro ⟨hU, hV, hsum⟩
      refine ⟨((max U (-U) - 1) / 2).toNat, ?_, ?_, hV, ?_⟩
      · omega
      · by_cases hpos : 0 ≤ U
        · left; omega
        · right; omega
      · omega
    · rintro ⟨k, hk, hU, hV, hVle⟩
      rcases hU with rfl | rfl <;> omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ)
      (fun k => ({2 * (k : ℤ) + 1, -(2 * (k : ℤ) + 1)} : Finset ℤ) ×ˢ evenIcc (m - 1 - k)) := by
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨U, V⟩ ha hb
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.1 with rfl | rfl <;> rcases hb.1 with h | h <;> exact hne (by omega)
  rw [hbi, Finset.card_biUnion hdisj]
  have hcard : ∀ k ∈ Finset.range m,
      (({2 * (k : ℤ) + 1, -(2 * (k : ℤ) + 1)} : Finset ℤ) ×ˢ evenIcc (m - 1 - k)).card =
      2 * (2 * (m - 1 - k) + 1) := by
    intro k _
    rw [Finset.card_product, Finset.card_pair (by omega), card_evenIcc]
  rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum]
  have hrev : ∑ k ∈ Finset.range m, (2 * (m - 1 - k) + 1) = ∑ j ∈ Finset.range m, (2 * j + 1) := by
    refine Finset.sum_nbij' (fun k => m - 1 - k) (fun j => m - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro k hk; rw [Finset.mem_range] at hk; omega
    · intro j hj; rw [Finset.mem_range] at hj; omega
    · intro k _; rfl
  have hodd : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 * j + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hrev, hodd m]

/-- Columns `(U, V)` supporting an even vertical M–A chain of length `2r` (`r = m + 1 - M`),
characterized by `U` odd, `V` even, and `max(|U|, |V|) ≤ m` (equivalently `|U| ≤ m ∧ |V| ≤ m`). -/
def ChainCols (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    (fun uv => uv.1 % 2 ≠ 0 ∧ uv.2 % 2 = 0)

theorem mem_ChainCols_iff {m : ℕ} {U V : ℤ} :
    (U, V) ∈ ChainCols m ↔ U % 2 ≠ 0 ∧ V % 2 = 0 ∧ max |U| |V| ≤ (m : ℤ) := by
  unfold ChainCols
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, max_le_iff, zabs]
  omega

/-- Half-length `r = m + 1 - max(|U|, |V|)` of the vertical M–A chain in column `(U, V)`. -/
def chainHalfLen (m : ℕ) (uv : ℤ × ℤ) : ℕ :=
  m + 1 - (max |uv.1| |uv.2|).toNat

theorem chainHalfLen_mem_Icc {m : ℕ} {uv : ℤ × ℤ} (h : uv ∈ ChainCols m) :
    chainHalfLen m uv ∈ Finset.Icc 1 m := by
  rcases uv with ⟨U, V⟩
  rw [mem_ChainCols_iff] at h
  simp only [Finset.mem_Icc, chainHalfLen, zabs] at h ⊢
  omega

/-- Exact count of columns in `ChainCols m` with `max(|U|, |V|) = M` is `2 * M` for `1 ≤ M ≤ m`. -/
theorem card_ChainCols_at_radius {m : ℕ} {r : ℕ} (hr : r ∈ Finset.Icc 1 m) :
    ((ChainCols m).filter (fun uv => chainHalfLen m uv = r)).card = 2 * (m + 1 - r) := by
  rw [Finset.mem_Icc] at hr
  set M : ℕ := m + 1 - r with hM_def
  have hM1 : 1 ≤ M := by omega
  have hMm : M ≤ m := by omega
  have hfilt : (ChainCols m).filter (fun uv => chainHalfLen m uv = r) =
      (ChainCols m).filter (fun uv => max |uv.1| |uv.2| = (M : ℤ)) := by
    ext ⟨U, V⟩
    simp only [Finset.mem_filter]
    simp only [mem_ChainCols_iff, chainHalfLen, zabs]
    constructor <;> rintro ⟨⟨h1, h2, h3⟩, h4⟩ <;> refine ⟨⟨h1, h2, h3⟩, ?_⟩ <;> omega
  rw [hfilt]
  rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `M = 2t` (even, `t ≥ 1`): `|V| = 2t` (2 choices `±2t`) and `U ∈ oddIcc t` (`2t` choices) → `4t = 2M`!
    have hset : (ChainCols m).filter (fun uv => max |uv.1| |uv.2| = (M : ℤ)) =
        oddIcc t ×ˢ ({(M : ℤ), -(M : ℤ)} : Finset ℤ) := by
      ext ⟨U, V⟩
      simp only [Finset.mem_filter, mem_ChainCols_iff, Finset.mem_product, mem_oddIcc,
        Finset.mem_insert, Finset.mem_singleton]
      simp only [zabs]
      constructor
      · rintro ⟨⟨hU, hV, _⟩, hmax⟩
        refine ⟨⟨hU, by omega⟩, ?_⟩
        by_cases hp : 0 ≤ V
        · left; omega
        · right; omega
      · rintro ⟨⟨hU, hUle⟩, rfl | rfl⟩ <;> refine ⟨⟨hU, by omega, by omega⟩, by omega⟩
    rw [hset, Finset.card_product, card_oddIcc, Finset.card_pair (by omega)]
    omega
  · -- `M = 2t + 1` (odd): `|U| = 2t + 1` (2 choices) and `V ∈ evenIcc t` (`2t + 1` choices) → `2(2t+1) = 2M`!
    have hset : (ChainCols m).filter (fun uv => max |uv.1| |uv.2| = (M : ℤ)) =
        ({(M : ℤ), -(M : ℤ)} : Finset ℤ) ×ˢ evenIcc t := by
      ext ⟨U, V⟩
      simp only [Finset.mem_filter, mem_ChainCols_iff, Finset.mem_product, mem_evenIcc,
        Finset.mem_insert, Finset.mem_singleton]
      simp only [zabs]
      constructor
      · rintro ⟨⟨hU, hV, _⟩, hmax⟩
        refine ⟨?_, ⟨hV, by omega⟩⟩
        by_cases hp : 0 ≤ U
        · left; omega
        · right; omega
      · rintro ⟨rfl | rfl, ⟨hV, hVle⟩⟩ <;> refine ⟨⟨by omega, hV, by omega⟩, by omega⟩
    rw [hset, Finset.card_product, Finset.card_pair (by omega), card_evenIcc]
    omega

/-- Key characterization: a non-Ray vertex `(U, V, Z) ∈ SFinset m` lies strictly in
`ChainCols m` with `|Z| ≤ 2 * chainHalfLen m (U, V) - 1` (and conversely every such point
is a non-Ray vertex of `SFinset m`)! -/
theorem mem_notRay_iff_chain {m : ℕ} {U V Z : ℤ} :
    ((U, V, Z) ∈ SFinset m ∧ (U, V, Z) ∉ RayFinset m) ↔
      (U, V) ∈ ChainCols m ∧ Z % 2 ≠ 0 ∧ |Z| ≤ 2 * (chainHalfLen m (U, V) : ℤ) - 1 := by
  simp only [RayFinset, Finset.mem_filter, inRay_eq_true_iff, mem_ChainCols_iff, chainHalfLen, zabs]
  constructor
  · rintro ⟨hS, hnotR⟩
    have hprop := mem_SFinset_prop.1 hS
    simp only [zabs] at hprop
    have hbound : ¬ (2 * max U (-U) + max Z (-Z) ≥ 2 * (m : ℤ) - 1 + 4 ∨
                     2 * max V (-V) + max Z (-Z) ≥ 2 * (m : ℤ) - 1 + 4) := by
      intro hc; exact hnotR ⟨hS, hS, hc⟩
    split_ifs at hprop <;> omega
  · rintro ⟨⟨hU, hV, hM⟩, hZ, hZle⟩
    have hS : (U, V, Z) ∈ SFinset m := by
      rw [mem_SFinset_prop]; simp only [zabs]
      split_ifs <;> omega
    refine ⟨hS, ?_⟩
    rintro ⟨_, _, hge⟩
    omega

/-- Component index type for `G_z(S_{2m})`: isolated Ray vertices `P₁` plus
even-chain columns `ChainCols m`. -/
abbrev FiberIndex (m : ℕ) :=
  { x : Coord // x ∈ RayFinset m } ⊕ { uv : ℤ × ℤ // uv ∈ ChainCols m }

/-- Length of each connected component of `G_z(S_{2m})`. -/
def fiberLen (m : ℕ) : FiberIndex m → ℕ
  | Sum.inl _ => 1
  | Sum.inr uv => 2 * chainHalfLen m uv.1

/-- Explicit constructive bijection `SNode m ≃ Σ i : FiberIndex m, Fin (fiberLen m i)`. -/
def fiberEquiv (m : ℕ) : SNode m ≃ Σ i : FiberIndex m, Fin (fiberLen m i) where
  toFun
    | ⟨⟨U, V, Z⟩, hx⟩ =>
      if hR : (U, V, Z) ∈ RayFinset m then
        ⟨Sum.inl ⟨(U, V, Z), hR⟩, ⟨0, Nat.zero_lt_one⟩⟩
      else
        have hch := (mem_notRay_iff_chain (m := m)).1 ⟨hx, hR⟩
        let uv : { uv : ℤ × ℤ // uv ∈ ChainCols m } := ⟨(U, V), hch.1⟩
        let idx : ℕ := ((Z + (2 * (chainHalfLen m (U, V) : ℤ) - 1)) / 2).toNat
        ⟨Sum.inr uv, ⟨idx, by
          have hZ1 := hch.2.1
          have hZ2 := hch.2.2
          simp only [zabs] at hZ2
          change ((Z + (2 * (chainHalfLen m (U, V) : ℤ) - 1)) / 2).toNat <
            2 * chainHalfLen m (U, V)
          omega⟩⟩
  invFun
    | ⟨Sum.inl r, _⟩ => ⟨r.1, (Finset.mem_filter.1 r.2).1⟩
    | ⟨Sum.inr ⟨⟨U, V⟩, huv⟩, ⟨j, hj⟩⟩ =>
      let Z : ℤ := -(2 * (chainHalfLen m (U, V) : ℤ) - 1) + 2 * (j : ℤ)
      ⟨(U, V, Z), by
        have hj' : j < 2 * chainHalfLen m (U, V) := hj
        have hch : (U, V, Z) ∈ SFinset m ∧ (U, V, Z) ∉ RayFinset m := by
          rw [mem_notRay_iff_chain]
          dsimp only [Z]
          refine ⟨huv, by omega, by simp only [zabs]; omega⟩
        exact hch.1⟩
  left_inv x := by
    rcases x with ⟨⟨U, V, Z⟩, hx⟩
    by_cases hR : (U, V, Z) ∈ RayFinset m
    · simp [hR]
    · simp only [hR, ↓reduceDIte]
      apply Subtype.ext
      have hch := (mem_notRay_iff_chain (m := m)).1 ⟨hx, hR⟩
      have hZ1 := hch.2.1
      have hZ2 := hch.2.2
      simp only [zabs] at hZ2
      simp only [Prod.mk.injEq, true_and]
      omega
  right_inv p := by
    rcases p with ⟨⟨x, hx⟩ | ⟨⟨U, V⟩, huv⟩, ⟨j, hj⟩⟩
    · simp only [fiberLen] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [hx]
    · have hj' : j < 2 * chainHalfLen m (U, V) := hj
      have hnr : (U, V, -(2 * (chainHalfLen m (U, V) : ℤ) - 1) + 2 * (j : ℤ)) ∉ RayFinset m := by
        have hch : (U, V, -(2 * (chainHalfLen m (U, V) : ℤ) - 1) + 2 * (j : ℤ)) ∈ SFinset m ∧
            (U, V, -(2 * (chainHalfLen m (U, V) : ℤ) - 1) + 2 * (j : ℤ)) ∉ RayFinset m := by
          rw [mem_notRay_iff_chain]
          exact ⟨huv, by omega, by simp only [zabs]; omega⟩
        exact hch.2
      simp only [hnr, ↓reduceDIte]
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Fin.ext
      dsimp only
      omega

/-- `fiberEquiv m` is an exact graph isomorphism between `G_z(S_{2m})` and the disjoint
union of paths `P_{fiberLen i}`. -/
theorem fiberEquiv_adj_iff (m : ℕ) (a b : SNode m) :
    verticalAdj a.1 b.1 ↔
      (fiberEquiv m a).1 = (fiberEquiv m b).1 ∧
        ((fiberEquiv m a).2.1 + 1 = (fiberEquiv m b).2.1 ∨
         (fiberEquiv m b).2.1 + 1 = (fiberEquiv m a).2.1) := by
  suffices ∀ p q : (Σ i : FiberIndex m, Fin (fiberLen m i)),
      verticalAdj ((fiberEquiv m).symm p).1 ((fiberEquiv m).symm q).1 ↔
      p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1) by
    simpa using this (fiberEquiv m a) (fiberEquiv m b)
  intro p q
  rcases p with ⟨⟨xa, hxa⟩ | ⟨⟨Ua, Va⟩, ha⟩, ⟨ja, hja⟩⟩ <;>
  rcases q with ⟨⟨xb, hxb⟩ | ⟨⟨Ub, Vb⟩, hb⟩, ⟨jb, hjb⟩⟩
  · -- Ray vs Ray: impossible since Ray vertices have `vertDeg = 0`!
    simp only [fiberLen] at hja hjb
    constructor
    · intro hadj
      have hS := (Finset.mem_filter.1 hxa).1
      have hdeg0 := (theorem1_zone_degree_identity_proof m xa hS).2.2.1 hxa
      have hSb := (Finset.mem_filter.1 hxb).1
      rcases xa with ⟨U1, V1, Z1⟩; rcases xb with ⟨U2, V2, Z2⟩
      unfold verticalAdj at hadj
      dsimp [fiberEquiv] at hadj
      rcases hadj with ⟨rfl, rfl, hZ | hZ⟩
      · have : (U1, V1, Z1 + 2) ∈ SFinset m := by simpa [hZ] using hSb
        unfold vertDeg at hdeg0; simp [this] at hdeg0
      · have : (U1, V1, Z1 - 2) ∈ SFinset m := by simpa [show Z1 - 2 = Z2 by omega] using hSb
        unfold vertDeg at hdeg0; simp [this] at hdeg0
    · rintro ⟨_, h | h⟩ <;> (dsimp only at h; omega)
  · -- Ray vs Chain: impossible since Ray has `vertDeg = 0`!
    constructor
    · intro hadj
      have hS := (Finset.mem_filter.1 hxa).1
      have hdeg0 := (theorem1_zone_degree_identity_proof m xa hS).2.2.1 hxa
      have hSb : ((fiberEquiv m).symm ⟨Sum.inr ⟨(Ub, Vb), hb⟩, ⟨jb, hjb⟩⟩).1 ∈ SFinset m :=
        ((fiberEquiv m).symm ⟨Sum.inr ⟨(Ub, Vb), hb⟩, ⟨jb, hjb⟩⟩).2
      rcases xa with ⟨U1, V1, Z1⟩
      unfold verticalAdj at hadj; dsimp [fiberEquiv] at hadj hSb
      rcases hadj with ⟨rfl, rfl, hZ | hZ⟩
      · have : (U1, V1, Z1 + 2) ∈ SFinset m := by simpa [hZ] using hSb
        unfold vertDeg at hdeg0; simp [this] at hdeg0
      · have : (U1, V1, Z1 - 2) ∈ SFinset m := by
          have heq : Z1 - 2 = -(2 * (chainHalfLen m (U1, V1) : ℤ) - 1) + 2 * (jb : ℤ) := by omega
          simpa [heq] using hSb
        unfold vertDeg at hdeg0; simp [this] at hdeg0
    · rintro ⟨h, _⟩; exact nomatch h
  · -- Chain vs Ray: symmetric impossible!
    constructor
    · intro hadj
      have hS := (Finset.mem_filter.1 hxb).1
      have hdeg0 := (theorem1_zone_degree_identity_proof m xb hS).2.2.1 hxb
      have hSa : ((fiberEquiv m).symm ⟨Sum.inr ⟨(Ua, Va), ha⟩, ⟨ja, hja⟩⟩).1 ∈ SFinset m :=
        ((fiberEquiv m).symm ⟨Sum.inr ⟨(Ua, Va), ha⟩, ⟨ja, hja⟩⟩).2
      rcases xb with ⟨U2, V2, Z2⟩
      unfold verticalAdj at hadj; dsimp [fiberEquiv] at hadj hSa
      rcases hadj with ⟨hU, hV, hZ | hZ⟩
      · subst hU hV
        have : (Ua, Va, Z2 - 2) ∈ SFinset m := by
          have heq : Z2 - 2 = -(2 * (chainHalfLen m (Ua, Va) : ℤ) - 1) + 2 * (ja : ℤ) := by omega
          simpa [heq] using hSa
        unfold vertDeg at hdeg0; simp [this] at hdeg0
      · subst hU hV
        have : (Ua, Va, Z2 + 2) ∈ SFinset m := by simpa [hZ] using hSa
        unfold vertDeg at hdeg0; simp [this] at hdeg0
    · rintro ⟨h, _⟩; exact nomatch h
  · -- Chain vs Chain: identical column `(Ua, Va) = (Ub, Vb)` and `|ja - jb| = 1`!
    unfold verticalAdj; dsimp [fiberEquiv]
    constructor
    · rintro ⟨hU, hV, hZ⟩
      subst hU hV
      refine ⟨rfl, ?_⟩
      omega
    · rintro ⟨h, hj⟩
      have huv : (Ua, Va) = (Ub, Vb) := by
        have := Sum.inr.inj h
        exact congrArg Subtype.val this
      rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      omega

theorem theorem4_fiber_decomposition_proof (m : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (len : I → ℕ)
      (e : SNode m ≃ Σ i : I, Fin (len i)),
      (∀ a b : SNode m,
        verticalAdj a.1 b.1 ↔
        (e a).1 = (e b).1 ∧
          ((e a).2.1 + 1 = (e b).2.1 ∨ (e b).2.1 + 1 = (e a).2.1)) ∧
      (Finset.univ.filter fun i : I => len i = 1).card = 4 * Nat.choose (m + 1) 3 ∧
      (∀ r ∈ Finset.Icc 1 m,
        (Finset.univ.filter fun i : I => len i = 2 * r).card = 2 * (m + 1 - r)) ∧
      (∀ i : I, len i = 1 ∨ ∃ r ∈ Finset.Icc 1 m, len i = 2 * r) := by
  refine ⟨FiberIndex m, inferInstance, inferInstance, fiberLen m, fiberEquiv m,
    fiberEquiv_adj_iff m, ?_, ?_, ?_⟩
  · -- Count of `len i = 1` equals `|RayFinset m| = 4 * C(m + 1, 3)`
    have hbij : (Finset.univ.filter fun i : FiberIndex m => fiberLen m i = 1).card =
        (RayFinset m).card := by
      refine Finset.card_nbij (fun i => match i with | Sum.inl r => r.1 | Sum.inr _ => (0, 0, 0)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases i with r | uv
        · exact r.2
        · exfalso; simp only [fiberLen] at hi; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases a with ra | uva <;> rcases b with rb | uvb
        · exact congrArg Sum.inl (Subtype.ext hab)
        · exfalso; simp only [fiberLen] at hb; omega
        · exfalso; simp only [fiberLen] at ha; omega
        · exfalso; simp only [fiberLen] at ha; omega
      · intro x hx
        refine ⟨Sum.inl ⟨x, hx⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
    rw [hbij]
    exact (theorem1_zone_cardinalities_proof m).2.2
  · -- Count of `len i = 2 * r` equals `2 * (m + 1 - r)`
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hbij : (Finset.univ.filter fun i : FiberIndex m => fiberLen m i = 2 * r).card =
        ((ChainCols m).filter fun uv => chainHalfLen m uv = r).card := by
      refine Finset.card_nbij (fun i => match i with | Sum.inr uv => uv.1 | Sum.inl _ => (0, 0)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases i with r' | uv
        · exfalso; simp only [fiberLen] at hi; omega
        · simp only [Finset.mem_coe, Finset.mem_filter, uv.2, true_and]
          simp only [fiberLen] at hi; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rcases a with ra | uva <;> rcases b with rb | uvb
        · exfalso; simp only [fiberLen] at ha; omega
        · exfalso; simp only [fiberLen] at ha; omega
        · exfalso; simp only [fiberLen] at hb; omega
        · exact congrArg Sum.inr (Subtype.ext hab)
      · intro uv huv
        simp only [Finset.mem_coe, Finset.mem_filter] at huv
        refine ⟨Sum.inr ⟨uv, huv.1⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact congrArg (2 * ·) huv.2
    rw [hbij]
    exact card_ChainCols_at_radius hr
  · -- Every component has `len = 1` or `len = 2 * r` with `r ∈ Icc 1 m`
    intro i
    rcases i with r | uv
    · exact Or.inl rfl
    · exact Or.inr ⟨chainHalfLen m uv.1, chainHalfLen_mem_Icc uv.2, rfl⟩

end StellatedTower
