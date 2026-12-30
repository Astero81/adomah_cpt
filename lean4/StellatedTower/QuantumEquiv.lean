import StellatedTower.Lattice

/-!
# StellatedTower.QuantumEquiv

Explicit constructive equivalence `QuantumState m ≃ SNode m` linking the
integer lattice `S_{2m}` to atomic orbital quantum numbers `(p, l, n, m_l)`,
plus spin-slot equivalence `SpinSlot m ≃ Bool × SNode m`.
-/

namespace StellatedTower

/-- Forward map lands strictly inside `SFinset m`. -/
theorem quantumToCoord_mem_SFinset {m : ℕ} (q : QuantumState m) :
    quantumToCoord m q ∈ SFinset m := by
  rcases q with ⟨p, l, n, ml, hl, hn_lo, hn_hi, hml⟩
  unfold quantumToCoord
  rw [mem_SFinset_prop]
  simp only [zabs] at hml ⊢
  cases p
  · simp only [paritySign_false, neg_one_mul, mul_neg, mul_one]
    have hmod : ¬ ((2 * (m : ℤ) - 1 - -(2 * (m : ℤ) - 1 - 4 * (l : ℤ))) % 4 = 0) := by omega
    rw [if_neg hmod]
    omega
  · simp only [paritySign_true, one_mul, mul_one]
    have hmod : (2 * (m : ℤ) - 1 - (2 * (m : ℤ) - 1 - 4 * (l : ℤ))) % 4 = 0 := by omega
    rw [if_pos hmod]
    omega

/-- Inverse map recovering atomic quantum numbers `(p, l, n, m_l)` from any node of `S_{2m}`. -/
def coordToQuantum (m : ℕ) : SNode m → QuantumState m
  | ⟨(U, V, Z), hx⟩ =>
    let B : ℤ := 2 * (m : ℤ) - 1
    let p : Bool := decide ((B - Z) % 4 = 0)
    let s : ℤ := paritySign p
    let l : ℕ := ((B - s * Z) / 4).toNat
    let n : ℕ := ((s * U + 2 * (m : ℤ) + 1) / 2).toNat
    let ml : ℤ := (s * V) / 2
    { p := p
      l := l
      n := n
      ml := ml
      hl := by
        have h := mem_SFinset_prop.1 hx
        simp only [zabs] at h
        dsimp only [l, s, p, B]
        by_cases hm : (2 * (m : ℤ) - 1 - Z) % 4 = 0
        · rw [if_pos hm] at h; simp only [hm, decide_true, paritySign_true, one_mul]; omega
        · rw [if_neg hm] at h; simp only [hm, decide_false, paritySign_false, neg_one_mul]; omega
      hn_lo := by
        have h := mem_SFinset_prop.1 hx
        simp only [zabs] at h
        dsimp only [n, l, s, p, B]
        by_cases hm : (2 * (m : ℤ) - 1 - Z) % 4 = 0
        · rw [if_pos hm] at h; simp only [hm, decide_true, paritySign_true, one_mul]; omega
        · rw [if_neg hm] at h; simp only [hm, decide_false, paritySign_false, neg_one_mul]; omega
      hn_hi := by
        have h := mem_SFinset_prop.1 hx
        simp only [zabs] at h
        dsimp only [n, l, s, p, B]
        by_cases hm : (2 * (m : ℤ) - 1 - Z) % 4 = 0
        · rw [if_pos hm] at h; simp only [hm, decide_true, paritySign_true, one_mul]; omega
        · rw [if_neg hm] at h; simp only [hm, decide_false, paritySign_false, neg_one_mul]; omega
      hml := by
        have h := mem_SFinset_prop.1 hx
        simp only [zabs] at h ⊢
        dsimp only [ml, l, s, p, B]
        by_cases hm : (2 * (m : ℤ) - 1 - Z) % 4 = 0
        · rw [if_pos hm] at h; simp only [hm, decide_true, paritySign_true, one_mul]; omega
        · rw [if_neg hm] at h; simp only [hm, decide_false, paritySign_false, neg_one_mul]; omega }

/-- Constructive equivalence between atomic orbital quantum states and `S_{2m}`. -/
def quantumStateEquiv (m : ℕ) : QuantumState m ≃ SNode m where
  toFun q := ⟨quantumToCoord m q, quantumToCoord_mem_SFinset q⟩
  invFun x := coordToQuantum m x
  left_inv q := by
    rcases q with ⟨p, l, n, ml, hl, hn_lo, hn_hi, hml⟩
    simp only [zabs] at hml
    cases p
    · have hmod : ¬ ((2 * (m : ℤ) - 1 - -(2 * (m : ℤ) - 1 - 4 * (l : ℤ))) % 4 = 0) := by omega
      dsimp only [coordToQuantum, quantumToCoord]
      simp only [paritySign_false, neg_one_mul, hmod, decide_false, neg_neg]
      congr 1 <;> omega
    · have hmod : (2 * (m : ℤ) - 1 - (2 * (m : ℤ) - 1 - 4 * (l : ℤ))) % 4 = 0 := by omega
      dsimp only [coordToQuantum, quantumToCoord]
      simp only [paritySign_true, one_mul, hmod, decide_true]
      congr 1 <;> omega
  right_inv x := by
    rcases x with ⟨⟨U, V, Z⟩, hx⟩
    apply Subtype.ext
    have h := mem_SFinset_prop.1 hx
    simp only [zabs] at h
    simp only [quantumToCoord, coordToQuantum]
    by_cases hm : (2 * (m : ℤ) - 1 - Z) % 4 = 0
    · rw [if_pos hm] at h
      simp only [hm, decide_true, paritySign_true, one_mul, mul_one]
      ext <;> dsimp <;> omega
    · rw [if_neg hm] at h
      simp only [hm, decide_false, paritySign_false, neg_one_mul, mul_neg, mul_one]
      ext <;> dsimp <;> omega

/-- Spin-resolved equivalence: 2 spin slots (`m_s = ±1/2`) per lattice orbital. -/
def spinSlotEquiv (m : ℕ) : SpinSlot m ≃ Bool × SNode m where
  toFun s := (s.spin, quantumStateEquiv m s.state)
  invFun p := ⟨(quantumStateEquiv m).symm p.2, p.1⟩
  left_inv s := by cases s; simp
  right_inv p := by cases p; simp

theorem theorem1_quantum_bijection_proof (m : ℕ) :
    (∀ q : QuantumState m, quantumToCoord m q ∈ SFinset m) ∧
    (∀ x ∈ SFinset m, ∃! q : QuantumState m, quantumToCoord m q = x) ∧
    ∃ e : SpinSlot m ≃ Bool × SNode m,
      ∀ s : SpinSlot m, (e s).1 = s.spin ∧ (e s).2.1 = quantumToCoord m s.state := by
  refine ⟨fun q => quantumToCoord_mem_SFinset q, ?_, ⟨spinSlotEquiv m, fun s => ⟨rfl, rfl⟩⟩⟩
  intro x hx
  refine ⟨(quantumStateEquiv m).symm ⟨x, hx⟩, ?_, ?_⟩
  · exact congrArg Subtype.val ((quantumStateEquiv m).apply_symm_apply ⟨x, hx⟩)
  · intro q hq
    have hsub : quantumStateEquiv m q = ⟨x, hx⟩ := Subtype.ext hq
    calc q = (quantumStateEquiv m).symm (quantumStateEquiv m q) :=
            ((quantumStateEquiv m).symm_apply_apply q).symm
      _ = (quantumStateEquiv m).symm ⟨x, hx⟩ := congrArg (quantumStateEquiv m).symm hsub

end StellatedTower
