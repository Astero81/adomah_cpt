import StellatedTower.Lattice

/-!
# StellatedTower.ChainComplex

Theorem 3c:
Proof of the cubical chain complex axioms over an arbitrary commutative ring `R`:
  - `∂₁ ∘ ∂₂ = 0`,
  - `∂₂ ∘ ∂₃ = 0`,
  - `ε ∘ ∂₁ = 0`.
-/

namespace StellatedTower

section MembershipHelpers

theorem mem_EFinset_u {m : ℕ} {x : Coord} :
    (EdgeDir.u, x) ∈ EFinset m ↔ x ∈ SFinset m ∧ (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m := by
  simp [EFinset, EuFinset]

theorem mem_EFinset_v {m : ℕ} {x : Coord} :
    (EdgeDir.v, x) ∈ EFinset m ↔ x ∈ SFinset m ∧ (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m := by
  simp [EFinset, EvFinset]

theorem mem_EFinset_z {m : ℕ} {x : Coord} :
    (EdgeDir.z, x) ∈ EFinset m ↔ x ∈ SFinset m ∧ (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m := by
  simp [EFinset, EzFinset]

theorem mem_FFinset_uv {m : ℕ} {x : Coord} :
    (FaceDir.uv, x) ∈ FFinset m ↔
      x ∈ SFinset m ∧ (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m ∧
      (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m ∧ (x.1 + 2, x.2.1 + 2, x.2.2) ∈ SFinset m := by
  simp [FFinset, FuvFinset]

theorem mem_FFinset_uz {m : ℕ} {x : Coord} :
    (FaceDir.uz, x) ∈ FFinset m ↔
      x ∈ SFinset m ∧ (x.1 + 2, x.2.1, x.2.2) ∈ SFinset m ∧
      (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m ∧ (x.1 + 2, x.2.1, x.2.2 + 2) ∈ SFinset m := by
  simp [FFinset, FuzFinset]

theorem mem_FFinset_vz {m : ℕ} {x : Coord} :
    (FaceDir.vz, x) ∈ FFinset m ↔
      x ∈ SFinset m ∧ (x.1, x.2.1 + 2, x.2.2) ∈ SFinset m ∧
      (x.1, x.2.1, x.2.2 + 2) ∈ SFinset m ∧ (x.1, x.2.1 + 2, x.2.2 + 2) ∈ SFinset m := by
  simp [FFinset, FvzFinset]

theorem mem_CubesFinset_iff {m : ℕ} {x : Coord} :
    x ∈ CubesFinset m ↔
      (FaceDir.uv, x) ∈ FFinset m ∧ (FaceDir.uv, (x.1, x.2.1, x.2.2 + 2)) ∈ FFinset m := by
  simp [CubesFinset, FuvFinset, mem_FFinset_uv]

end MembershipHelpers

section EvalHelpers

variable {m : ℕ} {R : Type*} [CommRing R]

theorem eval1_d2_u (g : Chain2 m R) (U V Z : ℤ) :
    eval1 m R (d2 m R g) .u (U, V, Z) =
      (eval2 m R g .uv (U, V, Z) - eval2 m R g .uv (U, V - 2, Z)) +
      (eval2 m R g .uz (U, V, Z) - eval2 m R g .uz (U, V, Z - 2)) := by
  unfold eval1
  split_ifs with h
  · rfl
  · -- If edge `(u, U, V, Z) ∉ EFinset m`, none of the 4 incident 2-cells can lie in `FFinset m`.
    rw [mem_EFinset_u] at h
    have h1 : (FaceDir.uv, (U, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uv]; intro hc; exact h ⟨hc.1, hc.2.1⟩
    have h2 : (FaceDir.uv, (U, V - 2, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uv]; intro hc
      exact h ⟨by simpa using hc.2.2.1, by simpa using hc.2.2.2⟩
    have h3 : (FaceDir.uz, (U, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uz]; intro hc; exact h ⟨hc.1, hc.2.1⟩
    have h4 : (FaceDir.uz, (U, V, Z - 2)) ∉ FFinset m := by
      rw [mem_FFinset_uz]; intro hc
      exact h ⟨by simpa using hc.2.2.1, by simpa using hc.2.2.2⟩
    simp [eval2, h1, h2, h3, h4]

theorem eval1_d2_v (g : Chain2 m R) (U V Z : ℤ) :
    eval1 m R (d2 m R g) .v (U, V, Z) =
      (eval2 m R g .uv (U - 2, V, Z) - eval2 m R g .uv (U, V, Z)) +
      (eval2 m R g .vz (U, V, Z) - eval2 m R g .vz (U, V, Z - 2)) := by
  unfold eval1
  split_ifs with h
  · rfl
  · rw [mem_EFinset_v] at h
    have h1 : (FaceDir.uv, (U - 2, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uv]; intro hc
      exact h ⟨by simpa using hc.2.1, by simpa using hc.2.2.2⟩
    have h2 : (FaceDir.uv, (U, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uv]; intro hc; exact h ⟨hc.1, hc.2.2.1⟩
    have h3 : (FaceDir.vz, (U, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_vz]; intro hc; exact h ⟨hc.1, hc.2.1⟩
    have h4 : (FaceDir.vz, (U, V, Z - 2)) ∉ FFinset m := by
      rw [mem_FFinset_vz]; intro hc
      exact h ⟨by simpa using hc.2.2.1, by simpa using hc.2.2.2⟩
    simp [eval2, h1, h2, h3, h4]

theorem eval1_d2_z (g : Chain2 m R) (U V Z : ℤ) :
    eval1 m R (d2 m R g) .z (U, V, Z) =
      (eval2 m R g .uz (U - 2, V, Z) - eval2 m R g .uz (U, V, Z)) +
      (eval2 m R g .vz (U, V - 2, Z) - eval2 m R g .vz (U, V, Z)) := by
  unfold eval1
  split_ifs with h
  · rfl
  · rw [mem_EFinset_z] at h
    have h1 : (FaceDir.uz, (U - 2, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uz]; intro hc
      exact h ⟨by simpa using hc.2.1, by simpa using hc.2.2.2⟩
    have h2 : (FaceDir.uz, (U, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_uz]; intro hc; exact h ⟨hc.1, hc.2.2.1⟩
    have h3 : (FaceDir.vz, (U, V - 2, Z)) ∉ FFinset m := by
      rw [mem_FFinset_vz]; intro hc
      exact h ⟨by simpa using hc.2.1, by simpa using hc.2.2.2⟩
    have h4 : (FaceDir.vz, (U, V, Z)) ∉ FFinset m := by
      rw [mem_FFinset_vz]; intro hc; exact h ⟨hc.1, hc.2.2.1⟩
    simp [eval2, h1, h2, h3, h4]

theorem eval2_d3_uv (h : Chain3 m R) (U V Z : ℤ) :
    eval2 m R (d3 m R h) .uv (U, V, Z) =
      eval3 m R h (U, V, Z - 2) - eval3 m R h (U, V, Z) := by
  unfold eval2
  split_ifs with hf
  · rfl
  · have h1 : (U, V, Z - 2) ∉ CubesFinset m := by
      rw [mem_CubesFinset_iff]; intro hc; exact hf (by simpa using hc.2)
    have h2 : (U, V, Z) ∉ CubesFinset m := by
      rw [mem_CubesFinset_iff]; intro hc; exact hf hc.1
    simp [eval3, h1, h2]

theorem eval2_d3_uz (h : Chain3 m R) (U V Z : ℤ) :
    eval2 m R (d3 m R h) .uz (U, V, Z) =
      eval3 m R h (U, V, Z) - eval3 m R h (U, V - 2, Z) := by
  unfold eval2
  split_ifs with hf
  · rfl
  · rw [mem_FFinset_uz] at hf
    have h1 : (U, V, Z) ∉ CubesFinset m := by
      rw [mem_CubesFinset_iff, mem_FFinset_uv, mem_FFinset_uv]
      intro ⟨hc1, hc2⟩; exact hf ⟨hc1.1, hc1.2.1, hc2.1, hc2.2.1⟩
    have h2 : (U, V - 2, Z) ∉ CubesFinset m := by
      rw [mem_CubesFinset_iff, mem_FFinset_uv, mem_FFinset_uv]
      intro ⟨hc1, hc2⟩
      exact hf ⟨by simpa using hc1.2.2.1, by simpa using hc1.2.2.2,
                by simpa using hc2.2.2.1, by simpa using hc2.2.2.2⟩
    simp [eval3, h1, h2]

theorem eval2_d3_vz (h : Chain3 m R) (U V Z : ℤ) :
    eval2 m R (d3 m R h) .vz (U, V, Z) =
      eval3 m R h (U - 2, V, Z) - eval3 m R h (U, V, Z) := by
  unfold eval2
  split_ifs with hf
  · rfl
  · rw [mem_FFinset_vz] at hf
    have h1 : (U - 2, V, Z) ∉ CubesFinset m := by
      rw [mem_CubesFinset_iff, mem_FFinset_uv, mem_FFinset_uv]
      intro ⟨hc1, hc2⟩
      exact hf ⟨by simpa using hc1.2.1, by simpa using hc1.2.2.2,
                by simpa using hc2.2.1, by simpa using hc2.2.2.2⟩
    have h2 : (U, V, Z) ∉ CubesFinset m := by
      rw [mem_CubesFinset_iff, mem_FFinset_uv, mem_FFinset_uv]
      intro ⟨hc1, hc2⟩; exact hf ⟨hc1.1, hc1.2.2.1, hc2.1, hc2.2.2.1⟩
    simp [eval3, h1, h2]

end EvalHelpers

/-- `∂₁ ∘ ∂₂ = 0` over any commutative ring `R`. -/
theorem d1_comp_d2 (m : ℕ) (R : Type*) [CommRing R] :
    (d1 m R).comp (d2 m R) = 0 := by
  apply LinearMap.ext
  intro g
  funext ⟨⟨U, V, Z⟩, hv⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  change (eval1 m R (d2 m R g) .u (U - 2, V, Z) - eval1 m R (d2 m R g) .u (U, V, Z)) +
         (eval1 m R (d2 m R g) .v (U, V - 2, Z) - eval1 m R (d2 m R g) .v (U, V, Z)) +
         (eval1 m R (d2 m R g) .z (U, V, Z - 2) - eval1 m R (d2 m R g) .z (U, V, Z)) = 0
  rw [eval1_d2_u, eval1_d2_u, eval1_d2_v, eval1_d2_v, eval1_d2_z, eval1_d2_z]
  ring

/-- `∂₂ ∘ ∂₃ = 0` over any commutative ring `R`. -/
theorem d2_comp_d3 (m : ℕ) (R : Type*) [CommRing R] :
    (d2 m R).comp (d3 m R) = 0 := by
  apply LinearMap.ext
  intro h
  funext ⟨⟨dir, ⟨U, V, Z⟩⟩, he⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  cases dir
  · change (eval2 m R (d3 m R h) .uv (U, V, Z) - eval2 m R (d3 m R h) .uv (U, V - 2, Z)) +
           (eval2 m R (d3 m R h) .uz (U, V, Z) - eval2 m R (d3 m R h) .uz (U, V, Z - 2)) = 0
    rw [eval2_d3_uv, eval2_d3_uv, eval2_d3_uz, eval2_d3_uz]
    ring
  · change (eval2 m R (d3 m R h) .uv (U - 2, V, Z) - eval2 m R (d3 m R h) .uv (U, V, Z)) +
           (eval2 m R (d3 m R h) .vz (U, V, Z) - eval2 m R (d3 m R h) .vz (U, V, Z - 2)) = 0
    rw [eval2_d3_uv, eval2_d3_uv, eval2_d3_vz, eval2_d3_vz]
    ring
  · change (eval2 m R (d3 m R h) .uz (U - 2, V, Z) - eval2 m R (d3 m R h) .uz (U, V, Z)) +
           (eval2 m R (d3 m R h) .vz (U, V - 2, Z) - eval2 m R (d3 m R h) .vz (U, V, Z)) = 0
    rw [eval2_d3_uz, eval2_d3_uz, eval2_d3_vz, eval2_d3_vz]
    ring

/-- Helper: shifting a sum over `SFinset m` cancels start/end contributions of edges in direction `dir`. -/
private theorem sum_shift_cancel (m : ℕ) (R : Type*) [CommRing R]
    (f : Chain1 m R) (dir : EdgeDir) (shift : Coord → Coord) (unshift : Coord → Coord)
    (hlu : ∀ x, unshift (shift x) = x) (hru : ∀ x, shift (unshift x) = x)
    (hmem : ∀ x, (dir, x) ∈ EFinset m → x ∈ SFinset m ∧ shift x ∈ SFinset m) :
    ∑ v : Cell0 m, (eval1 m R f dir (unshift v.1) - eval1 m R f dir v.1) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hL : ∑ v : Cell0 m, eval1 m R f dir (unshift v.1) =
      ∑ x ∈ SFinset m, eval1 m R f dir (unshift x) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := SFinset m) (f := fun x => eval1 m R f dir (unshift x))]
  have hR : ∑ v : Cell0 m, eval1 m R f dir v.1 =
      ∑ x ∈ SFinset m, eval1 m R f dir x := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (s := SFinset m) (f := fun x => eval1 m R f dir x)]
  rw [hL, hR]
  -- Both sums equal the sum over the active edge set `{x ∈ SFinset m | (dir, x) ∈ EFinset m}`.
  have h1 : ∑ x ∈ SFinset m, eval1 m R f dir (unshift x) =
      ∑ x ∈ (SFinset m).filter (fun x => (dir, unshift x) ∈ EFinset m), eval1 m R f dir (unshift x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold eval1; split_ifs <;> rfl
  have h2 : ∑ x ∈ SFinset m, eval1 m R f dir x =
      ∑ x ∈ (SFinset m).filter (fun x => (dir, x) ∈ EFinset m), eval1 m R f dir x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold eval1; split_ifs <;> rfl
  rw [h1, h2]
  have heq : ∑ x ∈ (SFinset m).filter (fun x => (dir, unshift x) ∈ EFinset m),
      eval1 m R f dir (unshift x) =
      ∑ x ∈ (SFinset m).filter (fun x => (dir, x) ∈ EFinset m), eval1 m R f dir x := by
    refine Finset.sum_nbij' unshift shift ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨(hmem _ hx.2).1, hx.2⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨(hmem _ hy.2).2, by rw [hlu]; exact hy.2⟩
    · intro x _; exact hru x
    · intro y _; exact hlu y
    · intro _ _; rfl
  rw [heq, sub_self]

/-- `ε ∘ ∂₁ = 0` over any commutative ring `R`. -/
theorem aug_comp_d1 (m : ℕ) (R : Type*) [CommRing R] :
    (aug m R).comp (d1 m R) = 0 := by
  apply LinearMap.ext
  intro f
  change ∑ v : Cell0 m,
    ((eval1 m R f .u (v.1.1 - 2, v.1.2.1, v.1.2.2) - eval1 m R f .u v.1) +
     (eval1 m R f .v (v.1.1, v.1.2.1 - 2, v.1.2.2) - eval1 m R f .v v.1) +
     (eval1 m R f .z (v.1.1, v.1.2.1, v.1.2.2 - 2) - eval1 m R f .z v.1)) = 0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hu := sum_shift_cancel m R f .u
    (fun x => (x.1 + 2, x.2.1, x.2.2)) (fun x => (x.1 - 2, x.2.1, x.2.2))
    (fun ⟨_, _, _⟩ => by simp) (fun ⟨_, _, _⟩ => by simp)
    (fun _ h => mem_EFinset_u.1 h)
  have hv := sum_shift_cancel m R f .v
    (fun x => (x.1, x.2.1 + 2, x.2.2)) (fun x => (x.1, x.2.1 - 2, x.2.2))
    (fun ⟨_, _, _⟩ => by simp) (fun ⟨_, _, _⟩ => by simp)
    (fun _ h => mem_EFinset_v.1 h)
  have hz := sum_shift_cancel m R f .z
    (fun x => (x.1, x.2.1, x.2.2 + 2)) (fun x => (x.1, x.2.1, x.2.2 - 2))
    (fun ⟨_, _, _⟩ => by simp) (fun ⟨_, _, _⟩ => by simp)
    (fun _ h => mem_EFinset_z.1 h)
  rw [hu, hv, hz, add_zero, add_zero]

theorem theorem3_chain_complex_axioms_proof (m : ℕ) (R : Type*) [CommRing R] :
    (d1 m R).comp (d2 m R) = 0 ∧
    (d2 m R).comp (d3 m R) = 0 ∧
    (aug m R).comp (d1 m R) = 0 :=
  ⟨d1_comp_d2 m R, d2_comp_d3 m R, aug_comp_d1 m R⟩

end StellatedTower
