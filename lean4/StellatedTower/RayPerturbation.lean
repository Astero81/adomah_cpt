import StellatedTower.DefsV2
import StellatedTower.Lattice
import ForMathlib.PathGraphSpectrum
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-!
# StellatedTower.RayPerturbation — Theorem 6: Ray Grids & Prime-Number Pillai Law

Proves all three parts of Theorem 6:
  - `theorem6_ray_grid_decomposition_proof`: explicit graph isomorphism
    `RayNode m ≃ RayGridIndex m` identifying the horizontal Ray subgraph with
    `4 ⊔_{a=1}^{m-1} (P_a □ P_{m-a})`.
  - `theorem6_ray_spectrum_and_pillai_proof`: complete eigenvalue multiset of
    `H_ray m` via Kronecker product of orthogonal sine eigenbases of `A(P_a)`
    and `A(P_{m-a})`, plus exact Pillai GCD-sum count of zero modes:
    `Multiset.count 0 (rayGridSpectrum m) = 4 * ∑ k ∈ Icc 2 m, (Nat.gcd k (m + 2) - 1)`.
  - `theorem6_prime_lifting_iff_proof`: zero modes are completely lifted at first
    order `O(g)` if and only if `m + 2` is prime, with exactly `16` surviving
    modes at `m = 4`.
-/

namespace StellatedTower

open Matrix Polynomial ForMathlib
open scoped BigOperators

/-! ## Part 1: Explicit Bijection & Graph Isomorphism `RayNode m ≃ RayGridIndex m` -/

private lemma mem_RayFinset_prop (m : ℕ) (U V Z : ℤ) :
    (U, V, Z) ∈ RayFinset m ↔
      (U, V, Z) ∈ SFinset m ∧
      (2 * |U| + |Z| ≥ 2 * (m : ℤ) - 1 + 4 ∨ 2 * |V| + |Z| ≥ 2 * (m : ℤ) - 1 + 4) := by
  simp only [RayFinset, Finset.mem_filter, inRay, Bool.and_eq_true, decide_eq_true_eq,
    mem_SFinset_iff]
  tauto

private lemma cpt_inv_mem_RayFinset {m : ℕ} {U V Z : ℤ} :
    (-U, -V, -Z) ∈ RayFinset m ↔ (U, V, Z) ∈ RayFinset m := by
  simp only [mem_RayFinset_prop, cpt_inv_mem_SFinset, abs_neg]

/-- Matter-branch coordinate map (`(B - Z) % 4 = 0`) for a rectangular Ray grid. -/
def rayGridToCoordMatter (m : ℕ) (s_pos : Bool) (a0 i j : ℕ) : Coord :=
  let B : ℤ := 2 * (m : ℤ) - 1
  if (a0 + 1) % 2 = 1 then
    let l : ℤ := (a0 / 2 : ℕ)
    let Z : ℤ := B - 4 * l
    let V : ℤ := -2 * l + 2 * (i : ℤ)
    let Uabs : ℤ := 2 * l + 3 + 2 * (j : ℤ)
    (if s_pos then Uabs else -Uabs, V, Z)
  else
    let k : ℤ := ((a0 - 1) / 2 : ℕ)
    let Z : ℤ := 4 * k + 3 - 2 * (m : ℤ)
    let U : ℤ := -(2 * k + 1) + 2 * (i : ℤ)
    let Vabs : ℤ := 2 * k + 4 + 2 * (j : ℤ)
    (U, if s_pos then Vabs else -Vabs, Z)

/-- Forward coordinate map from `RayGridIndex m` into `ℤ × ℤ × ℤ`. -/
def rayGridToCoord (m : ℕ) (g : RayGridIndex m) : Coord :=
  let pt := rayGridToCoordMatter m g.2.1 g.2.2.1.1 g.2.2.2.1.1 g.2.2.2.2.1
  if g.1 then pt else (-pt.1, -pt.2.1, -pt.2.2)

private lemma rayGridToCoordMatter_mem_RayFinset {m : ℕ} (s_pos : Bool)
    {a0 i j : ℕ} (ha0 : a0 < m - 1) (hi : i < a0 + 1) (hj : j < m - 1 - a0) :
    rayGridToCoordMatter m s_pos a0 i j ∈ RayFinset m := by
  unfold rayGridToCoordMatter
  by_cases hpar : (a0 + 1) % 2 = 1
  · simp only [hpar, ↓reduceIte]
    rw [mem_RayFinset_prop, mem_SFinset_prop]
    cases s_pos <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs]
    · exact ⟨⟨by omega, by omega, by omega, by omega, by rw [if_pos (by omega)]; exact ⟨by omega, by omega⟩⟩, Or.inl (by omega)⟩
    · exact ⟨⟨by omega, by omega, by omega, by omega, by rw [if_pos (by omega)]; exact ⟨by omega, by omega⟩⟩, Or.inl (by omega)⟩
  · simp only [hpar, ↓reduceIte]
    rw [mem_RayFinset_prop, mem_SFinset_prop]
    cases s_pos <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs]
    · exact ⟨⟨by omega, by omega, by omega, by omega, by rw [if_pos (by omega)]; exact ⟨by omega, by omega⟩⟩, Or.inr (by omega)⟩
    · exact ⟨⟨by omega, by omega, by omega, by omega, by rw [if_pos (by omega)]; exact ⟨by omega, by omega⟩⟩, Or.inr (by omega)⟩

private lemma rayGridToCoord_mem_RayFinset {m : ℕ} (g : RayGridIndex m) :
    rayGridToCoord m g ∈ RayFinset m := by
  rcases g with ⟨p_pos, s_pos, ⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have hmat := rayGridToCoordMatter_mem_RayFinset s_pos ha0 hi hj
  unfold rayGridToCoord
  dsimp only
  cases p_pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact cpt_inv_mem_RayFinset.mpr hmat
  · simpa using hmat

private lemma rayGridToCoordMatter_Z_mod4 {m : ℕ} (s_pos : Bool) (a0 i j : ℕ) :
    ((2 * (m : ℤ) - 1) - (rayGridToCoordMatter m s_pos a0 i j).2.2) % 4 = 0 := by
  unfold rayGridToCoordMatter
  by_cases hpar : (a0 + 1) % 2 = 1 <;> simp only [hpar, ↓reduceIte] <;> omega

private lemma rayGridToCoord_Z_mod4 (m : ℕ) (g : RayGridIndex m) :
    ((2 * (m : ℤ) - 1) - (rayGridToCoord m g).2.2) % 4 = 0 ↔ g.1 = true := by
  rcases g with ⟨p_pos, s_pos, ⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have hmat := rayGridToCoordMatter_Z_mod4 (m := m) s_pos a0 i j
  unfold rayGridToCoord; dsimp only
  cases p_pos
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    omega
  · simp only [↓reduceIte, iff_true]
    exact hmat

/-- Matter-branch inverse map from `(U, V, Z) ∈ RayFinset m` with `(B - Z) % 4 = 0`
to `(s_pos, ⟨a0, (i, j)⟩)`. -/
def rayToGridMatter (m : ℕ) (U V Z : ℤ)
    (hMem : (U, V, Z) ∈ RayFinset m) (h4 : (2 * (m : ℤ) - 1 - Z) % 4 = 0) :
    Bool × Σ (a : Fin (m - 1)), Fin (a.1 + 1) × Fin (m - 1 - a.1) :=
  let B : ℤ := 2 * (m : ℤ) - 1
  have hSR := (mem_RayFinset_prop m U V Z).mp hMem
  have hS := mem_SFinset_prop.mp hSR.1
  have hR := hSR.2
  if hZpos : 0 < Z then
    let l : ℕ := ((B - Z) / 4).toNat
    let a0 : ℕ := 2 * l
    let s_pos : Bool := decide (0 < U)
    let Uabs : ℤ := if s_pos then U else -U
    let i : ℕ := ((V + 2 * (l : ℤ)) / 2).toNat
    let j : ℕ := ((Uabs - (2 * (l : ℤ) + 3)) / 2).toNat
    have hU : U % 2 ≠ 0 := hS.1
    have hV : V % 2 = 0 := hS.2.1
    have hZ : Z % 2 ≠ 0 := hS.2.2.1
    have hZb : |Z| ≤ B := hS.2.2.2.1
    have hcond : 2 * |U| ≤ B + Z ∧ 2 * |V| ≤ B - Z := by
      have hc := hS.2.2.2.2; rwa [if_pos h4] at hc
    have hrayU : 2 * |U| + Z ≥ B + 4 := by
      rw [abs_of_pos hZpos] at hR
      rcases hR with h1 | h2
      · exact h1
      · exfalso; omega
    have ha0_lt : a0 < m - 1 := by
      have h1 := hcond.1; have h2 := hcond.2
      simp only [zabs] at h1 h2 hrayU hZb; omega
    have hi_lt : i < a0 + 1 := by
      have h2 := hcond.2
      simp only [zabs] at h2 hZb; omega
    have hj_lt : j < m - 1 - a0 := by
      have h1 := hcond.1
      simp only [zabs] at h1 hrayU hZb
      by_cases hu : 0 < U
      · have hUa : Uabs = U := by simp [Uabs, s_pos, hu]
        rw [hUa] at *; omega
      · have hUa : Uabs = -U := by simp [Uabs, s_pos, hu]
        rw [hUa] at *; omega
    (s_pos, ⟨⟨a0, ha0_lt⟩, ⟨i, hi_lt⟩, ⟨j, hj_lt⟩⟩)
  else
    let k : ℕ := ((Z + 2 * (m : ℤ) - 3) / 4).toNat
    let a0 : ℕ := 2 * k + 1
    let s_pos : Bool := decide (0 < V)
    let Vabs : ℤ := if s_pos then V else -V
    let i : ℕ := ((U + (2 * (k : ℤ) + 1)) / 2).toNat
    let j : ℕ := ((Vabs - (2 * (k : ℤ) + 4)) / 2).toNat
    have hU : U % 2 ≠ 0 := hS.1
    have hV : V % 2 = 0 := hS.2.1
    have hZ : Z % 2 ≠ 0 := hS.2.2.1
    have hZb : |Z| ≤ B := hS.2.2.2.1
    have hcond : 2 * |U| ≤ B + Z ∧ 2 * |V| ≤ B - Z := by
      have hc := hS.2.2.2.2; rwa [if_pos h4] at hc
    have hZneg : Z < 0 := by omega
    have hrayV : 2 * |V| - Z ≥ B + 4 := by
      rw [abs_of_neg hZneg] at hR
      rcases hR with h1 | h2
      · exfalso; omega
      · omega
    have ha0_lt : a0 < m - 1 := by
      have h1 := hcond.1; have h2 := hcond.2
      simp only [zabs] at h1 h2 hrayV hZb; omega
    have hi_lt : i < a0 + 1 := by
      have h1 := hcond.1
      simp only [zabs] at h1 hZb; omega
    have hj_lt : j < m - 1 - a0 := by
      have h2 := hcond.2
      simp only [zabs] at h2 hrayV hZb
      by_cases hv : 0 < V
      · have hVa : Vabs = V := by simp [Vabs, s_pos, hv]
        rw [hVa] at *; omega
      · have hVa : Vabs = -V := by simp [Vabs, s_pos, hv]
        rw [hVa] at *; omega
    (s_pos, ⟨⟨a0, ha0_lt⟩, ⟨i, hi_lt⟩, ⟨j, hj_lt⟩⟩)

private lemma rayToGridMatter_left_inv {m : ℕ} {U V Z : ℤ}
    (hMem : (U, V, Z) ∈ RayFinset m) (h4 : (2 * (m : ℤ) - 1 - Z) % 4 = 0) :
    let r := rayToGridMatter m U V Z hMem h4
    rayGridToCoordMatter m r.1 r.2.1.1 r.2.2.1.1 r.2.2.2.1 = (U, V, Z) := by
  have hSR := (mem_RayFinset_prop m U V Z).mp hMem
  have hS := mem_SFinset_prop.mp hSR.1
  have hR := hSR.2
  have hUodd := hS.1; have hVev := hS.2.1; have hZodd := hS.2.2.1; have hZb := hS.2.2.2.1
  have hcond : 2 * |U| ≤ 2 * (m : ℤ) - 1 + Z ∧ 2 * |V| ≤ 2 * (m : ℤ) - 1 - Z := by
    have hc := hS.2.2.2.2; rwa [if_pos h4] at hc
  dsimp only
  unfold rayToGridMatter
  by_cases hZpos : 0 < Z
  · rw [dif_pos hZpos]
    unfold rayGridToCoordMatter
    dsimp only
    have hpar : (2 * ((2 * (m : ℤ) - 1 - Z) / 4).toNat + 1) % 2 = 1 := by omega
    rw [if_pos hpar]
    have hrayU : 2 * |U| + Z ≥ 2 * (m : ℤ) - 1 + 4 := by
      rw [abs_of_pos hZpos] at hR
      rcases hR with h | h
      · exact h
      · exfalso; omega
    by_cases hu : 0 < U
    · simp only [hu, decide_true, ↓reduceIte, Prod.mk.injEq]
      simp only [zabs] at hcond hZb hrayU; refine ⟨by omega, by omega, by omega⟩
    · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      simp only [zabs] at hcond hZb hrayU; refine ⟨by omega, by omega, by omega⟩
  · rw [dif_neg hZpos]
    unfold rayGridToCoordMatter
    dsimp only
    have hpar : ¬ (2 * ((Z + 2 * (m : ℤ) - 3) / 4).toNat + 1 + 1) % 2 = 1 := by omega
    rw [if_neg hpar]
    have hZneg : Z < 0 := by omega
    have hrayV : 2 * |V| - Z ≥ 2 * (m : ℤ) - 1 + 4 := by
      rw [abs_of_neg hZneg] at hR
      rcases hR with h | h
      · exfalso; omega
      · omega
    by_cases hv : 0 < V
    · simp only [hv, decide_true, ↓reduceIte, Prod.mk.injEq]
      simp only [zabs] at hcond hZb hrayV; refine ⟨by omega, by omega, by omega⟩
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      simp only [zabs] at hcond hZb hrayV; refine ⟨by omega, by omega, by omega⟩

private lemma sigma_fin_prod_ext {m : ℕ}
    {a₁ a₂ : Fin (m - 1)}
    {p₁ : Fin (a₁.1 + 1) × Fin (m - 1 - a₁.1)}
    {p₂ : Fin (a₂.1 + 1) × Fin (m - 1 - a₂.1)}
    (ha : a₁.1 = a₂.1) (hi : p₁.1.1 = p₂.1.1) (hj : p₁.2.1 = p₂.2.1) :
    (⟨a₁, p₁⟩ : Σ (a : Fin (m - 1)), Fin (a.1 + 1) × Fin (m - 1 - a.1)) = ⟨a₂, p₂⟩ := by
  have h : a₁ = a₂ := Fin.ext ha
  subst h
  exact congrArg (Sigma.mk a₁) (Prod.ext (Fin.ext hi) (Fin.ext hj))

private lemma rayToGridMatter_right_inv {m : ℕ} (s_pos : Bool)
    {a0 i j : ℕ} (ha0 : a0 < m - 1) (hi : i < a0 + 1) (hj : j < m - 1 - a0)
    (hMem : rayGridToCoordMatter m s_pos a0 i j ∈ RayFinset m)
    (h4 : (2 * (m : ℤ) - 1 - (rayGridToCoordMatter m s_pos a0 i j).2.2) % 4 = 0) :
    rayToGridMatter m (rayGridToCoordMatter m s_pos a0 i j).1
      (rayGridToCoordMatter m s_pos a0 i j).2.1
      (rayGridToCoordMatter m s_pos a0 i j).2.2 hMem h4 =
    (s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩) := by
  unfold rayToGridMatter
  by_cases hpar : (a0 + 1) % 2 = 1
  · have hc : rayGridToCoordMatter m s_pos a0 i j =
        (if s_pos then (2 * (a0 / 2 : ℕ) + 3 + 2 * (j : ℤ)) else -(2 * (a0 / 2 : ℕ) + 3 + 2 * (j : ℤ)),
         -2 * (a0 / 2 : ℕ) + 2 * (i : ℤ),
         2 * (m : ℤ) - 1 - 4 * (a0 / 2 : ℕ)) := by
      unfold rayGridToCoordMatter; rw [if_pos hpar]
    have hZ : 0 < (rayGridToCoordMatter m s_pos a0 i j).2.2 := by rw [hc]; dsimp only; omega
    rw [dif_pos hZ]
    have hZeq : (rayGridToCoordMatter m s_pos a0 i j).2.2 = 2 * (m : ℤ) - 1 - 4 * (a0 / 2 : ℕ) := by
      rw [hc]
    have hVeq : (rayGridToCoordMatter m s_pos a0 i j).2.1 = -2 * (a0 / 2 : ℕ) + 2 * (i : ℤ) := by
      rw [hc]
    have hUeq : (rayGridToCoordMatter m s_pos a0 i j).1 =
        if s_pos then (2 * (a0 / 2 : ℕ) + 3 + 2 * (j : ℤ)) else -(2 * (a0 / 2 : ℕ) + 3 + 2 * (j : ℤ)) := by
      rw [hc]
    have hs : decide (0 < (rayGridToCoordMatter m s_pos a0 i j).1) = s_pos := by
      rw [hUeq]; cases s_pos <;> simp [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
    refine Prod.ext hs (sigma_fin_prod_ext ?_ ?_ ?_)
    · dsimp only; rw [hZeq]; omega
    · dsimp only; rw [hZeq, hVeq]; omega
    · dsimp only; rw [hs, hZeq, hUeq]; cases s_pos <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · have hc : rayGridToCoordMatter m s_pos a0 i j =
        (-(2 * ((a0 - 1) / 2 : ℕ) + 1) + 2 * (i : ℤ),
         if s_pos then (2 * ((a0 - 1) / 2 : ℕ) + 4 + 2 * (j : ℤ)) else -(2 * ((a0 - 1) / 2 : ℕ) + 4 + 2 * (j : ℤ)),
         4 * ((a0 - 1) / 2 : ℕ) + 3 - 2 * (m : ℤ)) := by
      unfold rayGridToCoordMatter; rw [if_neg hpar]
    have hZ : ¬ 0 < (rayGridToCoordMatter m s_pos a0 i j).2.2 := by rw [hc]; dsimp only; omega
    rw [dif_neg hZ]
    have hZeq : (rayGridToCoordMatter m s_pos a0 i j).2.2 = 4 * ((a0 - 1) / 2 : ℕ) + 3 - 2 * (m : ℤ) := by
      rw [hc]
    have hUeq : (rayGridToCoordMatter m s_pos a0 i j).1 = -(2 * ((a0 - 1) / 2 : ℕ) + 1) + 2 * (i : ℤ) := by
      rw [hc]
    have hVeq : (rayGridToCoordMatter m s_pos a0 i j).2.1 =
        if s_pos then (2 * ((a0 - 1) / 2 : ℕ) + 4 + 2 * (j : ℤ)) else -(2 * ((a0 - 1) / 2 : ℕ) + 4 + 2 * (j : ℤ)) := by
      rw [hc]
    have hs : decide (0 < (rayGridToCoordMatter m s_pos a0 i j).2.1) = s_pos := by
      rw [hVeq]; cases s_pos <;> simp [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
    refine Prod.ext hs (sigma_fin_prod_ext ?_ ?_ ?_)
    · dsimp only; rw [hZeq]; omega
    · dsimp only; rw [hZeq, hUeq]; omega
    · dsimp only; rw [hs, hZeq, hVeq]; cases s_pos <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Inverse map from `RayNode m` back to `RayGridIndex m`. -/
def rayToGrid (m : ℕ) (x : RayNode m) : RayGridIndex m :=
  if h4 : (2 * (m : ℤ) - 1 - x.1.2.2) % 4 = 0 then
    (true, rayToGridMatter m x.1.1 x.1.2.1 x.1.2.2 x.2 h4)
  else
    have hZodd : x.1.2.2 % 2 ≠ 0 :=
      (mem_SFinset_prop.mp ((mem_RayFinset_prop m _ _ _).mp x.2).1).2.2.1
    (false, rayToGridMatter m (-x.1.1) (-x.1.2.1) (-x.1.2.2)
      (cpt_inv_mem_RayFinset.mpr x.2) (by omega))

/-- Constructive bijection `RayNode m ≃ RayGridIndex m`. -/
def rayGridEquiv (m : ℕ) : RayNode m ≃ RayGridIndex m where
  toFun := rayToGrid m
  invFun g := ⟨rayGridToCoord m g, rayGridToCoord_mem_RayFinset g⟩
  left_inv x := by
    apply Subtype.ext
    rcases x with ⟨⟨ux, vx, zx⟩, hx⟩
    unfold rayToGrid
    dsimp only
    by_cases h4 : (2 * (m : ℤ) - 1 - zx) % 4 = 0
    · rw [dif_pos h4]
      unfold rayGridToCoord
      simp only [↓reduceIte]
      exact rayToGridMatter_left_inv hx h4
    · rw [dif_neg h4]
      unfold rayGridToCoord
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hZodd : zx % 2 ≠ 0 :=
        (mem_SFinset_prop.mp ((mem_RayFinset_prop m _ _ _).mp hx).1).2.2.1
      have hmat := rayToGridMatter_left_inv (cpt_inv_mem_RayFinset.mpr hx) (by omega)
      dsimp only at hmat
      rw [hmat]; simp
  right_inv g := by
    rcases g with ⟨p_pos, s_pos, ⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have h4mat := rayGridToCoordMatter_Z_mod4 (m := m) s_pos a0 i j
    unfold rayToGrid
    dsimp only
    cases p_pos
    · have hnot : ¬ (2 * (m : ℤ) - 1 - (rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.2) % 4 = 0 := by
        intro h; have := (rayGridToCoord_Z_mod4 m _).mp h; simp at this
      rw [dif_neg hnot]
      refine Prod.ext rfl ?_
      have heq : (-(rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).1,
                  -(rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.1,
                  -(rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.2) =
                  rayGridToCoordMatter m s_pos a0 i j := by
        unfold rayGridToCoord; simp
      have h1 : -(rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).1 =
          (rayGridToCoordMatter m s_pos a0 i j).1 := congrArg (fun t => t.1) heq
      have h2 : -(rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.1 =
          (rayGridToCoordMatter m s_pos a0 i j).2.1 := congrArg (fun t => t.2.1) heq
      have h3 : -(rayGridToCoord m (false, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.2 =
          (rayGridToCoordMatter m s_pos a0 i j).2.2 := congrArg (fun t => t.2.2) heq
      simp_rw [h1, h2, h3]
      exact rayToGridMatter_right_inv s_pos ha0 hi hj _ _
    · have hyes : (2 * (m : ℤ) - 1 - (rayGridToCoord m (true, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.2) % 4 = 0 :=
        (rayGridToCoord_Z_mod4 m _).mpr rfl
      rw [dif_pos hyes]
      refine Prod.ext rfl ?_
      have heq : rayGridToCoord m (true, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩) =
          rayGridToCoordMatter m s_pos a0 i j := by
        unfold rayGridToCoord; simp
      have h1 : (rayGridToCoord m (true, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).1 =
          (rayGridToCoordMatter m s_pos a0 i j).1 := congrArg (fun t => t.1) heq
      have h2 : (rayGridToCoord m (true, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.1 =
          (rayGridToCoordMatter m s_pos a0 i j).2.1 := congrArg (fun t => t.2.1) heq
      have h3 : (rayGridToCoord m (true, s_pos, ⟨⟨a0, ha0⟩, ⟨i, hi⟩, ⟨j, hj⟩⟩)).2.2 =
          (rayGridToCoordMatter m s_pos a0 i j).2.2 := congrArg (fun t => t.2.2) heq
      simp_rw [h1, h2, h3]
      exact rayToGridMatter_right_inv s_pos ha0 hi hj _ _

/-- Adjacency preservation on the matter branch `rayGridToCoordMatter`. -/
private lemma rayGridToCoordMatter_adj_iff (m : ℕ)
    (sx sy : Bool) (ax ay : Fin (m - 1))
    (px : Fin (ax.1 + 1) × Fin (m - 1 - ax.1))
    (py : Fin (ay.1 + 1) × Fin (m - 1 - ay.1)) :
    let cx := rayGridToCoordMatter m sx ax.1 px.1.1 px.2.1
    let cy := rayGridToCoordMatter m sy ay.1 py.1.1 py.2.1
    (cx.2.2 = cy.2.2 ∧
      ((|cx.1 - cy.1| = 2 ∧ cx.2.1 = cy.2.1) ∨
       (cx.1 = cy.1 ∧ |cx.2.1 - cy.2.1| = 2))) ↔
    (sx = sy ∧ ∃ (h : ax = ay),
      let q := h ▸ py
      ((px.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = px.1.1) ∧ px.2.1 = q.2.1) ∨
      (px.1.1 = q.1.1 ∧ (px.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = px.2.1))) := by
  rcases ax with ⟨a1, ha1⟩; rcases ay with ⟨a2, ha2⟩
  rcases px with ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩
  rcases py with ⟨⟨i2, hi2⟩, ⟨j2, hj2⟩⟩
  dsimp only
  unfold rayGridToCoordMatter
  by_cases hp1 : (a1 + 1) % 2 = 1 <;> by_cases hp2 : (a2 + 1) % 2 = 1 <;>
    simp only [hp1, hp2, ↓reduceIte]
  · -- Both odd
    constructor
    · rintro ⟨hZ, hstep⟩
      have ha_eq : a1 = a2 := by omega
      subst ha_eq
      have hs : sx = sy := by
        cases sx <;> cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs] at hstep ⊢ <;>
          first | rfl | (exfalso; omega)
      subst hs
      refine ⟨rfl, rfl, ?_⟩
      cases sx <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs] at hstep <;> dsimp only <;> omega
    · rintro ⟨rfl, h, hstep⟩
      have ha_eq : a1 = a2 := congrArg Fin.val h
      subst ha_eq
      dsimp only at hstep
      refine ⟨rfl, ?_⟩
      cases sx <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs] <;> omega
  · -- Odd vs even: impossible because Z_odd > 0 and Z_even < 0
    constructor
    · rintro ⟨hZ, _⟩; omega
    · rintro ⟨_, h, -⟩; have : a1 = a2 := congrArg Fin.val h; omega
  · -- Even vs odd: impossible
    constructor
    · rintro ⟨hZ, _⟩; omega
    · rintro ⟨_, h, -⟩; have : a1 = a2 := congrArg Fin.val h; omega
  · -- Both even
    constructor
    · rintro ⟨hZ, hstep⟩
      have ha_eq : a1 = a2 := by omega
      subst ha_eq
      have hs : sx = sy := by
        cases sx <;> cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs] at hstep ⊢ <;>
          first | rfl | (exfalso; omega)
      subst hs
      refine ⟨rfl, rfl, ?_⟩
      cases sx <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs] at hstep <;> dsimp only <;> omega
    · rintro ⟨rfl, h, hstep⟩
      have ha_eq : a1 = a2 := congrArg Fin.val h
      subst ha_eq
      dsimp only at hstep
      refine ⟨rfl, ?_⟩
      cases sx <;> simp only [Bool.false_eq_true, ↓reduceIte, zabs] <;> omega

/-- Adjacency preservation under `rayGridToCoord`. -/
lemma rayGridToCoord_adj_iff (m : ℕ) (x y : RayGridIndex m) :
    rayHorizAdj m ⟨rayGridToCoord m x, rayGridToCoord_mem_RayFinset x⟩
      ⟨rayGridToCoord m y, rayGridToCoord_mem_RayFinset y⟩ ↔
    rayGridAdj m x y := by
  have hmodx := rayGridToCoord_Z_mod4 m x
  have hmody := rayGridToCoord_Z_mod4 m y
  rcases x with ⟨px, sx, ax, qx⟩
  rcases y with ⟨py, sy, ay, qy⟩
  unfold rayHorizAdj rayGridAdj
  dsimp only
  by_cases hp : px = py
  · subst hp
    have hneg : ∀ (c1 c2 : Coord),
        ((-c1.2.2 = -c2.2.2) ∧
          ((|(-c1.1) - (-c2.1)| = 2 ∧ -c1.2.1 = -c2.2.1) ∨
           (-c1.1 = -c2.1 ∧ |(-c1.2.1) - (-c2.2.1)| = 2))) ↔
        (c1.2.2 = c2.2.2 ∧
          ((|c1.1 - c2.1| = 2 ∧ c1.2.1 = c2.2.1) ∨
           (c1.1 = c2.1 ∧ |c1.2.1 - c2.2.1| = 2))) := by
      intro c1 c2
      have h1 : |-c1.1 - -c2.1| = |c1.1 - c2.1| := by
        rw [show -c1.1 - -c2.1 = -(c1.1 - c2.1) by ring, abs_neg]
      have h2 : |-c1.2.1 - -c2.2.1| = |c1.2.1 - c2.2.1| := by
        rw [show -c1.2.1 - -c2.2.1 = -(c1.2.1 - c2.2.1) by ring, abs_neg]
      rw [h1, h2]
      simp [neg_inj]
    cases px
    · simp only [rayGridToCoord, Bool.false_eq_true, ↓reduceIte, true_and]
      rw [hneg]
      exact rayGridToCoordMatter_adj_iff m sx sy ax ay qx qy
    · simp only [rayGridToCoord, ↓reduceIte, true_and]
      exact rayGridToCoordMatter_adj_iff m sx sy ax ay qx qy
  · constructor
    · rintro ⟨hZ, _⟩
      exfalso
      apply hp
      cases hx : px <;> cases hy : py
      · rfl
      · have h1 := hmody.mpr hy
        rw [← hZ] at h1
        have := hmodx.mp h1; simp [hx] at this
      · have h1 := hmodx.mpr hx
        rw [hZ] at h1
        have := hmody.mp h1; simp [hy] at this
      · rfl
    · rintro ⟨h, _⟩; exact (hp h).elim

theorem theorem6_ray_grid_decomposition_proof (m : ℕ) (_hm : 1 ≤ m) :
    ∃ e : RayNode m ≃ RayGridIndex m,
      ∀ a b : RayNode m, rayHorizAdj m a b ↔ rayGridAdj m (e a) (e b) := by
  refine ⟨rayGridEquiv m, fun a b => ?_⟩
  have ha : a = (rayGridEquiv m).symm (rayGridEquiv m a) := ((rayGridEquiv m).symm_apply_apply a).symm
  have hb : b = (rayGridEquiv m).symm (rayGridEquiv m b) := ((rayGridEquiv m).symm_apply_apply b).symm
  conv_lhs => rw [ha, hb]
  exact rayGridToCoord_adj_iff m (rayGridEquiv m a) (rayGridEquiv m b)

/-! ## Part 2: Kronecker Product Spectrum of `P_a □ P_b` & Complete Spectrum of `H_ray m` -/

/-- Adjacency matrix of a single rectangular grid `P_a □ P_b`. -/
def gridAdjMatrix (a b : ℕ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ :=
  Matrix.of fun p q =>
    if ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2.1 = q.2.1) ∨
       (p.1.1 = q.1.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))
    then 1 else 0

lemma gridAdjMatrix_eq_kronecker_sum (a b : ℕ) (p q : Fin a × Fin b) :
    gridAdjMatrix a b p q =
      pathAdjMatrix a p.1 q.1 * (1 : Matrix (Fin b) (Fin b) ℝ) p.2 q.2 +
      (1 : Matrix (Fin a) (Fin a) ℝ) p.1 q.1 * pathAdjMatrix b p.2 q.2 := by
  simp only [gridAdjMatrix, pathAdjMatrix, of_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases ha : p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1
  · have hnea : p.1.1 ≠ q.1.1 := by omega
    by_cases heqb : p.2.1 = q.2.1 <;> simp [ha, hnea, heqb]
  · by_cases heqa : p.1.1 = q.1.1
    · by_cases hb : p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 <;> simp [ha, heqa, hb]
    · simp [ha, heqa]

/-- Characteristic polynomial of `gridAdjMatrix a b` equals
`∏_{i, j} (X - (λ_a(i) + λ_b(j)))` via Kronecker product diagonalization. -/
lemma charpoly_gridAdjMatrix (a b : ℕ) :
    (gridAdjMatrix a b).charpoly =
      ∏ p : Fin a × Fin b,
        (Polynomial.X - Polynomial.C
          ((pathAdjMatrix_isHermitian a).eigenvalues p.1 +
           (pathAdjMatrix_isHermitian b).eigenvalues p.2)) := by
  let hA := pathAdjMatrix_isHermitian a
  let hB := pathAdjMatrix_isHermitian b
  let UA : Matrix (Fin a) (Fin a) ℝ := (hA.eigenvectorUnitary : Matrix (Fin a) (Fin a) ℝ)
  let UB : Matrix (Fin b) (Fin b) ℝ := (hB.eigenvectorUnitary : Matrix (Fin b) (Fin b) ℝ)
  have hUAt : UAᵀ * UA = 1 := by
    simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUA : UA * UAᵀ = 1 := by
    simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUBt : UBᵀ * UB = 1 := by
    simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUB : UB * UBᵀ = 1 := by
    simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hdiagA : UAᵀ * pathAdjMatrix a * UA = Matrix.diagonal hA.eigenvalues := by
    have hspec : pathAdjMatrix a = UA * Matrix.diagonal hA.eigenvalues * UAᵀ := by
      simpa [UA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.spectral_theorem
    calc UAᵀ * pathAdjMatrix a * UA
        = UAᵀ * (UA * Matrix.diagonal hA.eigenvalues * UAᵀ) * UA := by conv_lhs => rw [hspec]
      _ = (UAᵀ * UA) * Matrix.diagonal hA.eigenvalues * (UAᵀ * UA) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hA.eigenvalues := by rw [hUAt, one_mul, mul_one]
  have hdiagB : UBᵀ * pathAdjMatrix b * UB = Matrix.diagonal hB.eigenvalues := by
    have hspec : pathAdjMatrix b = UB * Matrix.diagonal hB.eigenvalues * UBᵀ := by
      simpa [UB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hB.spectral_theorem
    calc UBᵀ * pathAdjMatrix b * UB
        = UBᵀ * (UB * Matrix.diagonal hB.eigenvalues * UBᵀ) * UB := by conv_lhs => rw [hspec]
      _ = (UBᵀ * UB) * Matrix.diagonal hB.eigenvalues * (UBᵀ * UB) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hB.eigenvalues := by rw [hUBt, one_mul, mul_one]
  let U : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ :=
    Matrix.of fun p q => UA p.1 q.1 * UB p.2 q.2
  have hU_apply : ∀ p q, U p q = UA p.1 q.1 * UB p.2 q.2 := fun _ _ => rfl
  have hUU : U * Uᵀ = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hU_apply, Matrix.one_apply, Prod.mk.injEq]
    rw [Fintype.sum_prod_type]
    have hfac : ∑ x : Fin a, ∑ y : Fin b, (UA i₁ x * UB j₁ y) * (UA i₂ x * UB j₂ y) =
        (∑ x : Fin a, UA i₁ x * UA i₂ x) * (∑ y : Fin b, UB j₁ y * UB j₂ y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hfac]
    have eA : ∑ x : Fin a, UA i₁ x * UA i₂ x = (if i₁ = i₂ then 1 else 0) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hUA i₁) i₂
    have eB : ∑ y : Fin b, UB j₁ y * UB j₂ y = (if j₁ = j₂ then 1 else 0) := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hUB j₁) j₂
    rw [eA, eB]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  have hdiag : Uᵀ * gridAdjMatrix a b * U =
      Matrix.diagonal (fun p : Fin a × Fin b => hA.eigenvalues p.1 + hB.eigenvalues p.2) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    have hstep1 : ∑ r : Fin a × Fin b,
        (∑ s : Fin a × Fin b, UA s.1 i₁ * UB s.2 j₁ * gridAdjMatrix a b s r) * (UA r.1 i₂ * UB r.2 j₂) =
        (∑ r : Fin a × Fin b, ∑ s : Fin a × Fin b,
          (UA s.1 i₁ * pathAdjMatrix a s.1 r.1 * UA r.1 i₂) *
          (UB s.2 j₁ * (1 : Matrix (Fin b) (Fin b) ℝ) s.2 r.2 * UB r.2 j₂)) +
        (∑ r : Fin a × Fin b, ∑ s : Fin a × Fin b,
          (UA s.1 i₁ * (1 : Matrix (Fin a) (Fin a) ℝ) s.1 r.1 * UA r.1 i₂) *
          (UB s.2 j₁ * pathAdjMatrix b s.2 r.2 * UB r.2 j₂)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [gridAdjMatrix_eq_kronecker_sum]; ring
    rw [hstep1]
    have hfactor : ∀ (MA : Matrix (Fin a) (Fin a) ℝ) (MB : Matrix (Fin b) (Fin b) ℝ),
        ∑ r : Fin a × Fin b, ∑ s : Fin a × Fin b,
          (UA s.1 i₁ * MA s.1 r.1 * UA r.1 i₂) * (UB s.2 j₁ * MB s.2 r.2 * UB r.2 j₂) =
        (UAᵀ * MA * UA) i₁ i₂ * (UBᵀ * MB * UB) j₁ j₂ := by
      intro MA MB
      simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ r1 : Fin a, ∑ r2 : Fin b, ∑ s1 : Fin a, ∑ s2 : Fin b,
              (UA s1 i₁ * MA s1 r1 * UA r1 i₂) * (UB s2 j₁ * MB s2 r2 * UB r2 j₂)
          = ∑ r1 : Fin a, ∑ r2 : Fin b,
              (∑ s1 : Fin a, UA s1 i₁ * MA s1 r1 * UA r1 i₂) *
              (∑ s2 : Fin b, UB s2 j₁ * MB s2 r2 * UB r2 j₂) := by
            refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
            rw [Finset.sum_mul_sum]
        _ = (∑ r1 : Fin a, (∑ s1 : Fin a, UA s1 i₁ * MA s1 r1) * UA r1 i₂) *
            (∑ r2 : Fin b, (∑ s2 : Fin b, UB s2 j₁ * MB s2 r2) * UB r2 j₂) := by
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
            simp only [Finset.sum_mul]
    rw [hfactor (pathAdjMatrix a) 1, hfactor 1 (pathAdjMatrix b),
      Matrix.mul_one, Matrix.mul_one, hdiagA, hdiagB, hUAt, hUBt]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
  calc (gridAdjMatrix a b).charpoly
      = (gridAdjMatrix a b * (U * Uᵀ)).charpoly := by rw [hUU, mul_one]
    _ = ((gridAdjMatrix a b * U) * Uᵀ).charpoly := by rw [Matrix.mul_assoc]
    _ = (Uᵀ * (gridAdjMatrix a b * U)).charpoly := Matrix.charpoly_mul_comm _ Uᵀ
    _ = (Uᵀ * gridAdjMatrix a b * U).charpoly := by rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun p : Fin a × Fin b => hA.eigenvalues p.1 + hB.eigenvalues p.2)).charpoly := by
        rw [hdiag]
    _ = ∏ p : Fin a × Fin b, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 + hB.eigenvalues p.2)) :=
        Matrix.charpoly_diagonal _

private lemma multiset_product_eq_bind {α β : Type*} (s : Multiset α) (t : Multiset β) :
    s ×ˢ t = s.bind fun a => t.map fun b => (a, b) := rfl

private lemma map_add_univ_prod {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    (Finset.univ : Finset (α × β)).val.map (fun p => f p.1 + g p.2) =
      ((Finset.univ : Finset α).val.map f).bind
        (fun x => ((Finset.univ : Finset β).val.map g).map (fun y => x + y)) := by
  rw [← Finset.univ_product_univ, Finset.product_val, multiset_product_eq_bind,
      Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun i _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  rfl

private lemma rectGridSpectrum_eq_bind (a b : ℕ) :
    (pathSpectrum a).bind (fun x => (pathSpectrum b).map (fun y => x + y)) =
      rectGridSpectrum a b := by
  unfold pathSpectrum rectGridSpectrum
  have hIcc : ∀ k : ℕ, (Finset.Icc 1 k).val = (Finset.range k).val.map (fun j => j + 1) := by
    intro k
    have hset : Finset.Icc 1 k = (Finset.range k).image (fun j => j + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨t - 1, by omega, by omega⟩, fun ⟨j, hj, h⟩ => by omega⟩
    rw [hset, Finset.image_val_of_injOn (fun x _ y _ h => by omega)]
  have harg : ∀ k n : ℕ,
      (((k + 1 : ℕ) : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)) =
        Real.pi * ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) := by
    intro k n; push_cast; ring
  rw [Finset.product_val, multiset_product_eq_bind, Multiset.map_bind, hIcc a, hIcc b,
      Multiset.bind_map, Multiset.bind_map]
  apply congrArg (Multiset.bind (Finset.range a).val)
  funext i
  rw [Multiset.map_map, Multiset.map_map, Multiset.map_map]
  apply congrArg (fun f => Multiset.map f (Finset.range b).val)
  funext j
  dsimp only [Function.comp_def]
  rw [harg i a, harg j b]

/-- Roots of `(gridAdjMatrix a b).charpoly` equal `rectGridSpectrum a b`. -/
lemma roots_charpoly_gridAdjMatrix (a b : ℕ) :
    (gridAdjMatrix a b).charpoly.roots = rectGridSpectrum a b := by
  rw [charpoly_gridAdjMatrix,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [map_add_univ_prod, eigenvalues_pathAdjMatrix a, eigenvalues_pathAdjMatrix b,
      rectGridSpectrum_eq_bind]

/-- Block-diagonal grid matrix on `RayGridIndex m`. -/
def blockRayGridMatrix (m : ℕ) : Matrix (RayGridIndex m) (RayGridIndex m) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
       ∃ (h : x.2.2.1 = y.2.2.1),
         let p := x.2.2.2; let q := h ▸ y.2.2.2
         ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2.1 = q.2.1) ∨
         (p.1.1 = q.1.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))
    then 1 else 0

lemma H_ray_isHermitian (m : ℕ) : (H_ray m).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, H_ray]
  have hiff : rayHorizAdj m b a ↔ rayHorizAdj m a b := by
    unfold rayHorizAdj
    rw [abs_sub_comm b.1.1 a.1.1, abs_sub_comm b.1.2.1 a.1.2.1]
    tauto
  simp only [hiff]

lemma reindex_H_ray_eq_block (m : ℕ) :
    Matrix.reindex (rayGridEquiv m) (rayGridEquiv m) (H_ray m) = blockRayGridMatrix m := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, H_ray, blockRayGridMatrix, of_apply]
  have hiff := rayGridToCoord_adj_iff m x y
  unfold rayGridAdj at hiff
  dsimp only [rayGridEquiv, Equiv.coe_fn_symm_mk]
  simp only [hiff]

lemma charpoly_blockRayGridMatrix (m : ℕ) :
    (blockRayGridMatrix m).charpoly =
      ∏ k : Bool × Bool × Fin (m - 1),
        (gridAdjMatrix (k.2.2.1 + 1) (m - 1 - k.2.2.1)).charpoly := by
  let I := Bool × Bool × Fin (m - 1)
  let eI : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let b : RayGridIndex m → Fin (Fintype.card I) := fun x => eI (x.1, x.2.1, x.2.2.1)
  have hbt : (blockRayGridMatrix m).BlockTriangular b := by
    intro x y hlt
    simp only [blockRayGridMatrix, of_apply]
    have hne : ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1) := by
      rintro ⟨h1, h2, h3⟩
      apply ne_of_lt hlt
      simp only [b, h1, h2, h3]
    have hneg : ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
        ∃ (h : x.2.2.1 = y.2.2.1),
          let p := x.2.2.2; let q := h ▸ y.2.2.2
          ((p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1) ∧ p.2.1 = q.2.1) ∨
          (p.1.1 = q.1.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1))) := by
      rintro ⟨h1, h2, h3, _⟩; exact hne ⟨h1, h2, h3⟩
    simp only [hneg, ↓reduceIte]
  rw [hbt.charpoly_eq]
  have himg : Finset.image b Finset.univ = Finset.univ := by
    ext idx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    rcases hidx : eI.symm idx with ⟨p, s, a⟩
    have hpos : 0 < m - 1 - a.1 := by omega
    refine ⟨(p, s, ⟨a, ⟨0, Nat.succ_pos _⟩, ⟨0, hpos⟩⟩), ?_⟩
    simp [b, ← hidx]
  rw [himg]
  rw [← Fintype.prod_equiv eI _ (fun k => ((blockRayGridMatrix m).toSquareBlock b k).charpoly) (fun _ => rfl)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases k with ⟨p0, s0, a0⟩
  let eBlk : { x : RayGridIndex m // b x = eI (p0, s0, a0) } ≃ Fin (a0.1 + 1) × Fin (m - 1 - a0.1) :=
    { toFun := fun ⟨⟨p, s, ⟨a, pq⟩⟩, h⟩ =>
        have hEq : (p, s, a) = (p0, s0, a0) := eI.injective h
        have ha : a = a0 := congrArg (fun t => t.2.2) hEq
        ha ▸ pq
      invFun := fun pq => ⟨(p0, s0, ⟨a0, pq⟩), rfl⟩
      left_inv := fun ⟨⟨p, s, ⟨a, pq⟩⟩, h⟩ => by
        have hEq : (p, s, a) = (p0, s0, a0) := eI.injective h
        rcases Prod.mk.inj hEq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        rfl
      right_inv := fun pq => rfl }
  rw [← Matrix.charpoly_reindex eBlk]
  congr 1
  ext t s
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    blockRayGridMatrix, gridAdjMatrix, of_apply, eBlk, Equiv.coe_fn_symm_mk]
  simp

lemma eigenvalues_H_ray (m : ℕ) :
    Finset.univ.val.map (H_ray_isHermitian m).eigenvalues = rayGridSpectrum m := by
  have hroots := (H_ray_isHermitian m).roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
  rw [← hroots,
      ← Matrix.charpoly_reindex (rayGridEquiv m), reindex_H_ray_eq_block,
      charpoly_blockRayGridMatrix]
  have hprod_ne : ∀ k : Bool × Bool × Fin (m - 1),
      (gridAdjMatrix (k.2.2.1 + 1) (m - 1 - k.2.2.1)).charpoly ≠ 0 :=
    fun k => (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ => hprod_ne k)]
  simp_rw [roots_charpoly_gridAdjMatrix]
  have hbool : (Finset.univ : Finset (Bool × Bool × Fin (m - 1))).val.bind
      (fun k => rectGridSpectrum (k.2.2.1 + 1) (m - 1 - k.2.2.1)) =
      (Finset.univ : Finset (Fin (m - 1))).val.bind
        (fun a => 4 • rectGridSpectrum (a.1 + 1) (m - 1 - a.1)) := by
    have huniv : (Finset.univ : Finset (Bool × Bool × Fin (m - 1))) =
        (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin (m - 1)))) := by
      ext ⟨p, s, a⟩; cases p <;> cases s <;> simp
    rw [huniv, Finset.product_val, Finset.product_val, multiset_product_eq_bind, multiset_product_eq_bind]
    simp only [Multiset.bind_assoc, Multiset.bind_map]
    have hB : (Finset.univ : Finset Bool).val = true ::ₘ false ::ₘ 0 := by decide
    rw [hB]
    simp only [Multiset.cons_bind, Multiset.zero_bind, add_zero]
    have hbind4 : ∀ (s : Multiset (Fin (m - 1))) (g : Fin (m - 1) → Multiset ℝ),
        (s.bind g + s.bind g) + (s.bind g + s.bind g) = s.bind (fun a => 4 • g a) := by
      intro s g
      induction s using Multiset.induction with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.cons_bind, ← ih]
        rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
        abel
    exact hbind4 _ _
  rw [hbool]
  unfold rayGridSpectrum
  have hIcc : (Finset.Icc 1 (m - 1)).val = (Finset.univ : Finset (Fin (m - 1))).val.map (fun a => a.1 + 1) := by
    have hset : Finset.Icc 1 (m - 1) = (Finset.univ : Finset (Fin (m - 1))).image (fun a => a.1 + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨t - 1, by omega⟩, by dsimp only; omega⟩, fun ⟨a, ha⟩ => by omega⟩
    rw [hset, Finset.image_val_of_injOn (fun x _ y _ h => Fin.ext (by omega))]
  rw [hIcc, Multiset.bind_map]
  refine Multiset.bind_congr fun a _ => ?_
  have hsub : m - (a.1 + 1) = m - 1 - a.1 := by omega
  rw [hsub]

/-! ## Part 3: Exact Pillai GCD-Sum Zero-Mode Count & Prime-Number Lifting Theorem -/

/-- Trigonometric zero criterion on `P_a □ P_b`:
`2 cos(π i / (a+1)) + 2 cos(π j / (b+1)) = 0 ↔ i * (b+1) + j * (a+1) = (a+1) * (b+1)`. -/
private lemma cos_add_cos_eq_zero_iff {a b i j : ℕ}
    (hi1 : 1 ≤ i) (hia : i ≤ a) (hj1 : 1 ≤ j) (hjb : j ≤ b) :
    2 * Real.cos (Real.pi * (i : ℝ) / ((a : ℝ) + 1)) +
      2 * Real.cos (Real.pi * (j : ℝ) / ((b : ℝ) + 1)) = 0 ↔
    i * (b + 1) + j * (a + 1) = (a + 1) * (b + 1) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  set θ : ℝ := Real.pi * (i : ℝ) / ((a : ℝ) + 1)
  set φ : ℝ := Real.pi * (j : ℝ) / ((b : ℝ) + 1)
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ ha_pos]
    have : (i : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast (show i ≤ a + 1 by omega)
    nlinarith [Real.pi_pos]
  have hφ_mem : Real.pi - φ ∈ Set.Icc 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · have : φ ≤ Real.pi := by
        rw [div_le_iff₀ hb_pos]
        have : (j : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast (show j ≤ b + 1 by omega)
        nlinarith [Real.pi_pos]
      linarith
    · have : 0 ≤ φ := by positivity
      linarith
  have hcos_iff : 2 * Real.cos θ + 2 * Real.cos φ = 0 ↔ θ = Real.pi - φ := by
    constructor
    · intro h
      have h1 : Real.cos θ = Real.cos (Real.pi - φ) := by
        rw [Real.cos_pi_sub]; linarith
      exact Real.strictAntiOn_cos.injOn hθ_mem hφ_mem h1
    · intro h
      rw [h, Real.cos_pi_sub]; ring
  rw [hcos_iff]
  constructor
  · intro h
    have hsum : θ + φ = Real.pi := by linarith
    have hmul : ((i * (b + 1) + j * (a + 1) : ℕ) : ℝ) * Real.pi =
        (((a + 1) * (b + 1) : ℕ) : ℝ) * Real.pi := by
      push_cast
      have h1 : (θ + φ) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) = Real.pi * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
        rw [hsum]
      dsimp [θ, φ] at h1
      field_simp at h1
      linear_combination Real.pi * h1
    have hnat : ((i * (b + 1) + j * (a + 1) : ℕ) : ℝ) = (((a + 1) * (b + 1) : ℕ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt Real.pi_pos) hmul
    exact_mod_cast hnat
  · intro h
    have hR : ((i : ℝ) * ((b : ℝ) + 1) + (j : ℝ) * ((a : ℝ) + 1)) = ((a : ℝ) + 1) * ((b : ℝ) + 1) := by
      exact_mod_cast h
    dsimp [θ, φ]
    have hsum : Real.pi * (i : ℝ) / ((a : ℝ) + 1) + Real.pi * (j : ℝ) / ((b : ℝ) + 1) = Real.pi := by
      field_simp
      nlinarith [Real.pi_pos]
    linarith

/-- Exact zero-mode count of a single rectangular grid `P_a □ P_b`:
`Multiset.count 0 (rectGridSpectrum a b) = Nat.gcd (a + 1) (b + 1) - 1`. -/
lemma count_zero_rectGridSpectrum (a b : ℕ) :
    Multiset.count (0 : ℝ) (rectGridSpectrum a b) = Nat.gcd (a + 1) (b + 1) - 1 := by
  unfold rectGridSpectrum
  rw [Multiset.count_map]
  set g := Nat.gcd (a + 1) (b + 1) with hg
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (b + 1) (Nat.succ_pos a)
  set A := (a + 1) / g
  set B := (b + 1) / g
  have hA : g * A = a + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (a + 1) (b + 1))
  have hB : g * B = b + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + 1) (b + 1))
  have hcop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hA; omega
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hB; omega
  have hcard : (((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)).filter fun p : ℕ × ℕ =>
      0 = 2 * Real.cos (Real.pi * (p.1 : ℝ) / ((a : ℝ) + 1)) +
          2 * Real.cos (Real.pi * (p.2 : ℝ) / ((b : ℝ) + 1))).card = g - 1 := by
    have hfilt : ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)).filter (fun p : ℕ × ℕ =>
        0 = 2 * Real.cos (Real.pi * (p.1 : ℝ) / ((a : ℝ) + 1)) +
            2 * Real.cos (Real.pi * (p.2 : ℝ) / ((b : ℝ) + 1))) =
        ((Finset.Icc 1 a) ×ˢ (Finset.Icc 1 b)).filter (fun p : ℕ × ℕ =>
          p.1 * (b + 1) + p.2 * (a + 1) = (a + 1) * (b + 1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hi1, hia⟩, ⟨hj1, hjb⟩⟩, h0⟩
        exact ⟨⟨⟨hi1, hia⟩, ⟨hj1, hjb⟩⟩, (cos_add_cos_eq_zero_iff hi1 hia hj1 hjb).mp h0.symm⟩
      · rintro ⟨⟨⟨hi1, hia⟩, ⟨hj1, hjb⟩⟩, heq⟩
        exact ⟨⟨⟨hi1, hia⟩, ⟨hj1, hjb⟩⟩, ((cos_add_cos_eq_zero_iff hi1 hia hj1 hjb).mpr heq).symm⟩
    rw [hfilt]
    have hIcc_card : (Finset.Icc 1 (g - 1)).card = g - 1 := by
      rw [Nat.card_Icc]; omega
    rw [← hIcc_card]
    symm
    refine Finset.card_nbij (fun t => (t * A, (g - t) * B)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product] at ht ⊢
      have ht1 : 1 ≤ t * A := Nat.mul_pos (by omega) hA_pos
      have hta : t * A ≤ a := by
        have h1 : (t + 1) * A ≤ g * A := Nat.mul_le_mul_right A (by omega)
        rw [add_mul, one_mul, hA] at h1; omega
      have hgt1 : 1 ≤ (g - t) * B := Nat.mul_pos (by omega) hB_pos
      have hgtb : (g - t) * B ≤ b := by
        have h1 : (g - t + 1) * B ≤ g * B := Nat.mul_le_mul_right B (by omega)
        rw [add_mul, one_mul, hB] at h1; omega
      refine ⟨⟨⟨ht1, hta⟩, ⟨hgt1, hgtb⟩⟩, ?_⟩
      calc t * A * (b + 1) + (g - t) * B * (a + 1)
          = t * A * (g * B) + (g - t) * B * (g * A) := by rw [hA, hB]
        _ = (t + (g - t)) * (g * A * B) := by ring
        _ = g * (g * A * B) := by rw [Nat.add_sub_of_le (by omega)]
        _ = (g * A) * (g * B) := by ring
        _ = (a + 1) * (b + 1) := by rw [hA, hB]
    · intro t1 _ t2 _ h
      have h1 : t1 * A = t2 * A := congrArg Prod.fst h
      exact Nat.eq_of_mul_eq_mul_right hA_pos h1
    · intro ⟨i, j⟩ hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij
      rcases hij with ⟨⟨⟨hi1, hia⟩, ⟨hj1, hjb⟩⟩, heq⟩
      have heq' : i * B + j * A = g * A * B := by
        have hmul : g * (i * B + j * A) = g * (g * A * B) := by
          calc g * (i * B + j * A) = i * (g * B) + j * (g * A) := by ring
            _ = i * (b + 1) + j * (a + 1) := by rw [hA, hB]
            _ = (a + 1) * (b + 1) := heq
            _ = (g * A) * (g * B) := by rw [hA, hB]
            _ = g * (g * A * B) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
      have hAdvd : A ∣ i * B := ⟨g * B - j, by
        have : j * A ≤ g * A * B := by omega
        have : i * B = g * A * B - j * A := by omega
        rw [this]
        have h1 : g * A * B = A * (g * B) := by ring
        have h2 : j * A = A * j := by ring
        rw [h1, h2, ← Nat.mul_sub]⟩
      have hAdvd_i : A ∣ i := hcop.dvd_of_dvd_mul_right hAdvd
      rcases hAdvd_i with ⟨t, rfl⟩
      have ht1 : 1 ≤ t := by nlinarith
      have htg : t ≤ g - 1 := by
        have : A * t < g * A := by omega
        have : t < g := by nlinarith
        omega
      refine ⟨t, by simp only [Finset.mem_coe, Finset.mem_Icc]; exact ⟨ht1, htg⟩, ?_⟩
      ext
      · dsimp only; ring
      · dsimp only
        have : j * A = (g - t) * B * A := by
          have : A * t * B + j * A = g * A * B := heq'
          have hsub : (g - t) * B * A + t * B * A = g * A * B := by
            calc (g - t) * B * A + t * B * A = ((g - t) + t) * (B * A) := by ring
              _ = g * (B * A) := by rw [Nat.sub_add_cancel (by omega)]
              _ = g * A * B := by ring
          nlinarith
        exact (Nat.eq_of_mul_eq_mul_right hA_pos this).symm
  simpa only [Finset.card_def, Finset.filter_val] using hcard

theorem count_zero_rayGridSpectrum (m : ℕ) :
    Multiset.count (0 : ℝ) (rayGridSpectrum m) =
      4 * ∑ k ∈ Finset.Icc 2 m, (Nat.gcd k (m + 2) - 1) := by
  unfold rayGridSpectrum
  rw [Multiset.count_bind]
  simp only [Multiset.count_nsmul, count_zero_rectGridSpectrum]
  change ∑ a ∈ Finset.Icc 1 (m - 1), 4 * (Nat.gcd (a + 1) (m - a + 1) - 1) =
    4 * ∑ k ∈ Finset.Icc 2 m, (Nat.gcd k (m + 2) - 1)
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij (fun a => a + 1) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨k - 1, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
  · intro a ha
    rw [Finset.mem_Icc] at ha
    have hsum : (a + 1) + (m - a + 1) = m + 2 := by omega
    rw [← hsum, Nat.gcd_self_add_right]

theorem theorem6_ray_spectrum_and_pillai_proof (m : ℕ) (_hm : 1 ≤ m) :
    ∃ (hH : (H_ray m).IsHermitian),
      Finset.univ.val.map hH.eigenvalues = rayGridSpectrum m ∧
      Multiset.count (0 : ℝ) (rayGridSpectrum m) =
        4 * ∑ k ∈ Finset.Icc 2 m, (Nat.gcd k (m + 2) - 1) :=
  ⟨H_ray_isHermitian m, eigenvalues_H_ray m, count_zero_rayGridSpectrum m⟩

theorem theorem6_prime_lifting_iff_proof (m : ℕ) (hm : 1 ≤ m) :
    (Multiset.count (0 : ℝ) (rayGridSpectrum m) = 0 ↔ Nat.Prime (m + 2)) ∧
    Multiset.count (0 : ℝ) (rayGridSpectrum 4) = 16 := by
  have h4 : Multiset.count (0 : ℝ) (rayGridSpectrum 4) = 16 := by
    rw [count_zero_rayGridSpectrum]; decide
  refine ⟨?_, h4⟩
  rw [count_zero_rayGridSpectrum]
  constructor
  · intro h0
    have hsum0 : ∑ k ∈ Finset.Icc 2 m, (Nat.gcd k (m + 2) - 1) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hsum0
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hlt hd => ?_⟩
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have hd0 : d ≠ 0 := by
        intro h; rw [h] at hd; exact absurd (zero_dvd_iff.mp hd) (by omega)
      by_cases hdm : d ≤ m
      · have hmem : d ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, hdm⟩
        have hgcd : Nat.gcd d (m + 2) - 1 = 0 := hsum0 d hmem
        have hgd : Nat.gcd d (m + 2) = d := Nat.gcd_eq_left hd
        omega
      · have hdm1 : d = m + 1 := by omega
        subst hdm1
        rcases hd with ⟨q, hq⟩
        have hq1 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
        have hq2 : q ≠ 1 := by intro h; rw [h, mul_one] at hq; omega
        have : 2 ≤ q := by omega
        nlinarith
  · intro hp
    suffices hsum0 : ∑ k ∈ Finset.Icc 2 m, (Nat.gcd k (m + 2) - 1) = 0 by omega
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hcop : Nat.Coprime (m + 2) k := hp.coprime_iff_not_dvd.mpr (by
      intro hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega)
    rw [Nat.coprime_comm] at hcop
    rw [hcop.gcd_eq_one]
    rfl

end StellatedTower
