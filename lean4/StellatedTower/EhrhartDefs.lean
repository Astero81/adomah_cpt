import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Nat.Choose.Basic

/-!
# StellatedTower.EhrhartDefs — Frozen Definitions for Non-Convex Stellated Simplex Ehrhart Theory

Theorem-free definitions for the all-dimension (`d ≥ 1`) Ehrhart theory of the
non-convex stellated `d`-simplex `Σ_d = T_+^(d) ∪ (-T_+^(d))`:
  * Real polytopes `T_poly d`, `negT_poly d`, `Q_poly d`, `Sigma_poly d` in `Fin (d + 1) → ℝ`.
  * Integer lattice-point sets in dilates `t • P` and their relative interiors.
  * Exact Ehrhart counting functions `L_T`, `L_Q`, `L_Sigma` and Ehrhart polynomials
    `ehrhartPoly_T`, `ehrhartPoly_Q`, `ehrhartPoly_Sigma : Polynomial ℝ`.
  * Exact `h*`-polynomials `hStar_T`, `hStar_Q`, `hStar_Sigma`, `hStar_Ray`, and
    the 1-parameter pencil `hStar_pencil d λ`.
  * Palindromic `γ`-expansion `gammaExpansion` and strict `γ`-positivity.
  * Explicit trigonometric interlacing test points `trigPoint d k`.
-/

namespace StellatedTower.Ehrhart

open scoped BigOperators

/-! ## 1. Real Polytopes in `ℝ^{d+1}` -/

/-- Canonical integer-centered `d`-simplex `T_+^(d) = {x ∈ ℝ^{d+1} : x_i ≥ 0, ∑ x_i = d + 1}`
with barycenter `(1, ..., 1) ∈ ℤ^{d+1}`. -/
def T_poly (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (d + 1 : ℝ)}

/-- Centrally inverted simplex `-T_+^(d) = 2·1 - T_+^(d) = {x ∈ ℝ^{d+1} : x_i ≤ 2, ∑ x_i = d + 1}`. -/
def negT_poly (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | (∀ i, x i ≤ 2) ∧ ∑ i, x i = (d + 1 : ℝ)}

/-- Central core intersection `Q_d = T_+^(d) ∩ (-T_+^(d)) = {x ∈ [0,2]^{d+1} : ∑ x_i = d + 1}`,
equivalently the central `r = 2` prism slice `P_{2, d+1, d+1}`. -/
def Q_poly (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  T_poly d ∩ negT_poly d

/-- Non-convex stellated `d`-simplex `Σ_d = T_+^(d) ∪ (-T_+^(d))`. -/
def Sigma_poly (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  T_poly d ∪ negT_poly d

/-- Ambient affine hyperplane `H_d = {x ∈ ℝ^{d+1} : ∑ x_i = d + 1}`. -/
def hyperplane (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {x | ∑ i, x i = (d + 1 : ℝ)}

/-! ## 2. Constructive Lattice-Point Finsets in `t`-Dilates -/

/-- Integer lattice points in `t • T_+^(d)`: `x ∈ ℕ^{d+1}` with `∑ x_i = (d + 1) t`. -/
def T_lattice (d t : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.range ((d + 1) * t + 1))).filter
    (fun x => ∑ i, x i = (d + 1) * t)

/-- Integer lattice points in `t • Q_d`: `x ∈ {0, ..., 2t}^{d+1}` with `∑ x_i = (d + 1) t`. -/
def Q_lattice (d t : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (T_lattice d t).filter (fun x => ∀ i, x i ≤ 2 * t)

/-- Relative-interior integer lattice points of `t • T_+^(d)`: `x_i ≥ 1`, `∑ x_i = (d + 1) t`. -/
def T_interior (d t : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (T_lattice d t).filter (fun x => ∀ i, 1 ≤ x i)

/-- Relative-interior integer lattice points of `t • Q_d`: `1 ≤ x_i ≤ 2t - 1`, `∑ x_i = (d + 1) t`. -/
def Q_interior (d t : ℕ) : Finset (Fin (d + 1) → ℕ) :=
  (T_lattice d t).filter (fun x => ∀ i, 1 ≤ x i ∧ x i + 1 ≤ 2 * t)

/-- Integer lattice points in `t • Σ_d` (embedded in `ℤ^{d+1}` to accommodate negative
coordinates of `t • (-T_+^(d))`). -/
def Sigma_lattice (d t : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  let B : ℤ := ((d + 1) * t : ℤ)
  (Fintype.piFinset (fun _ : Fin (d + 1) => Finset.Icc (-B) B)).filter
    (fun x => ∑ i, x i = B ∧ ((∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 2 * (t : ℤ))))

/-! ## 3. Exact Ehrhart Polynomials and `h*`-Polynomials -/

/-- Exact Ehrhart counting function of `T_+^(d)` at integer dilation `t`. -/
def L_T (d t : ℕ) : ℕ :=
  Nat.choose ((d + 1) * t + d) d

/-- Exact inclusion-exclusion Ehrhart counting function of `Q_d` at integer dilation `t` (in `ℤ`). -/
def L_Q_int (d t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (d / 2 + 1),
    ((-1 : ℤ) ^ j) * (Nat.choose (d + 1) j : ℤ) *
      if j * (2 * t + 1) ≤ (d + 1) * t then
        (Nat.choose ((d + 1) * t - j * (2 * t + 1) + d) d : ℤ)
      else 0

/-- Exact Ehrhart counting function of `Σ_d` at integer dilation `t` (in `ℤ`). -/
def L_Sigma_int (d t : ℕ) : ℤ :=
  2 * (L_T d t : ℤ) - L_Q_int d t

/-- Falling binomial polynomial `C(u + d, d) = (1/d!) ∏_{r=1}^d (u + r)` in `ℝ[X]`. -/
noncomputable def risingBinomPoly (d : ℕ) : Polynomial ℝ :=
  Polynomial.C ((Nat.factorial d : ℝ)⁻¹) *
    ∏ r ∈ Finset.range d, (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))

/-- Exact Ehrhart polynomial `L_{T_+^(d)}(t) = C((d+1)t + d, d)` in `ℝ[X]`. -/
noncomputable def ehrhartPoly_T (d : ℕ) : Polynomial ℝ :=
  (risingBinomPoly d).comp (Polynomial.C ((d + 1 : ℕ) : ℝ) * Polynomial.X)

/-- Exact Ehrhart polynomial `L_{Q_d}(t)` in `ℝ[X]` via inclusion-exclusion. -/
noncomputable def ehrhartPoly_Q (d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d / 2 + 1),
    Polynomial.C (((-1 : ℝ) ^ j) * (Nat.choose (d + 1) j : ℝ)) *
      (risingBinomPoly d).comp
        (Polynomial.C (((d + 1 - 2 * j : ℕ) : ℝ)) * Polynomial.X - Polynomial.C (j : ℝ))

/-- Exact Ehrhart polynomial `L_{Σ_d}(t) = 2 L_{T_+^(d)}(t) - L_{Q_d}(t)` in `ℝ[X]`. -/
noncomputable def ehrhartPoly_Sigma (d : ℕ) : Polynomial ℝ :=
  2 • ehrhartPoly_T d - ehrhartPoly_Q d

/-- `k`-th `h*`-coefficient extracted from a sequence `L : ℕ → ℤ` in dimension `d`:
`h*_k = ∑_{i=0}^k (-1)^{k-i} C(d + 1, k - i) L(i)`. -/
def hStarCoeff_int (d : ℕ) (L : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    ((-1 : ℤ) ^ (k - i)) * (Nat.choose (d + 1) (k - i) : ℤ) * L i

/-- `h*`-polynomial over `ℚ` built from `L : ℕ → ℤ` in dimension `d`. -/
noncomputable def hStarPoly_Q (d : ℕ) (L : ℕ → ℤ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (hStarCoeff_int d L k : ℚ) * Polynomial.X ^ k

/-- `h*`-polynomial over `ℝ` built from `L : ℕ → ℤ` in dimension `d`. -/
noncomputable def hStarPoly_R (d : ℕ) (L : ℕ → ℤ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (hStarCoeff_int d L k : ℝ) * Polynomial.X ^ k

/-- `h*`-polynomial of `T_+^(d)` over `ℝ`. -/
noncomputable def hStar_T (d : ℕ) : Polynomial ℝ :=
  hStarPoly_R d (fun t => (L_T d t : ℤ))

/-- `h*`-polynomial of `Q_d` over `ℝ`. -/
noncomputable def hStar_Q (d : ℕ) : Polynomial ℝ :=
  hStarPoly_R d (L_Q_int d)

/-- `h*`-polynomial of the non-convex stellated `d`-simplex `Σ_d` over `ℝ`. -/
noncomputable def hStar_Sigma (d : ℕ) : Polynomial ℝ :=
  hStarPoly_R d (L_Sigma_int d)

/-- `h*`-polynomial of the non-convex protruding-ray complement `R_d = T_+^(d) \ Q_d`. -/
noncomputable def hStar_Ray (d : ℕ) : Polynomial ℝ :=
  hStar_T d - hStar_Q d

/-- Reduced ray polynomial `h̃*(R_d; z)` of degree `d - 2` satisfying `h*(R_d; z) = z · h̃*(R_d; z)`. -/
noncomputable def hStar_RayReduced (d : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d - 1),
    Polynomial.C
      ((hStarCoeff_int d (fun t => (L_T d t : ℤ)) (k + 1) -
        hStarCoeff_int d (L_Q_int d) (k + 1) : ℤ) : ℝ) * Polynomial.X ^ k

/-- One-parameter pencil `h*_λ(z) = (1 - λ) h*(Q_d; z) + λ h*(T_+^(d); z)`. -/
noncomputable def hStar_pencil (d : ℕ) (lam : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 - lam) * hStar_Q d + Polynomial.C lam * hStar_T d

/-! ## 4. Palindromicity, `γ`-Expansion, Real-Rootedness, and Test Points -/

/-- A polynomial `P` is palindromic of formal degree `d`. -/
def IsPalindromic (d : ℕ) (P : Polynomial ℝ) : Prop :=
  P.natDegree ≤ d ∧ ∀ k ≤ d, P.coeff (d - k) = P.coeff k

/-- The `γ`-basis expansion `∑_{j=0}^{⌊d/2⌋} γ_j z^j (1 + z)^{d - 2j}`. -/
noncomputable def gammaExpansion (d : ℕ) (γ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d / 2 + 1),
    Polynomial.C (γ j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (d - 2 * j)

/-- A polynomial `P` is strictly `γ`-positive of degree `d`. -/
def IsStrictlyGammaPositive (d : ℕ) (P : Polynomial ℝ) : Prop :=
  ∃ γ : ℕ → ℝ, (∀ j ≤ d / 2, 0 < γ j) ∧ P = gammaExpansion d γ

/-- A polynomial `P` has `d` distinct strictly negative real roots and splits over `ℝ`. -/
def HasDistinctNegRealRoots (d : ℕ) (P : Polynomial ℝ) : Prop :=
  ∃ r : Fin d → ℝ,
    StrictMono r ∧
    (∀ i, r i < 0) ∧
    (∀ i, P.eval (r i) = 0) ∧
    P = Polynomial.C (P.coeff d) * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))

/-- A polynomial `P` of formal degree `d ≥ 2` has `d` distinct real roots with mixed
signature `(d - 2, 2, 0)`: `d - 2` distinct strictly negative real roots and a distinct
reciprocal positive pair `u ∈ (0, 1)` and `u⁻¹ ∈ (1, ∞)`, with `P.coeff d ≠ 0`. -/
def HasMixedRootSignature (d : ℕ) (P : Polynomial ℝ) : Prop :=
  P.coeff d ≠ 0 ∧
  ∃ (r : Fin (d - 2) → ℝ) (u : ℝ),
    StrictMono r ∧
    (∀ i, r i < 0) ∧
    0 < u ∧ u < 1 ∧
    (∀ i, P.eval (r i) = 0) ∧
    P.eval u = 0 ∧
    P.eval u⁻¹ = 0 ∧
    P = Polynomial.C (P.coeff d) *
      (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C u⁻¹) *
      ∏ i : Fin (d - 2), (Polynomial.X - Polynomial.C (r i))

/-- A palindromic polynomial `P` of degree `d` admits a `γ`-expansion whose top
coefficient `γ(⌊d/2⌋)` is strictly negative (and every `γ`-expansion of `P` has
strictly negative top coefficient). -/
def HasNegativeTopGamma (d : ℕ) (P : Polynomial ℝ) : Prop :=
  (∃ γ : ℕ → ℝ, P = gammaExpansion d γ ∧ γ (d / 2) < 0) ∧
  (∀ γ : ℕ → ℝ, P = gammaExpansion d γ → γ (d / 2) < 0)

/-- Explicit trigonometric ratio `r_k = sin(kπ/(d+1)) / sin((k+1)π/(d+1))`. -/
noncomputable def trigRatio (d k : ℕ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ)) /
    Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi / ((d + 1 : ℕ) : ℝ))

/-- Explicit trigonometric test point `z_k = -r_k^{d+1} ∈ [-1, 0]`. -/
noncomputable def trigPoint (d k : ℕ) : ℝ :=
  -(trigRatio d k) ^ (d + 1)

end StellatedTower.Ehrhart
