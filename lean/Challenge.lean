module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.LinearAlgebra.Matrix.Permanent

@[expose] public section
/- Shared rational functions for the profile identity. -/

namespace CoverMass
set_option autoImplicit false

/-- One factorial ratio in the coefficient. -/
def factor (n d : ℕ) : ℚ := ((n-d).factorial : ℚ) / d.factorial

variable {I : Type*} [Fintype I]

/-- The coefficient for an arbitrary finite set of entries. -/
def coeff (k n : ℕ) (d : I → ℕ) : ℚ :=
  (n.factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2) * ∏ i, factor n (d i)

end CoverMass

/- The two problem definitions below adapt @caprest's statement for mo-198423
   at lefttosolve2/open-math-agents, commit 7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6.
   Changes include the namespace, documentation and local use of Classical.
   See UPSTREAM-NOTICE.txt and the repository NOTICE. -/
namespace Margin
open Finset
set_option autoImplicit false

/-- Every row and every column has the same prescribed sum. -/
def hasMargins {k : ℕ} (m : ℕ) (A : Fin k → Fin k → ℕ) : Prop :=
  (∀ i, (∑ j, A i j) = m) ∧ ∀ j, (∑ i, A i j) = m

/-- Matrices dominated by B with the given common margin. -/
noncomputable def lowerMatrices {k : ℕ} (m : ℕ) (B : Fin k → Fin k → ℕ) :
    Finset (Fin k → Fin k → Fin (m + 1)) :=
  open scoped Classical in
    Finset.univ.filter fun A =>
      hasMargins m (fun i j => (A i j).val) ∧ ∀ i j, (A i j).val ≤ B i j

variable {k m n : ℕ}

/-- The entries of a bounded matrix, regarded as natural numbers. -/
def entries (A : Fin k → Fin k → Fin (m+1)) : Fin k → Fin k → ℕ :=
  fun i j => (A i j).val

/-- One summand in the unnormalized question. -/
def weight (m n : ℕ) (B : Fin k → Fin k → ℕ) (A : Fin k → Fin k → Fin (m+1)) : ℚ :=
  ∏ i, ∏ j, ((B i j).choose (A i j).val : ℚ) / ((n-B i j).choose (m-(A i j).val) : ℚ)

/-- The sum on the right of the catalogue's lower bound. -/
noncomputable def total (m n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  ∑ A ∈ lowerMatrices m B, weight m n B A

/-- The coefficient c(B) of (1.3), indexing entries by pairs. -/
def coeff (n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  CoverMass.coeff k n (fun ij : Fin k × Fin k => B ij.1 ij.2)

/-- The coefficient convolution for a split at m. -/
noncomputable def convolution (m n : ℕ) (B : Fin k → Fin k → ℕ) : ℚ :=
  ∑ A ∈ lowerMatrices m B, coeff m (entries A) *
    coeff (n-m) (fun i j => B i j - (A i j).val)

/-- All matrices with the specified margins, each encoded once. -/
noncomputable def matrices (k n : ℕ) : Finset (Fin k → Fin k → Fin (n+1)) :=
  lowerMatrices n (fun _ _ => n)

/-- The monomial of the given exponent matrix at X. -/
noncomputable def monomial (X : Fin k → Fin k → ℝ) (B : Fin k → Fin k → ℕ) : ℝ :=
  ∏ i, ∏ j, X i j ^ B i j

/-- Evaluate the finite polynomial of (1.3). -/
noncomputable def evaluate (n : ℕ) (X : Fin k → Fin k → ℝ) : ℝ :=
  ∑ B ∈ matrices k n, (coeff n (entries B) : ℝ) * monomial X (entries B)

/-- Entry at (i,j) in n times the permutation matrix of p. -/
def scaled (p : Equiv.Perm (Fin k)) (n : ℕ) (i j : Fin k) : ℕ :=
  if j = p i then n else 0

/-- A permutation is supported when all its chosen entries are nonzero. -/
def supports (X : Fin k → Fin k → ℝ) (p : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, X i (p i) ≠ 0

/-- A coefficient inequality on the support with its equality criterion. -/
def sharp (m n : ℕ) (X : Fin k → Fin k → ℝ) : Prop :=
  ∀ B : Fin k → Fin k → ℕ, hasMargins n B → monomial X B ≠ 0 →
    coeff n B ≤ convolution m n B ∧
      (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n)

/-- The degree-n root, used only at positive n in the limit and tail statements. -/
noncomputable def degreeRoot (X : Fin k → Fin k → ℝ) (n : ℕ) : ℝ :=
  evaluate n X ^ (n : ℝ)⁻¹

end Margin

/- Statement comparison only. This file is compiled separately from Solution.
   It contains no proof relied upon by any other local module. -/
set_option autoImplicit false

namespace MatchingSlot

theorem contract (p q A B C D L : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) (h : A * D ≤ B * C)
    (bound : ∀ x y : ℝ, 0 < x → 0 < y →
      L * (x ^ p * y ^ q) ≤ A + B*x + C*y + D*x*y) :
    L ≤ B/p + C/q := by sorry

end MatchingSlot

namespace ForestCharge
open Finset

theorem component {I : Type*} (s : Finset I) (x : I → ℝ) (a b : ℕ)
    (ha : 0 < a) (hc : s.card ≤ a*b)
    (hs : ∑ i ∈ s, x i ≤ (a : ℝ)) (ht : ∑ i ∈ s, x i ≤ (b : ℝ)) :
    ∑ i ∈ s, (2*x i - (x i)^2) ≤ (a : ℝ)+b-1 := by sorry

theorem residual (w selected x : ℕ → ℝ) (hw : Antitone w) (n : ℕ)
    (hw₀ : 0 ≤ w n) (hp : ∀ t ≤ n,
      (∑ i ∈ range t, (2*x i - (x i)^2)) ≤ ∑ i ∈ range t, selected i) :
    (∑ i ∈ range n, w i*(1-selected i)) ≤
      ∑ i ∈ range n, w i*(1-x i)^2 := by sorry

theorem four_rows (L u : ℝ) (A B : Fin 4 → ℝ)
    (h : ∀ r, L ≤ u + A r + ((∑ i, B i)-B r)) :
    4*L ≤ ∑ i, (u + A i + 3*B i) := by sorry

theorem curvature (r m t l : ℝ) (hm : r ≤ m) (ht : 0 < t) (hl : l ≤ 7/10) :
    0 < -3*r + (15-18*l)*t + m^2 / t := by sorry

end ForestCharge

namespace CoverMass
open Finset
variable {I : Type*} [Fintype I]

theorem profile (k m n : ℕ) (a b : I → ℕ) (hm : m ≤ n)
    (hab : ∀ i, a i ≤ b i) (hma : ∀ i, a i ≤ m)
    (h : ∀ i, m-a i ≤ n-b i) :
    coeff k m a * coeff k (n-m) (fun i => b i-a i) / coeff k n b =
      (n.choose m : ℚ) ^ ((k : ℤ)^2-2*(k : ℤ)) *
        ∏ i, ( (b i).choose (a i) : ℚ) / ((n-b i).choose (m-a i) : ℚ) := by sorry

end CoverMass

namespace TailLimit
open Filter Set Topology

theorem log_limit (P : ℕ → ℝ) (L : ℕ) (hL : 0 < L) (h : ℝ) (hh : 0 < h)
    (lo : ∀ n : ℕ, L ≤ n → h^n ≤ P n)
    (hi : ∀ i j, L ≤ i → L ≤ j → P (i+j) ≤ P i * P j) :
    Tendsto (fun n : ℕ => Real.log (P n) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => Real.log (P n) / n) '' Ici L))) := by sorry

end TailLimit

namespace Margin
open Finset
set_option autoImplicit false

variable {k m n l : ℕ}
variable {B : Fin k → Fin k → ℕ} {X : Fin k → Fin k → ℝ}

theorem positiveDenom (hm : m ≤ n) (h : hasMargins n B) {A : Fin k → Fin k → Fin (m+1)}
    (ha : A ∈ lowerMatrices m B) (i j : Fin k) :
    0 < (n - B i j).choose (m - (A i j).val) := by sorry

theorem symmetric (hm : m ≤ n) (hb : hasMargins n B) :
    total m n B = total (n-m) n B := by sorry

theorem profileSum (hm : m ≤ n) (h : hasMargins n B) :
    convolution m n B / coeff n B =
      (n.choose m : ℚ) ^ ((k : ℤ)^2 - 2*(k : ℤ)) * total m n B := by sorry

theorem comparison (hm : m ≤ n) (h : hasMargins n B) :
    (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total m n B ↔
    coeff n B ≤ convolution m n B := by sorry

theorem unique_matrix (A : Fin k → Fin k → ℕ) (ha : hasMargins m A) (hab : ∀ i j, A i j ≤ B i j) :
    ∃! U : Fin k → Fin k → Fin (m+1), U ∈ lowerMatrices m B ∧ entries U = A := by sorry

theorem expansion (m l : ℕ) (X : Fin k → Fin k → ℝ) :
    evaluate m X * evaluate l X =
    ∑ B ∈ matrices k (m+l), (convolution m (m+l) (entries B) : ℝ) *
      monomial X (entries B) := by sorry

theorem pointwise (m l : ℕ) (X : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ X i j)
    (h : ∀ B : Fin k → Fin k → ℕ, hasMargins (m+l) B → monomial X B ≠ 0 →
      ((m+l).choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total m (m+l) B) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X := by sorry

theorem perm_equality (p : Equiv.Perm (Fin k)) (hm : m ≤ n) :
    total m n (scaled p n) = (n.choose m : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) := by sorry

theorem totalTwo (hm : m ≤ n) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    total m n C = (min (min m (n-m)) (min (C 0 0) (n-C 0 0)) : ℕ) + (1 : ℚ) := by sorry

theorem orderTwo (hp : 0 < m) (hm : m < n) {C : Fin 2 → Fin 2 → ℕ} (hc : hasMargins n C) :
    1 ≤ total m n C ∧ (total m n C = 1 ↔ C 0 0 = 0 ∨ C 0 0 = n) := by sorry

theorem smallOrders : ∀ k M N : ℕ, 0 < k → k ≤ 2 → 0 < M → M < N →
    ∀ B : Fin k → Fin k → ℕ, hasMargins N B →
    (N.choose M : ℚ) ^ (2 * (k : ℤ) - (k : ℤ) ^ 2) ≤
      ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
        ((B i j).choose (A i j).val : ℚ) / ((N - B i j).choose (M - (A i j).val) : ℚ) := by sorry

theorem numericalSmall (hk : 0 < k) (hb : k ≤ 2) (hp : 0 < m) (hl : 0 < l)
    (X : Fin k → Fin k → ℝ) (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X := by sorry

theorem decompose (hb : hasMargins n B) :
    ∃ P : Fin n → Equiv.Perm (Fin k),
      (∀ t i, 0 < B i (P t i)) ∧ ∀ i j, B i j = ∑ t, scaled (P t) 1 i j := by sorry

theorem zero_eval (hn : 0 < n) (h : ¬∃ p, supports X p) : evaluate n X = 0 := by sorry

theorem evaluated_sharp (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (h : sharp m (m+l) X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
      (evaluate (m+l) X = evaluate m X * evaluate l X ↔
        ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem sharpSmall (hk : 0 < k) (hk' : k ≤ 2) (hp : 0 < m) (hm : m < n)
    (X : Fin k → Fin k → ℝ) : sharp m n X := by sorry

theorem evaluated_small (hk : 0 < k) (hk' : k ≤ 2) (hm : 0 < m) (hl : 0 < l)
    (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
      (evaluate (m+l) X = evaluate m X * evaluate l X ↔
        ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem scaled_coeff (p : Equiv.Perm (Fin k)) (n : ℕ) : coeff n (scaled p n) = 1 := by sorry

theorem matching_bound (hx : ∀ i j, 0 ≤ X i j) (p : Equiv.Perm (Fin k)) (n : ℕ) :
    (∏ i, X i (p i)) ^ n ≤ evaluate n X := by sorry

theorem positive_iff (hn : 0 < n) (hx : ∀ i j, 0 ≤ X i j) :
    0 < evaluate n X ↔ ∃ p, supports X p := by sorry

open Filter Set Topology

theorem from_coefficients {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j)
    (h : ∀ i j, L ≤ i → L ≤ j → ∀ C, hasMargins (i+j) C → monomial X C ≠ 0 →
      ((i+j).choose i : ℚ) ^ (2*(k : ℤ) - (k : ℤ)^2) ≤ total i (i+j) C) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Ici L))) := by sorry

theorem limit_small (hk : 0 < k) (hk' : k ≤ 2) (hx : ∀ i j, 0 ≤ X i j) {L : ℕ} (hL : 0 < L) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Ici L))) := by sorry

theorem from_limsup (X : Fin k → Fin k → ℝ) (b : ℝ)
    (lo : ∀ n, 0 < n → b ≤ degreeRoot X n)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (degreeRoot X))
    (hs : limsup (degreeRoot X) atTop = b) :
    Tendsto (degreeRoot X) atTop (𝓝 b) ∧
      ∀ L : ℕ, 0 < L → sInf (degreeRoot X '' Ici L) = b := by sorry

end Margin

/- Statements in Sections 9 and 10. -/
namespace Margin.Cross
open Finset
set_option autoImplicit false
noncomputable section

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}
/-- A row and a column indexing one cell of an order-k table. -/
abbrev Cell (k : ℕ) := Fin k × Fin k
/-- A square table of natural numbers of order k. -/
abbrev Table (k : ℕ) := Fin k → Fin k → ℕ
/-- A square table with each entry in the integer interval from 0 to m. -/
abbrev Box (k m : ℕ) := Fin k → Fin k → Fin (m+1)
/-- A common enumeration of the two labelled sheets by 2k indices. -/
def label (k : ℕ) : Bool × Fin k ≃ Fin (2*k) :=
  Fintype.equivOfCardEq (by simp)
/-- The destination sheet switches exactly at the distinguished cell e. -/
def wire (e : Cell k) (b : Bool) (i j : Fin k) : Bool :=
  if (i,j) = e then !b else b
/-- Place each sheet's entries on the prescribed wires, with zero elsewhere. -/
def stitch {V : Type} [Zero V] (e : Cell k) (A : Bool → Fin k → Fin k → V)
    (u v : Fin (2*k)) : V :=
  let p := (label k).symm u
  let q := (label k).symm v
  if q.1 = wire e p.1 p.2 q.2 then A p.1 p.2 q.2 else 0
/-- The matrix in Section 10 obtained by switching cell e of two copies of B. -/
def lift (e : Cell k) (B : Table k) : Table (2*k) := stitch e (fun _ => B)
/-- The cell factor L(b,a) in (9.1) for split margin m and total margin n. -/
def localMass (m n b a : ℕ) : ℚ :=
  (n.choose m : ℚ) * ((b.choose a : ℚ) / ((n-b).choose (m-a) : ℚ))
/-- Product of the cell factors before dividing by the normalization. -/
def mass (n : ℕ) (B : Table k) (A : Box k m) : ℚ :=
  ∏ i, ∏ j, localMass m n (B i j) (A i j).val
/-- Sum of the undivided masses over admissible splits of B. -/
def W (m n : ℕ) (B : Table k) : ℚ := ∑ A ∈ lowerMatrices m B, mass n B A
/-- The normalizer choose(n,m) raised to twice the order. -/
def reference (k m n : ℕ) : ℚ := (n.choose m : ℚ) ^ (2*k)
/-- Ordered pairs of admissible splits with different counts at cell e. -/
def rejected (m : ℕ) (B : Table k) (e : Cell k) :=
  ((lowerMatrices m B) ×ˢ (lowerMatrices m B)).filter
    (fun p => ¬p.1 e.1 e.2 = p.2 e.1 e.2)
/-- The normalized sum in (1.1), equal to W divided by the normalizer. -/
def Z (m n : ℕ) (B : Table k) : ℚ := W m n B / reference k m n
/-- The original lower bound with signed exponent 2k − k². -/
def baseline (k m n : ℕ) :=
  (n.choose m : ℚ) ^ (2*(k:ℤ)-(k:ℤ)^2)

end
end Margin.Cross

namespace Margin.Tilt
open Cross Finset Filter Topology
set_option autoImplicit false

section
variable {m r : ℕ} {I : Type*} {u : Finset I} {a b : I → ℕ} {d : ℕ}

theorem product_ceiling (hm : 0 < m) (hr : 0 < r) (ha : ∑ i ∈ u, a i = d*m)
    (hb : ∑ i ∈ u, b i = d*r) (bound : ∀ i ∈ u, a i ≤ m) :
    (∏ i ∈ u, (a i + b i).choose (a i)) ≤ (m+r).choose m ^ d ∧
    ((∏ i ∈ u, (a i + b i).choose (a i)) = (m+r).choose m ^ d ↔
      ∀ i ∈ u, a i = 0 ∧ b i = 0 ∨ a i = m ∧ b i = r) := by sorry

end

section
variable {m n k : ℕ} {B : Fin k → Fin k → ℕ}
variable {A : Box k m}

theorem complement_product (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) (i : Fin k) :
    (∏ j, (n-B i j).choose (m-(A i j).val)) ≤ n.choose m ^ (k-1) ∧
    ((∏ j, (n-B i j).choose (m-(A i j).val)) = n.choose m ^ (k-1) ↔
      ∀ j, B i j = 0 ∨ B i j = n) := by sorry

end

section
variable {k m n : ℕ} {B : Table k} {X : Fin k → Fin k → ℝ}

theorem one_exception (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ r, ∀ i, i ≠ r → (univ.filter fun j => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by sorry

theorem one_column (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ c, ∀ j, j ≠ c → (univ.filter fun i => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by sorry
/-- There is a row outside which every row has at most two nonzero entries. -/
def thinExceptOne (X : Fin k → Fin k → ℝ) : Prop :=
  ∃ r, ∀ i, i ≠ r → (univ.filter fun j => X i j ≠ 0).card ≤ 2

theorem numerical {l : ℕ} (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (hs : thinExceptOne X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem limit {L : ℕ} (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j) (hs : thinExceptOne X) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) := by sorry

end
end Margin.Tilt

namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

theorem cell_values (hm : m ≤ n) (hb : hasMargins n B) (e : Cell k) (t : ℕ) :
    (∃ A ∈ lowerMatrices m B, (A e.1 e.2).val = t) ↔
      m-(n-B e.1 e.2) ≤ t ∧ t ≤ min m (B e.1 e.2) := by sorry

theorem loss_exact (hm : m ≤ n) (B : Table k) (e : Cell k) :
    W m n B ^ 2 = W m n (lift e B) +
      ∑ p ∈ rejected m B e, mass n B p.1 * mass n B p.2 := by sorry

theorem normalized_gap (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (e : Cell k) (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n) :
    Z m n (lift e B) + 2 / reference k m n ≤ Z m n B ^ 2 := by sorry

theorem gap_all_orders (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (np : ¬∃ p, B = scaled p n) :
    baseline k m n < total m n B ∧
    1 + 2 / reference k m n ≤ Z m n B ^ 2 := by sorry

theorem rational_all_orders (hm : 0 < m) (hn : m < n) (hb : hasMargins n B) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
    (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by sorry

theorem evaluations_all_orders {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by sorry
end Margin.Cross

noncomputable section
open Finset Filter Topology
set_option autoImplicit false

namespace Margin.Polar
variable {I A : Type} [Fintype I] [Fintype A]
/-- Membership in the open upper half-plane. -/
def Up (z : ℂ) : Prop := 0 < z.im
/-- Finite sum of monomials with exponent columns k and coefficients w. -/
def form (k : I → A → ℕ) (w : A → ℂ) (z : I → ℂ) :=
  ∑ a, w a * ∏ i, z i ^ k i a
/-- Nonvanishing of the polynomial on upper half-plane arguments. -/
def Stable (k : I → A → ℕ) (w : A → ℂ) : Prop :=
  ∀ z, (∀ i, Up (z i)) → form k w z ≠ 0
/-- Upper half-plane nonvanishing of a polynomial in two variables. -/
def Bi (i j : A → ℕ) (c : A → ℂ) : Prop :=
  ∀ x y, Up x → Up y → (∑ a, c a * x ^ i a * y ^ j a) ≠ 0
/-- Row exponent of a binary pair, read as zero or one. -/
def firstBit (a : Bool × Bool) := a.1.toNat
/-- Column exponent of a binary pair, read as zero or one. -/
def lastBit (a : Bool × Bool) := a.2.toNat
end Margin.Polar

namespace MatchingSlot
open Margin.Polar
variable {ι S : Type} [Fintype ι] [Fintype S]
/-- The two distinguished exponents of the multiaffine polynomial. -/
abbrev Pair := Bool × Bool
/-- Value of the real generating polynomial at z. -/
def valR (k : ι → S → ℕ) (w : S → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ s, w s * ∏ i, z i ^ k i s
/-- Complex evaluation of the same real generating polynomial. -/
def valC (k : ι → S → ℕ) (w : S → ℝ) :=
  form k (fun s => (w s : ℂ))
/-- Stability in both distinguished variables and all remaining variables. -/
def pairStable (k : ι → S → ℕ) (w : Pair → S → ℝ) : Prop :=
  ∀ z, (∀ i, Up (z i)) → Bi firstBit lastBit (fun b => valC k (w b) z)
/-- The coefficient after taking the weighted linear part B/p + C/q. -/
def contracted (w : Pair → S → ℝ) (p q : ℝ) (s : S) :=
  w (true,false) s / p + w (false,true) s / q

theorem binary_pair (k : ι → S → ℕ) (w : Pair → S → ℝ) (h : pairStable k w)
    (hw : ∀ b s, 0 ≤ w b s) (β : ι → ℝ) {p q L : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hL : 0 < L)
    (bound : ∀ z : ι → ℝ, (∀ i, 0 < z i) → ∀ x y : ℝ, 0 < x → 0 < y →
      L * (∏ i, z i ^ β i) * (x^p * y^q) ≤
        valR k (w (false,false)) z + valR k (w (true,false)) z*x +
          valR k (w (false,true)) z*y + valR k (w (true,true)) z*x*y) :
    Stable k (fun s => (contracted w p q s : ℂ)) ∧
    ∀ z : ι → ℝ, (∀ i, 0 < z i) → L * (∏ i, z i ^ β i) ≤ valR k (contracted w p q) z := by sorry

end MatchingSlot

namespace ForestSample
variable {X : Type} [Fintype X] {ι : Type} [Fintype ι]
/-- The generating polynomial of exponents n under weights w. -/
def potential (w : X → ℝ) (n : ι → X → ℕ) (z : ι → ℝ) :=
  ∑ x, w x * ∏ i, z i ^ n i x
/-- Weighted mean exponent of variable i. -/
def mean (w : X → ℝ) (n : ι → X → ℕ) (i : ι) :=
  ∑ x, (n i x:ℝ) * w x

theorem capacity (w : X → ℝ) (n : ι → X → ℕ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    IsLeast {v : ℝ | ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧
      potential w n z / (∏ i, z i ^ mean w n i) = v} 1 := by sorry

end ForestSample

namespace LargeMargin
open Real Finset
variable {ι : Type*}
/-- The sufficient smaller-margin threshold T(K,D) in (1.2). -/
def threshold (K D : ℝ) :=
  K^2 / (π*(K-1)) * (D/(D-1))^((K-1)*(D-1)^2/D)
/-- The forest cost at a fraction x, with value zero at one. -/
def f (x : ℝ) := -(1-x)^2 * log (1-x)
/-- The row bound D times the forest cost at fraction 1/D. -/
def charge (D : ℝ) := (D-1)^2 / D * log (D/(D-1))

theorem row_charge (s : Finset ι) (x : ι → ℝ) (D : ℝ)
    (hD : 2 ≤ D) (hc : (s.card:ℝ) ≤ D)
    (hx : ∀ i ∈ s, x i ≤ 1) (hs : ∑ i ∈ s, x i = 1) :
    ∑ i ∈ s, f (x i) ≤ charge D := by sorry
end LargeMargin

namespace Margin.Rem
open Real
variable {x y z : ℝ}
/-- The Stirling remainder (3.5) for positive arguments. -/
def R (x : ℝ) := log (Gamma (x+1)) - (x+1/2) * log x + x - log (2*π) / 2

theorem R_pos (hx : 0 < x) : 0 < R x := by sorry

theorem R_lt (hx : 0 < x) (hxy : x < y) : R y < R x := by sorry

theorem scale (hz : 0 < z) (hz' : z ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    R x - R (z*x) ≤ R y - R (z*y) := by sorry
end Margin.Rem

namespace Margin.Sample
variable {V E : Type} [DecidableEq E]
/-- Hypergeometric mass at j hits in r draws from n positions, b marked. -/
def hyper (n r b j : ℕ) : ℝ :=
  if j ≤ r then (b.choose j:ℝ) * (n-b).choose (r-j) / n.choose r else 0
/-- The vertex v is incident to none of the edges in L. -/
def isolated (x : E → Bool → V) (L : Finset E) (v : V) :=
  ∀ e ∈ L, ∀ b, x e b ≠ v

/-- Edge sets built by adding edges with at least one fresh endpoint. -/
inductive Forest (x : E → Bool → V) : Finset E → Prop
  | empty : Forest x ∅
  | add {L : Finset E} {e : E} (b : Bool) (ht : Forest x L) (he : e ∉ L)
      (h : isolated x L (x e b)) : Forest x (insert e L)
end Margin.Sample

namespace Margin.Sparse
open Sample
variable {E V : Type} [DecidableEq E] [DecidableEq V] {x : E → Bool → V} {y : E → ℝ}
/-- The finite set of vertices incident to the edges in U. -/
def nodes (x : E → Bool → V) (U : Finset E) :=
  U.biUnion fun e => {x e true,x e false}
/-- Each nonempty edge subset has weight at most its vertex count minus one. -/
def Fractional (x : E → Bool → V) (y : E → ℝ) : Prop :=
  ∀ U : Finset E, U.Nonempty → ∑ e ∈ U, y e ≤ ((nodes x U).card:ℝ)-1

theorem choose (hx : ∀ e, x e true ≠ x e false) (hf : Fractional x y) (hy : ∀ e, 0 ≤ y e)
    (U : Finset E) (w : E → ℝ) :
    ∃ S ⊆ U, Forest x S ∧ ∑ e ∈ U \ S, w e ≤ ∑ e ∈ U, (1-y e)*w e := by sorry
end Margin.Sparse

namespace Margin.Atom
open Sample
variable {m n b i : ℕ}

theorem peak (hn : 7 ≤ n) (hm : 3 ≤ m) (hb : 3 ≤ b) (hm' : 2*m ≤ n) (hb' : 2*b ≤ n)
    (hp : 0 < i) (hi : i ≤ m) : hyper n m b i ≤ 25/46 := by sorry
end Margin.Atom

namespace OrderFour
open Real Margin

/-- Negative log of the Poisson mass at its integer mean j, with L(0) = 0. -/
noncomputable def L (j : ℕ) := (j:ℝ) - j * log j + log (j.factorial : ℝ)
/-- Contribution from an entry a/m to the left side of (6.3). -/
noncomputable def gridTerm (m a : ℕ) : ℝ :=
  (1+3*(1-(a:ℝ)/m)^2) * (L m - L (m-a))

theorem grid {m : ℕ} (hm : 0 < m) (hu : m ≤ 11)
    (a : Fin 4 → ℕ) (ha : ∀ i, a i < m) (hs : ∑ i, a i = m) :
    ∑ i, gridTerm m (a i) < L m - 1 / 7 := by sorry
/-- Table 2 tuples (N,m,d,u,v) with score bounds u and −v in millionths. -/
def exceptional : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4,2,2,26059,477385), (6,3,2,113101,312316), (9,3,3,9621,265719),
   (8,4,2,138781,288937), (12,4,3,26255,255764), (10,5,2,17811,266256)]

theorem indivisible {n m d u v : ℕ} (hc : (n,m,d,u,v) ∈ exceptional)
    {B : Fin 4 → Fin 4 → ℕ} (hB : hasMargins n B) (S : Fin 4 → ℝ)
    (h : ∀ i, S i ≤ u) (h' : ∀ i j, ¬d ∣ B i j → S i ≤ -(v:ℝ))
    (bad : ∃ i j, ¬d ∣ B i j) : ∑ i, S i < 0 := by sorry
end OrderFour

namespace Margin.Board
open Finset Real Cross LargeMargin
variable {k m n b : ℕ} {B : Table k} {w : Fin 4 → ℕ}
/-- An interior split margin and the common row and column sums of B. -/
structure Input (m n : ℕ) (B : Table k) : Prop where
  pos : 0 < m
  lt : m < n
  marg : hasMargins n B
/-- Probability m/n of selecting one position. -/
def p (m n : ℕ) : ℝ := (m:ℝ)/n
/-- Probability (n−m)/n of omitting one position. -/
def q (m n : ℕ) : ℝ := (↑(n-m:ℕ):ℝ)/n
/-- Binomial probability of exactly m hits at the mean of n trials. -/
def g (m n : ℕ) := (n.choose m:ℝ) * p m n ^ m * q m n ^ (n-m)
/-- Log binomial mass at a feasible j in d trials of success probability p. -/
def score (m n d j : ℕ) :=
  log (d.choose j:ℝ) + j * log (p m n) + ((d:ℝ)-j) * log (q m n)
/-- First forward difference of the log mass between adjacent integers. -/
def slope (m n d j : ℕ) := score m n d (j+1) - score m n d j
/-- Integer part of the expected number of hits in d trials. -/
def part (m n d : ℕ) := ⌊p m n * d⌋₊
/-- Log mass interpolated linearly at the mean, as in Section 6. -/
def F (m n d : ℕ) := score m n d (part m n d) +
  (p m n * d - part m n d) * slope m n d (part m n d)
/-- The cost ℓ(b), equal to F(n−b) minus the log mass at m. -/
def cost (m n b : ℕ) := F m n (n-b) - log (g m n)

theorem g_lt (hm : 0 < m) (hn : m < n) :
    log (g m n) < -log (2*π*p m n*q m n*n)/2 := by sorry

theorem cost_lt (hm : 0 < m) (hn : m < n) (hb : 0 < b) (hd : b < n) :
    cost m n b < -log (1-(b:ℝ)/n)/2 := by sorry
/-- The fraction of the total margin occupied by an entry of size b. -/
def ratio (n b : ℕ) := (b:ℝ)/n
/-- The contribution of one entry to the order-four row score. -/
def rate (m n b : ℕ) := (1+(↑(3:ℕ):ℝ)*(1-ratio n b)^2)*cost m n b
/-- Order-four row score including the common term log g. -/
def S (m n : ℕ) (w : Fin 4 → ℕ) := log (g m n) + ∑ j, rate m n (w j)

theorem S_large (hm : 0 < m) (hu : m ≤ 11) (h8 : 8*m ≤ n) (hw : ∑ i, w i = n)
    (hh : ∀ i, w i < n) : S m n w < 0 := by sorry
/-- The entry at row i and column j divided by n. -/
def frac (n : ℕ) (B : Table k) (i j : Fin k) := ratio n (B i j)
/-- Sum of the costs in row i. -/
def Urow (m n : ℕ) (B : Table k) (i : Fin k) := ∑ j, cost m n (B i j)
/-- Sum of row costs weighted by squared complementary fractions. -/
def Vrow (m n : ℕ) (B : Table k) (i : Fin k) :=
  ∑ j, (1-frac n B i j)^2 * cost m n (B i j)

theorem estimate (h : Input m n B) (r : Fin k) :
    0 < (Z m n B:ℝ) ∧ -log (Z m n B:ℝ) ≤ log (g m n) + Urow m n B r +
      ∑ i ∈ univ.erase r, Vrow m n B i := by sorry

theorem average {B : Table 4} (h : Input m n B) :
    -4*log (Z m n B:ℝ) ≤ ∑ i, S m n (B i) := by sorry

theorem strict_S {B : Table 4} (h : Input m n B) (hs : ∑ i, S m n (B i) < 0) :
    1 < Z m n B := by sorry

theorem large (h : Input m n B) (hk : 4 ≤ (k:ℝ)) (hm : 3 ≤ m)
    (hs : 2*m ≤ n) (ha : (k:ℝ)/2 ≤ m) {D : ℝ} (hD : 2 ≤ D)
    (hc : ∀ i, ((univ.filter fun j => 0 < B i j).card:ℝ) ≤ D)
    (ht : LargeMargin.threshold k D ≤ m) (hB : ¬ ∃ p, B = scaled p n) : 1 < Z m n B := by sorry

theorem threshold_examples :
    (11 < threshold 4 4 ∧ threshold 4 4 < 12) ∧
    (34 < threshold 5 5 ∧ threshold 5 5 < 35) ∧
    (102 < threshold 6 6 ∧ threshold 6 6 < 103) ∧
    (8 < threshold 4 3 ∧ threshold 4 3 < 9) ∧
    (17 < threshold 5 3 ∧ threshold 5 3 < 18) ∧
    (34 < threshold 6 3 ∧ threshold 6 3 < 35) := by sorry

theorem four {B : Table 4} (h : Input m n B) (hs : 2*m ≤ n)
    (hB : ¬ ∃ p, B = scaled p n) : 1 < Z m n B := by sorry
end Margin.Board

namespace Margin.LogBox
open Board OrderFour
variable {m n d u v g c : ℕ} {B : Cross.Table 4}
/-- Four nonnegative integers representing one grid row. -/
abbrev Tuple := ℕ × ℕ × ℕ × ℕ
/-- Sum of the four evaluations of f on a grid row. -/
def sumOn {T : Type} [Add T] (f : ℕ → T) (t : Tuple) :=
  f t.1 + f t.2.1 + f t.2.2.1 + f t.2.2.2
/-- All quadruples of sum m with each entry strictly below m. -/
def tuples (m : ℕ) := (List.range m).flatMap fun a =>
  (List.range m).flatMap fun b => (List.range m).flatMap fun c =>
    let d := m-(a+b+c)
    if a+b+c ≤ m ∧ d<m then [(a,b,c,d)] else []
/-- Nondecreasing grid rows, one per permutation class. -/
def ordered (m : ℕ) := (tuples m).filter fun t =>
  decide (t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2)
/-- The nonpure grid condition with total m, in arbitrary order. -/
def feasible (m : ℕ) (t : Tuple) :=
  t.1 < m ∧ t.2.1 < m ∧ t.2.2.1 < m ∧ t.2.2.2 < m ∧ sumOn id t = m
/-- Difference between L(m) and the sum of the four grid terms. -/
def gap (m : ℕ) (t : Tuple) := L m - sumOn (gridTerm m) t
/-- Table 1 tuples of margin, number of sorted rows and gap in thousandths. -/
def gridData := [(2,1,232),(3,2,172),(4,4,160),(5,5,290),(6,8,369),(7,10,422),
  (8,14,460),(9,17,525),(10,22,575),(11,26,615)]

theorem tight_grid (h : (m,c,g) ∈ gridData) :
    (ordered m).toFinset.card = c ∧
    (∀ t, feasible m t → (g:ℝ) ≤ 1000*gap m t) ∧
    (∃ t ∈ (ordered m).toFinset, 1000*gap m t < (g:ℝ)+1) := by sorry

theorem grid_count : (gridData.map fun r => (ordered r.1).toFinset.card).sum = 109 := by sorry

theorem reduce (h : Input m n B) (hm : ∃ i, ∀ j, B i j < n) (h₂ : 2*m ≤ n) (hu : m ≤ 11) :
    (∑ i, S m n (B i) < 0) ∨ ∃ d u v, (n,m,d,u,v) ∈ OrderFour.exceptional ∧
        ∀ i j, d ∣ B i j := by sorry

theorem rounded_scores (h : (n,m,d,u,v) ∈ OrderFour.exceptional) :
    (∀ w : Fin 4 → ℕ, ∑ i, w i = n → (∀ i, w i < n) →
      1000000*S m n w ≤ (u:ℝ) ∧ (∀ i, ¬d ∣ w i → 1000000*S m n w ≤ -(v:ℝ))) ∧
    (∃ w : Fin 4 → ℕ, (∑ i, w i = n) ∧ (∀ i, w i < n) ∧
      (u:ℝ)-1 < 1000000*S m n w) ∧
    (∃ z : Fin 4 → ℕ, (∑ i, z i = n) ∧ (∀ i, z i < n) ∧
      (∃ i, ¬ d ∣ z i) ∧ -(v:ℝ)-1 < 1000000*S m n z) := by sorry
end Margin.LogBox

namespace Margin.Orbit
open Cross
/-- Row or column index in order four. -/
abbrev Ix := Fin 4
/-- A permutation of the four row or column indices. -/
abbrev Perm := Equiv.Perm Ix
/-- Independent choices of a row permutation and a column permutation. -/
abbrev Pair := Perm × Perm
/-- Relabel a table by the two chosen permutations. -/
def shift (B : Table 4) (p : Pair) (i j : Ix) := B (p.1 i) (p.2 j)
/-- The distinct relabellings of an order-four table. -/
def orbit (B : Table 4) := univ.image (shift B)
/-- All order-four tables of common margin s. -/
def tables (s : ℕ) : Finset (Table 4) := (matrices 4 s).image entries
/-- Order-four tables of margin n with every entry divisible by d. -/
def divisible (n d : ℕ) := (tables n).filter fun B => ∀ i j, d ∣ B i j
/-- Numbers of labelled divisible tables and of their distinct orbits. -/
def counts (n d : ℕ) := ((divisible n d).card,((divisible n d).image orbit).card)

theorem table_counts :
    counts 4 2 = (282,5) ∧ counts 6 2 = (2008,12) ∧ counts 9 3 = (2008,12) ∧
    counts 8 2 = (10147,43) ∧ counts 12 3 = (10147,43) ∧ counts 10 2 = (40176,106) := by sorry
/-- Normalized sums strictly above one for the specified divisible tables. -/
def domain (m n d : ℕ) := {q : ℚ | ∃ B : Table 4, hasMargins n B ∧
  (∀ i j, d ∣ B i j) ∧ 1 < Z m n B ∧ q = Z m n B}

theorem strict_minima :
    IsLeast (domain 2 4 2) 3 ∧
    IsLeast (domain 3 6 2) 3 ∧
    IsLeast (domain 3 9 3) (1911/500) ∧
    IsLeast (domain 4 8 2) 3 ∧
    IsLeast (domain 4 12 3) 4 ∧
    IsLeast (domain 5 10 2) 3 := by sorry
end Margin.Orbit

namespace Margin.Three
open Board Cross
variable {m n : ℕ} {B : Table 3}

theorem three (h : Input m n B) (hs : 2*m ≤ n)
    (hB : ¬∃ p, B = scaled p n) : 1 < Z m n B := by sorry
end Margin.Three

namespace Margin.Independent
open Cross Board LargeMargin
variable {k m n u v L : ℕ} {B : Table k} {X : Fin k → Fin k → ℝ}
/-- The two ranges of Theorem 1.1 with smaller margin s and row widths d. -/
def Range (k s : ℕ) (d : Fin k → ℕ) : Prop :=
  k ≤ 4 ∨ (4 ≤ k ∧ ∃ D : ℝ, (↑(3:ℕ):ℝ) ≤ D ∧ D ≤ k ∧ (∀ i, (d i : ℝ) ≤ D) ∧
    3 ≤ s ∧ (k:ℝ)/(↑(2:ℕ):ℝ) ≤ s ∧ threshold k D ≤ s)
/-- Number of positive entries in row i of the exponent table. -/
def width (B : Table k) (i : Fin k) := (univ.filter fun j => 0 < B i j).card
/-- Number of positive entries in row i of a nonnegative evaluation matrix. -/
def supportWidth (X : Fin k → Fin k → ℝ) (i : Fin k) :=
  (univ.filter fun j => 0 < X i j).card

theorem normalized (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hr : Range k (min m (n-m)) (width B)) :
    1 ≤ Z m n B ∧ (Z m n B = 1 ↔ ∃ p, B = scaled p n) := by sorry

theorem rational (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hr : Range k (min m (n-m)) (width B)) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
    (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by sorry

theorem coefficient (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hr : Range k (min m (n-m)) (width B)) :
    coeff n B ≤ convolution m n B ∧
    (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) := by sorry

theorem supported (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k (min u v) (supportWidth X)) : sharp u (u+v) X := by sorry

theorem numerical (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k (min u v) (supportWidth X)) :
    evaluate (u+v) X ≤ evaluate u X * evaluate v X ∧
      (evaluate (u+v) X = evaluate u X * evaluate v X ↔
        ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem degrees (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k (min u v) (supportWidth X)) :
    degreeRoot X (u+v) ^ (u+v) ≤ degreeRoot X u ^ u * degreeRoot X v ^ v ∧
    (degreeRoot X (u+v) ^ (u+v) = degreeRoot X u ^ u * degreeRoot X v ^ v ↔
      ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem tail (hk : 0 < k) (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k L (supportWidth X)) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) := by sorry

theorem onset (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ Range k L (fun _ => k) := by sorry

theorem eventually_sharp (hk : 0 < k) (hx : ∀ i j, 0 ≤ X i j) :
    ∃ L : ℕ, 0 < L ∧ (∀ u v, L ≤ u → L ≤ v → sharp u (u+v) X) ∧
      Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) := by sorry
/-- Multiply every entry of the exponent table by t. -/
def dilate (t : ℕ) (B : Table k) (i j : Fin k) := t * B i j

theorem eventual (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B) :
    ∃ L : ℕ, 0 < L ∧ ∀ t ≥ L, 1 ≤ Z (t*m) (t*n) (dilate t B) := by sorry

theorem from_doubling (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (step : ∀ j : ℕ,
      Z (2^(j+1)*m) (2^(j+1)*n) (dilate (2^(j+1)) B) ≤
        Z (2^j*m) (2^j*n) (dilate (2^j) B) ^ 2) :
    1 ≤ Z m n B := by sorry
end Margin.Independent

namespace Margin.Parts
open Equiv Cross
variable {k n : ℕ}
/-- An original index paired with one of its n copies. -/
abbrev Copies (k n : ℕ) := Fin k × Fin n
/-- One permutation of the n copies for each matrix entry. -/
abbrev Blocks (k n : ℕ) := Fin k → Fin k → Perm (Fin n)
/-- The block permutation lift with entries weighted by X. -/
def liftMatrix (X : Fin k → Fin k → ℝ) (P : Blocks k n) :
    Matrix (Copies k n) (Copies k n) ℝ :=
  Matrix.of fun u v => if P u.1 v.1 u.2 = v.2 then X u.1 v.1 else 0
/-- Mean permanent over all independent uniform block permutations. -/
def expectation (n : ℕ) (X : Fin k → Fin k → ℝ) :=
  (∑ P : Blocks k n, (liftMatrix X P).permanent) / Fintype.card (Blocks k n)

theorem average (X : Fin k → Fin k → ℝ) (n : ℕ) : expectation n X = evaluate n X := by sorry
end Margin.Parts

namespace Margin.Bethe
open Parts Independent
variable {k n : ℕ} {X Y : Fin k → Fin k → ℝ} {u v : ℕ}
/-- Entrywise nonnegativity and all row and column sums equal to one. -/
structure DS (Y : Fin k → Fin k → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ Y i j
  rows : ∀ i, ∑ j, Y i j = 1
  cols : ∀ j, ∑ i, Y i j = 1
/-- Every zero entry of X must also be zero in Y. -/
def Supported (X Y : Fin k → Fin k → ℝ) : Prop :=
  ∀ i j, X i j = 0 → Y i j = 0
/-- One factor in (1.5), using real powers with zero exponent giving one. -/
def factor (x p : ℝ) := (x/p)^p * (1-p)^(1-p)
/-- The product of cell factors in the variational objective. -/
def value (X Y : Fin k → Fin k → ℝ) := ∏ i, ∏ j, factor (X i j) (Y i j)

theorem finite_lower (hx : ∀ i j, 0 ≤ X i j) (hy : DS Y)
    (hs : Supported X Y) (n : ℕ) : value X Y ^ n ≤ evaluate n X := by sorry

theorem finite_upper {b : ℝ} (hn : 0 < n) (hx : ∀ i j, 0 ≤ X i j)
    (hb : 0 ≤ b) (hv : ∀ Y, DS Y → Supported X Y → value X Y ≤ b) :
    evaluate n X ≤ (n+1:ℝ)^(2*(k*k)) * b^n := by sorry
/-- An order-k square array of real numbers. -/
abbrev Square (k : ℕ) := Fin k → Fin k → ℝ
/-- Doubly stochastic matrices supported on the nonzero cells of X. -/
def feasible (X : Square k) := {Y | DS Y ∧ Supported X Y}
/-- Supremum of feasible values with zero included for the empty case. -/
def ordinary (X : Square k) := sSup (insert 0 (value X '' feasible X))

theorem maximizer (hx : ∀ i j, 0 ≤ X i j) (he : (feasible X).Nonempty) :
    ∃ Y ∈ feasible X, ordinary X = value X Y ∧ ∀ Z ∈ feasible X, value X Z ≤ value X Y := by sorry

theorem bounds (hx : ∀ i j, 0 ≤ X i j) (hn : 0 < n) :
    0 ≤ ordinary X ∧ ordinary X ^ n ≤ evaluate n X ∧
      evaluate n X ≤ (n+1:ℝ)^(2*(k*k)) * ordinary X ^ n := by sorry

theorem no_matching (hx : ∀ i j, 0 ≤ X i j) (he : ¬∃ p, supports X p) :
    ordinary X = 0 ∧ ¬(feasible X).Nonempty := by sorry

theorem variational_limit (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degreeRoot X) atTop (𝓝 (ordinary X)) ∧
      ∀ L : ℕ, 0 < L → sInf (degreeRoot X '' Set.Ici L) = ordinary X := by sorry

theorem limsup_eq (hx : ∀ i j, 0 ≤ X i j) :
    limsup (degreeRoot X) atTop = ordinary X := by sorry
/-- Positive-degree root of the expected permanent over permutation lifts. -/
def degree (X : Square k) (n : ℕ) := expectation n X ^ (n:ℝ)⁻¹

theorem gurvits (hx : ∀ i j, 0 ≤ X i j) (hy : DS Y) (hs : Supported X Y) :
    value X Y ≤ (Matrix.of X).permanent := by sorry

theorem every_lift (hx : ∀ i j, 0 ≤ X i j) (P : Blocks k n) (hn : 0 < n) :
    ordinary X ^ n ≤ (liftMatrix X P).permanent := by sorry

theorem product (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Independent.Range k (min u v) (supportWidth X)) :
    degree X (u+v) ^ (u+v) ≤ degree X u ^ u * degree X v ^ v ∧
    (degree X (u+v) ^ (u+v) = degree X u ^ u * degree X v ^ v ↔
      ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem lift_limit (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degree X) atTop (𝓝 (ordinary X)) ∧
      ∀ L : ℕ, 0 < L → sInf (degree X '' Set.Ici L) = ordinary X := by sorry
end Margin.Bethe

namespace Margin.Cycle
open Cross
open scoped Classical
/-- Indices modulo twelve for the cyclic example of Section 8. -/
abbrev I := Fin 12
/-- The table I + 3R + 3R² for the cyclic shift R. -/
def base (i j : I) : ℕ := if j=i then 1 else if j=i+1 ∨ j=i+2 then 3 else 0
/-- The table with doubled entries and total margin fourteen. -/
def twice (i j : I) := 2 * base i j
/-- The chosen split I + 5R of margin six in the doubled table. -/
def goal (i j : I) : Fin 7 := if j=i then 1 else if j=i+1 then 5 else 0
/-- The split 3R of the original table. -/
def first (i j : I) : Fin 4 := if j=i+1 then 3 else 0
/-- The split I + 2R of the original table. -/
def last (i j : I) : Fin 4 := if j=i then 1 else if j=i+1 then 2 else 0
/-- The entrywise sum of A and D is the chosen split of the doubled table. -/
def fits (A D : Box 12 3) : Prop :=
  ∀ i j, (A i j).val + (D i j).val = (goal i j).val
/-- Admissible ordered pairs of splits satisfying the sum constraint. -/
def splits := ((lowerMatrices 3 base) ×ˢ (lowerMatrices 3 base)).filter fun p => fits p.1 p.2
/-- The contribution of one split to the normalized coefficient sum. -/
def term {m : ℕ} (n : ℕ) (B : Table 12) (A : Box 12 m) :=
  weight m n B A / baseline 12 m n
/-- The sum of products of the two contributions over the specified pairs. -/
def grouped := ∑ p ∈ splits, term 7 base p.1 * term 7 base p.2

theorem obstruction :
    hasMargins 7 base ∧ hasMargins 14 twice ∧ goal ∈ lowerMatrices 6 twice ∧
    splits = {(first,last),(last,first)} ∧
    grouped / term 14 twice goal = 2*(49/52)^12 ∧ grouped < term 14 twice goal := by sorry
end Margin.Cycle

namespace Margin.Cross
variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

theorem weak_all_orders (hm : 0 < m) (hn : m < n) (hb : hasMargins n B) :
    baseline k m n ≤ total m n B := by sorry

theorem quantitative_all_orders (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) (np : ¬∃ p, B = scaled p n) :
    1 + 2 / (n.choose m:ℚ)^(2*k) ≤
      (total m n B / (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2)) ^ 2 := by sorry

theorem coefficients_all_orders (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) :
    coeff n B ≤ convolution m n B ∧
    (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) := by sorry

theorem root_limit_all_orders {L : ℕ} (hL : 0 < L)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) := by sorry

theorem expectation_equality {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Parts.expectation (m+l) X ≤ Parts.expectation m X * Parts.expectation l X ∧
    (Parts.expectation (m+l) X = Parts.expectation m X * Parts.expectation l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem degree_product {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Bethe.degree X (m+l) ^ (m+l) ≤ Bethe.degree X m ^ m * Bethe.degree X l ^ l ∧
    (Bethe.degree X (m+l) ^ (m+l) = Bethe.degree X m ^ m * Bethe.degree X l ^ l ↔
      ∀ p q, supports X p → supports X q → p = q) := by sorry

theorem permutation_lift_limit {L : ℕ} (hL : 0 < L)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (Bethe.degree X) atTop
      (𝓝 (sInf (Bethe.degree X '' Set.Ici L))) := by sorry
end Margin.Cross

namespace OMA.S_mo_198423

open scoped BigOperators

/-- Every row and every column sums to the same prescribed value. -/
def hasMargins {k : ℕ} (m : ℕ) (A : Fin k → Fin k → ℕ) : Prop :=
  (∀ i, (∑ j, A i j) = m) ∧ ∀ j, (∑ i, A i j) = m

/-- An entry in a nonnegative row of sum `m` lies between `0` and `m`, inclusive. -/
noncomputable def lowerMatrices {k : ℕ} (m : ℕ) (B : Fin k → Fin k → ℕ) :
    Finset (Fin k → Fin k → Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun A =>
    hasMargins m (fun i j => (A i j).val) ∧ ∀ i j, (A i j).val ≤ B i j
/-- The catalogue inequality of @caprest with a signed integer exponent. -/
def Target : Prop := ∀ k M N : ℕ, 0 < k → 0 < M → M < N →
    ∀ B : Fin k → Fin k → ℕ, hasMargins N B →
    (N.choose M : ℚ) ^ (2 * (k : ℤ) - (k : ℤ) ^ 2) ≤
      ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
        ((B i j).choose (A i j).val : ℚ) / ((N - B i j).choose (M - (A i j).val) : ℚ)

end OMA.S_mo_198423

theorem verified_MO198423 : OMA.S_mo_198423.Target := by sorry
