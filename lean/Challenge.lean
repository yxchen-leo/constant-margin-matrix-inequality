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

end Margin

/- Switching one entry in two copies doubles the order, keeping both margins.
The normalized value Z is the sum W of entry weights divided by C^(2k),
where C = choose n m. The switch removes ordered pairs of splits
that assign distinct counts to the chosen entry. -/
namespace Margin.Cross
open Finset
set_option autoImplicit false
noncomputable section

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

abbrev Cell (k : ℕ) := Fin k × Fin k
abbrev Table (k : ℕ) := Fin k → Fin k → ℕ
abbrev Box (k m : ℕ) := Fin k → Fin k → Fin (m+1)

def label (k : ℕ) : Bool × Fin k ≃ Fin (2*k) :=
  Fintype.equivOfCardEq (by simp)

def wire (e : Cell k) (b : Bool) (i j : Fin k) : Bool :=
  if (i,j) = e then !b else b

def stitch {V : Type} [Zero V] (e : Cell k) (A : Bool → Fin k → Fin k → V)
    (u v : Fin (2*k)) : V :=
  let p := (label k).symm u
  let q := (label k).symm v
  if q.1 = wire e p.1 p.2 q.2 then A p.1 p.2 q.2 else 0

def lift (e : Cell k) (B : Table k) : Table (2*k) := stitch e (fun _ => B)

def localMass (m n b a : ℕ) : ℚ :=
  (n.choose m : ℚ) * ((b.choose a : ℚ) / ((n-b).choose (m-a) : ℚ))

def mass (n : ℕ) (B : Table k) (A : Box k m) : ℚ :=
  ∏ i, ∏ j, localMass m n (B i j) (A i j).val

def W (m n : ℕ) (B : Table k) : ℚ := ∑ A ∈ lowerMatrices m B, mass n B A

def reference (k m n : ℕ) : ℚ := (n.choose m : ℚ) ^ (2*k)

def rejected (m : ℕ) (B : Table k) (e : Cell k) :=
  ((lowerMatrices m B) ×ˢ (lowerMatrices m B)).filter
    (fun p => ¬p.1 e.1 e.2 = p.2 e.1 e.2)

def Z (m n : ℕ) (B : Table k) : ℚ := W m n B / reference k m n

end
end Margin.Cross

namespace Margin.Tilt
open Cross Finset Filter Topology
set_option autoImplicit false

section
variable {m r : ℕ} {I : Type*} {u : Finset I} {a b : I → ℕ} {d : ℕ}

/-- Lemma 9.1. The second coordinate has no individual upper bound. -/
theorem product_ceiling (hm : 0 < m) (hr : 0 < r) (ha : ∑ i ∈ u, a i = d*m)
    (hb : ∑ i ∈ u, b i = d*r) (bound : ∀ i ∈ u, a i ≤ m) :
    (∏ i ∈ u, (a i + b i).choose (a i)) ≤ (m+r).choose m ^ d ∧
    ((∏ i ∈ u, (a i + b i).choose (a i)) = (m+r).choose m ^ d ↔
      ∀ i ∈ u, a i = 0 ∧ b i = 0 ∨ a i = m ∧ b i = r) := by
  sorry

end

section
variable {k m n : ℕ} {B : Table k} {X : Fin k → Fin k → ℝ}

/-- Theorem 9.3. Any order and any split, with at most one unrestricted row. -/
theorem one_exception (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hs : ∃ r, ∀ i, i ≠ r → (univ.filter fun j => 0 < B i j).card ≤ 2) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
      (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by
  sorry

def thinExceptOne (X : Fin k → Fin k → ℝ) : Prop :=
  ∃ r, ∀ i, i ≠ r → (univ.filter fun j => X i j ≠ 0).card ≤ 2

/-- Numerical evaluation, including supports with no perfect matching. -/
theorem numerical {l : ℕ} (hm : 0 < m) (hl : 0 < l) (hx : ∀ i j, 0 ≤ X i j)
    (hs : thinExceptOne X) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  sorry

end
end Margin.Tilt

namespace Margin.Cross
open Finset
set_option autoImplicit false

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

/-- Equation (10.1) before division by the common normalizing factor. -/
theorem loss_exact (hm : m ≤ n) (B : Table k) (e : Cell k) :
    W m n B ^ 2 = W m n (lift e B) +
      ∑ p ∈ rejected m B e, mass n B p.1 * mass n B p.2 := by
  sorry

/-- Equation (10.2). Strict loss at any mixed cell, with no support condition. -/
theorem normalized_gap (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (e : Cell k) (hp : 0 < B e.1 e.2) (hu : B e.1 e.2 < n) :
    Z m n (lift e B) + 2 / reference k m n ≤ Z m n B ^ 2 := by
  sorry

end Margin.Cross
