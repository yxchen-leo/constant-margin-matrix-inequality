module

public import DyadicLogs

@[expose] public section

/-! Integer upper bounds for the 396 pairs. The affine test makes the
ordinary part linear in the number of available entry sizes. -/
noncomputable section
namespace Margin.LogBox
open Real
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n b : ℕ}

def lowSum (m n : ℕ) := m*lg m+(n-m)*lg (n-m)

def basePlus (m n : ℕ) := (hi n m + lowSum m n + 2*n)*n^3

def baseMinus (n : ℕ) := (n*lg n)*n^3

def adjustment (m n b : ℕ) :=
  let d := n-b
  let j := m*d/n
  let r := m*d%n
  (n-r)*hi d j+r*hi d (j+1)

def plus (m n b : ℕ) :=
  (n^2+3*(n-b)^2)*(adjustment m n b + b*(n*lg n+2*n))

def minus (m n b : ℕ) :=
  (n^2+3*(n-b)^2)*(n*lo n m + b*lowSum m n)

/-- Only the six listed regular pairs need a slope other than the
near-origin choice. Each slope is checked for every possible entry. -/
def gradient (m n : ℕ) :=
  if m=5 ∧ n=15 then 1655170531910924475 else
  if m=6 ∧ n=12 then 1013734266909442200 else
  if m=7 ∧ n=14 then 1469742972579796579 else
  if m=8 ∧ n=16 then 2052109163243368256 else
  if m=9 ∧ n=18 then 2732613379475702257 else
  if m=10 ∧ n=20 then 3515949244042340036 else
    (baseMinus n - basePlus m n)/n - 10000*n^2

def goodAt (m n b : ℕ) := decide (
  4*plus m n b + basePlus m n + n*gradient m n <
  4*minus m n b + baseMinus n + 4*b*gradient m n)

def regular (m n : ℕ) := (List.range n).all (goodAt m n)

def special (m n : ℕ) := decide ((n,m) ∈ [(4,2),(6,3),(9,3),(8,4),(12,4),(10,5)])

def sweep (m : ℕ) := (List.range (6*m)).all fun j =>
  special m (2*m+j) || regular m (2*m+j)

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem sweep_1 : sweep 1 = true := by decide +kernel
theorem sweep_2 : sweep 2 = true := by decide +kernel
theorem sweep_3 : sweep 3 = true := by decide +kernel
theorem sweep_4 : sweep 4 = true := by decide +kernel
theorem sweep_5 : sweep 5 = true := by decide +kernel
theorem sweep_6 : sweep 6 = true := by decide +kernel
theorem sweep_7 : sweep 7 = true := by decide +kernel
theorem sweep_8 : sweep 8 = true := by decide +kernel
theorem sweep_9 : sweep 9 = true := by decide +kernel
theorem sweep_10 : sweep 10 = true := by decide +kernel
theorem sweep_11 : sweep 11 = true := by decide +kernel

end

theorem swept (hp : 0 < m) (hu : m ≤ 11) (hl : 2*m ≤ n) (hn : n < 8*m) :
    special m n = true ∨ regular m n = true := by
  have ht : sweep m = true := by
    have hh : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sweep_1
    · exact sweep_2
    · exact sweep_3
    · exact sweep_4
    · exact sweep_5
    · exact sweep_6
    · exact sweep_7
    · exact sweep_8
    · exact sweep_9
    · exact sweep_10
    · exact sweep_11
  have he := List.all_eq_true.mp ht (n-2*m) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl,Bool.or_eq_true] at he
  exact he

def checkRow (m n d u v a b c l : ℕ) :=
  let high := 6931471808 * (basePlus m n + (plus m n a + plus m n b + plus m n c + plus m n l))
  let low := 6931471803 * (baseMinus n + (minus m n a + minus m n b + minus m n c + minus m n l))
  decide (high ≤ low + u*10000*D*n^3 ∧
    ((d ∣ a ∧ d ∣ b ∧ d ∣ c ∧ d ∣ l) ∨ high + v*10000*D*n^3 ≤ low))

def rows (m n d u v : ℕ) :=
  (List.range n).all fun a =>
    (List.range n).all fun b =>
      (List.range n).all fun c =>
        decide (a+b+c > n ∨ n ≤ n-(a+b+c)) ||
          checkRow m n d u v a b c (n-(a+b+c))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem six : rows 2 4 2 26059 477385 = true ∧ rows 3 6 2 113101 312316 = true ∧
    rows 3 9 3 9621 265719 = true ∧ rows 4 8 2 138781 288937 = true ∧
    rows 4 12 3 26255 255764 = true ∧ rows 5 10 2 17811 266256 = true := by
  decide +kernel

theorem getRow {d u v a c l : ℕ} (hr : rows m n d u v = true)
    (ha : a < n) (hb : b < n) (hc : c < n) (hl : l < n) (hs : a+b+c+l=n) :
    checkRow m n d u v a b c l = true := by
  have h₁ := List.all_eq_true.mp hr a (List.mem_range.mpr ha)
  have h₂ := List.all_eq_true.mp h₁ b (List.mem_range.mpr hb)
  have h₃ := List.all_eq_true.mp h₂ c (List.mem_range.mpr hc)
  have he : n-(a+b+c) = l := by omega
  simpa [he,show ¬ a+b+c>n by omega,not_le.mpr hl] using h₃

end Margin.LogBox
