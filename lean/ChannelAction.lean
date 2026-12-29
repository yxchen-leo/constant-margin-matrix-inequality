module

public import PortIdentity

@[expose] public section

/-! One pair of groups with complex coefficients at all the other positions.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d i j : ℕ} {A : Type} [Fintype A]

variable {v : ℂ} {f : A → ℂ} {r s : A → ℕ} {w : Bool → Bool → ℂ}

def Fit (v : ℂ) (r s : A → ℕ) (f : A → ℂ) :=
  ∀ x y, half v x → half v y → two f r s x y ≠ 0

theorem rotate (hv : v ≠ 0) (h : Fit v r s f) :
    Bi r s (fun a => f a / v^r a / v^s a) := by
  intro x y hx hy
  have hx' : half v (x/v) := by simpa [half,mul_div_cancel₀ _ hv] using hx
  have hy' : half v (y/v) := by simpa [half,mul_div_cancel₀ _ hv] using hy
  refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_) (h _ _ hx' hy')
  rw [div_pow,div_pow]
  ring

theorem release_rotate {x y v : ℂ} (d i : ℕ) :
    release d i (v*x) (v*y) = v^i * release d i x y := by
  simp only [release,Fintype.sum_bool,Bool.toNat_true,Bool.toNat_false,
    pow_one,pow_zero,Nat.sub_zero]
  cases i with
  | zero => simp [chance]
  | succ i =>
    rw [Nat.add_sub_cancel]
    simp only [mul_pow,pow_succ]
    ring

theorem release_pair (hv : v ≠ 0) (h : Fit v r s f)
    (hr : ∀ a, f a ≠ 0 → r a ≤ d+1) (hs : ∀ a, f a ≠ 0 → s a ≤ d+1)
    {x y z : ℂ} (hx : half v x) (hy : half v y) (hz : half v z) :
    (∑ a, f a * release (d+1) (r a) x z * release (d+1) (s a) y z) ≠ 0 := by
  have hh (a : A) (ha : f a / v^r a / v^s a ≠ 0) : f a ≠ 0 := by
    intro e
    simp [e] at ha
  have H := polar_two (Nat.succ_pos _) _ _ _ (fun i hi => hr i (hh i hi))
    (fun i hi => hs i (hh i hi)) (rotate hv h) hx hy hz hz
  refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_) H
  rw [release_rotate, release_rotate]
  field_simp

abbrev Marked (A : Type) := A × Bool × Bool

def left (r : A → ℕ) (b : Marked A) := r b.1 - b.2.1.toNat
def right (s : A → ℕ) (b : Marked A) := s b.1 - b.2.2.toNat
def marked (d : ℕ) (r s : A → ℕ) (f : A → ℂ) (w : Bool → Bool → ℂ) (b : Marked A) :=
  f b.1 * ((branch d (r b.1) (s b.1) b.2 : ℝ):ℂ) * w b.2.1 b.2.2

theorem Safe.apply (hw : Safe v w) (F : Bool → Bool → ℂ)
    (h : ∀ z : ℂ, half v z → (∑ i : Bool, ∑ j : Bool,
      F i j * z^i.toNat * z^j.toNat) ≠ 0) :
    (∑ i : Bool, ∑ j : Bool, F i j * w i j) ≠ 0 := by
  refine ne_of_eq_of_ne (by simp;ring)
    (hw (F false false) (F true false) (F false true) (F true true) ?_)
  exact fun z hz => ne_of_eq_of_ne (by simp;ring) (h z hz)

theorem step (hv : v ≠ 0) (hw : Safe v w) (h : Fit v r s f)
    (hr : ∀ a, f a ≠ 0 → r a ≤ d+1) (hs : ∀ a, f a ≠ 0 → s a ≤ d+1) :
    Fit v (left r) (right s) (marked (d+1) r s f w) := by
  intro x y hx hy
  let F (i j : Bool) := ∑ a, f a * (branch (d+1) (r a) (s a) (i,j) : ℂ) *
    x^(r a - i.toNat) * y^(s a - j.toNat)
  have hs' (z : ℂ) (hz : half v z) :
      (∑ i : Bool, ∑ j : Bool, F i j * z^i.toNat * z^j.toNat) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (release_pair hv h hr hs hx hy hz)
    simp only [F,Fintype.sum_bool,release,branch,Complex.ofReal_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  refine ne_of_eq_of_ne ?_ (hw.apply F hs')
  simp only [two,Marked,Fintype.sum_prod_type,Fintype.sum_bool,F,marked,left,right,
    sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem contraction (hv : v ≠ 0) (hw : Safe v w) (h : Fit v r s f)
    (hr : ∀ a, f a ≠ 0 → r a ≤ d) (hs : ∀ a, f a ≠ 0 → s a ≤ d) :
    (∑ a, f a * act w d (r a) (s a)) ≠ 0 := by
  induction d generalizing A with
  | zero =>
    have hi : half v (Complex.I/v) := by simp [half,mul_div_cancel₀ _ hv, Up]
    refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_) (h _ _ hi hi)
    by_cases he : f a = 0
    · simp [he]
    simp [Nat.eq_zero_of_le_zero (hr a he), Nat.eq_zero_of_le_zero (hs a he), act]
  | succ d ih =>
    have e (b : Marked A) (hb : marked (d+1) r s f w b ≠ 0) :
        f b.1 ≠ 0 ∧ chance (d+1) (r b.1) b.2.1 ≠ 0 ∧ chance (d+1) (s b.1) b.2.2 ≠ 0 := by
      exact ⟨fun h => hb (by simp [marked,h]),fun h => hb (by simp [marked,branch,h]),
        fun h => hb (by simp [marked,branch,h])⟩
    refine ne_of_eq_of_ne ?_ (ih (step hv hw h hr hs)
      (fun b hb => tail_le (hr _ (e b hb).1) _ (e b hb).2.1)
      (fun b hb => tail_le (hs _ (e b hb).1) _ (e b hb).2.2))
    simp only [act,Marked,Fintype.sum_prod_type,marked,branch,left,right,mul_sum,
      mul_assoc]
    rfl

end Margin.Channel
