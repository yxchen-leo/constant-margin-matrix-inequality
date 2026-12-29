module

public import GroupedLower
public import SquareLaw

@[expose] public section

/-! The change of measure for one pair of complementary counts.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Quota
open Finset Sample
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {c r s i j : ℕ}

def span (c r s : ℕ) := c - (c-s) - (c-r)
def rate (c r i : ℕ) : ℝ := ((max c r-i).factorial:ℝ) / (max c r).factorial
def factor (c r s : ℕ) : ℝ :=
  ((r+s).choose r:ℝ) * (max c r).factorial * (max c s).factorial * (span c r s).factorial /
    (c.factorial * ((r+s-c).factorial:ℝ))

theorem rate_pos (c r i) : 0 < rate c r i := by unfold rate; positivity

theorem factor_pos (c r s) : 0 < factor c r s := by
  have := Nat.choose_pos (Nat.le_add_right r s)
  unfold factor
  positivity

theorem fact {n a b : ℕ} (h : a+b=n) :
    (n.choose a:ℝ) = (n.factorial:ℝ)/(a.factorial * (b.factorial:ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast (show n.choose a * a.factorial * b.factorial = n.factorial by
    simpa [show n-a=b by omega] using Nat.choose_mul_factorial_mul_factorial (show a ≤ n by omega))

theorem pair (r : ℕ) (h : i+j=c) :
    ((r-i).factorial:ℝ) * j.factorial =
      ((max c r-i).factorial:ℝ) * (j-(c-r)).factorial := by
  rcases le_total c r with u|u
  · rw [max_eq_right u, Nat.sub_eq_zero_of_le u, Nat.sub_zero]
  · rw [max_eq_left u,show c-i=j by omega,show j-(c-r)=r-i by omega,mul_comm]

theorem rate_cancel (eq : i+j=c) (hi : i ≤ r) (hj : j ≤ s) :
    rate c r i * factor c r s * rate c s j * hyper (r+s) r c i =
      ((span c r s).choose (i-(c-s)):ℝ) := by
  have h := Nat.choose_pos (Nat.le_add_right r s)
  have he : i-(c-s)+(j-(c-r))=span c r s := by unfold span; omega
  rw [hyper, ite_eq_left hi, fact eq, fact (show r-i+(s-j)=r+s-c by omega), fact he]
  unfold rate factor
  field_simp
  have hs := pair s ((add_comm j i).trans eq)
  have hr := pair r eq
  calc
    _ = ((max c r-i).factorial:ℝ) * (j-(c-r)).factorial *
          (((max c s-j).factorial:ℝ) * (i-(c-s)).factorial) := by ring
    _ = _ := by rw [← hr, ← hs]; ring

def weight (c r i : ℕ) : ℝ := c.choose i * rate c r i

theorem weight_mono (h : r ≤ c) (hi : i ≤ r) : weight c r i = (i.factorial:ℝ)⁻¹ := by
  rw [weight,rate,max_eq_left h,fact (Nat.add_sub_of_le (hi.trans h))]
  field_simp

theorem weight_pred (h : c+1 ≤ r) (i : ℕ) : weight c r i =
    weight (c+1) r i * Polar.chance (c+1) i false := by
  rw [weight, weight, rate, rate, max_eq_right ((Nat.le_succ _).trans h),
    max_eq_right h, Polar.chance]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have he := Nat.choose_mul_succ_eq c i
  have hc : (c.choose i:ℝ) * ↑(c+1:ℕ) =
      ((c+1).choose i:ℝ) * ↑(c+1-i:ℕ) := by exact_mod_cast he
  field_simp
  exact hc

end Margin.Quota
