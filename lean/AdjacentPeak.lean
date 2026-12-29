module

public import HyperAtoms

@[expose] public section

/-! A rational bound for nonzero atoms via the masses immediately
before and after the chosen count. The constant 25/46 is below (2/3)^(3/2). -/
noncomputable section
namespace Margin.Atom
open Finset Real Sample Board
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n b i j a c d u : ℕ}


def back (a c d u : ℕ) := a*(u:ℝ)/((c+1:ℝ)*(d+1:ℝ))

def ahead (a c d u : ℕ) := c*(d:ℝ)/((a+1:ℝ)*(u+1:ℝ))

theorem recurrence (hu : m+b ≤ n) (hi : i ≤ m) :
    hyper n m b i * (↑(b-i:ℕ):ℝ)*(↑(m-i:ℕ):ℝ) =
      hyper n m b (i+1)*(i+1:ℝ)*(↑(n-b-(m-i):ℕ)+1:ℝ) := by
  rcases hi.eq_or_lt with h|h
  · subst i
    simp [hyper]
  have hc (r t : ℕ) : (r.choose (t+1):ℝ) * (t+1:ℝ) =
      r.choose t * (↑(r-t:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq r t
  have hh := hc (n-b) (m-(i+1))
  rw [show (↑(m-(i+1):ℕ)+1:ℝ) = ↑(m-i:ℕ) by rw [← Nat.cast_succ]; congr 1; omega,
    show m-(i+1)+1 = m-i by omega,
    show n-b-(m-(i+1)) = n-b-(m-i)+1 by omega,Nat.cast_add,Nat.cast_one] at hh
  rw [hyper,hyper,ite_eq_left hi,ite_eq_left (show i+1 ≤ m from h)]
  linear_combination
    ((b.choose i:ℝ)*(↑(b-i:ℕ):ℝ) / n.choose m)*hh -
    ((↑((n-b).choose (m-(i+1))):ℝ)*(↑(n-b-(m-i):ℕ)+1:ℝ)/n.choose m)*hc b i

theorem left (hu : m+b ≤ n) (hp : 0 < i) (hi : i ≤ m) (hj : i ≤ b) :
    hyper n m b (i-1) =
      hyper n m b i * back i (b-i) (m-i) (n-b-(m-i)) := by
  have h := recurrence (i:=i-1) hu (by omega)
  rw [Nat.sub_add_cancel hp,show (↑(i-1:ℕ)+1:ℝ) = i by
      rw [← Nat.cast_succ]; congr 1; omega,
    show b-(i-1)=b-i+1 by omega,show m-(i-1)=m-i+1 by omega,
    show (↑(n-b-(m-i+1):ℕ)+1:ℝ)=↑(n-b-(m-i):ℕ) by
      rw [← Nat.cast_succ]; congr 1; omega] at h
  rw [back,← mul_div_assoc,eq_div_iff (by positivity)]
  push_cast at h
  linarith only [h]

theorem right (hu : m+b ≤ n) (hi : i ≤ m) :
    hyper n m b (i+1) =
      hyper n m b i * ahead i (b-i) (m-i) (n-b-(m-i)) := by
  rw [ahead,← mul_div_assoc,eq_div_iff (by positivity)]
  linarith only [recurrence hu hi]

theorem three (hu : m+b ≤ n) (hp : 0 < i) (hi : i ≤ m) (hj : i ≤ b) :
    hyper n m b i * (1+back i (b-i) (m-i) (n-b-(m-i))+
      ahead i (b-i) (m-i) (n-b-(m-i))) ≤ 1 := by
  have hsum := total (show m ≤ n by omega) (show b ≤ n by omega)
  have ht := sum_le_sum_of_subset_of_nonneg (f:=hyper n m b)
    (show {i-1,i} ⊆ range (m+1) by simp [insert_subset_iff]; omega)
    (fun _ _ _ => nonneg _ _ _ _)
  rw [mul_add,mul_add,mul_one,← left hu hp hi hj,← right hu hi]
  rw [sum_insert (by simp; omega : i-1 ∉ ({i}:Finset ℕ)),sum_singleton,hsum] at ht
  rcases hi.eq_or_lt with h|h
  · subst m
    rw [show hyper n i b (i+1) = 0 by simp [hyper]]
    linarith only [ht]
  have hh := sum_le_sum_of_subset_of_nonneg (f:=hyper n m b)
    (show {i+1,i-1,i} ⊆ range (m+1) by simp [insert_subset_iff]; omega)
    (fun _ _ _ => nonneg _ _ _ _)
  rw [sum_insert (by simp; omega : i+1 ∉ ({i-1,i}:Finset ℕ)),sum_insert
    (by simp; omega : i-1 ∉ ({i}:Finset ℕ)),sum_singleton,hsum] at hh
  linarith only [hh]

def f (a : ℕ) := (a:ℝ)/(a+1:ℝ)

theorem f_mono : Monotone f := by
  intro x y h
  rw [f,f,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr h]

theorem product (a c d u : ℕ) : back a c d u * ahead a c d u = f a*f c*f d*f u := by
  unfold back ahead f
  field_simp

theorem via_product (h : 8/45 ≤ f a*f c*f d*f u) :
    21/25 ≤ back a c d u + ahead a c d u := by
  rw [← product] at h
  have h₁ : 0 ≤ back a c d u := by unfold back; positivity
  have h₂ : 0 ≤ ahead a c d u := by unfold ahead; positivity
  nlinarith only [sq_nonneg (back a c d u-ahead a c d u),h,h₁,h₂]

theorem via_back (ha : 2 ≤ a) (hc : c ≤ 1) (hu : a+d ≤ u+c) :
    21/25 ≤ back a c d u + ahead a c d u := by
  have hh : 0 ≤ ahead a c d u := by unfold ahead; positivity
  have hb : 1 ≤ back a c d u := by
    rw [back,one_le_div (by positivity)]
    have hu' : (d:ℝ)+1 ≤ u := by exact_mod_cast (show d+1 ≤ u by omega)
    exact mul_le_mul (by exact_mod_cast (show c+1 ≤ a by omega)) hu'
      (by positivity) (by positivity)
  linarith only [hh,hb]

theorem via_ahead (hu : u ≤ 3) (hcd : 8 ≤ c*d) :
    21/25 ≤ back 1 c d u + ahead 1 c d u := by
  have hh : 0 ≤ back 1 c d u := by unfold back; positivity
  have hb : 1 ≤ ahead 1 c d u := by
    rw [ahead,one_le_div (by positivity)]
    have hu' : (u:ℝ) ≤ 3 := by exact_mod_cast hu
    have hcd' : 8 ≤ c*(d:ℝ) := by exact_mod_cast hcd
    push_cast
    linarith only [hu',hcd']
  linarith only [hh,hb]

theorem mechanism (ha : 1 ≤ a) (hc : 3 ≤ a+c) (hd : 3 ≤ a+d)
    (hu : a+c ≤ u+d) (hv : a+d ≤ u+c) (hs : 7 ≤ a+c+d+u)
    (he : ¬(a=1 ∧ c=2 ∧ d=2 ∧ u ≤ 3)) :
    21/25 ≤ back a c d u + ahead a c d u := by
  have hm : a ≤ u := by omega
  by_cases hh : 2 ≤ a
  · by_cases h : c ≤ 1
    · exact via_back hh h hv
    by_cases h' : d ≤ 1
    · simpa only [back,ahead,mul_comm (d:ℝ),mul_comm ((d:ℝ)+1)] using via_back hh h' hu
    have hc' : 2 ≤ c := by omega
    have hd' : 2 ≤ d := by omega
    refine via_product (le_trans (b:=f 2*f 2*f 2*f 2) (by norm_num [f]) ?_)
    gcongr <;> first | exact f_mono (by omega) | unfold f; positivity
  have h₁ : a=1 := by omega
  subst a
  have hc' : 2 ≤ c := by omega
  have hd' : 2 ≤ d := by omega
  by_cases ht : 4 ≤ u
  · refine via_product (le_trans (b:=f 1*f 2*f 2*f 4) (by norm_num [f]) ?_)
    gcongr <;> first | exact f_mono (by omega) | unfold f; positivity
  by_cases hcd : 8 ≤ c*d
  · exact via_ahead (by omega) hcd
  have hsum : c+d ≤ 5 := by nlinarith
  have hor : (c=2 ∧ d=3) ∨ (c=3 ∧ d=2) := by omega
  have h₀ : 1 ≤ u := by omega
  rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases u <;> norm_num [back,ahead]

theorem peak (hn : 7 ≤ n) (hm : 3 ≤ m) (hb : 3 ≤ b) (hm' : 2*m ≤ n) (hb' : 2*b ≤ n)
    (hp : 0 < i) (hi : i ≤ m) : hyper n m b i ≤ 25/46 := by
  by_cases hj : i ≤ b
  · have hu : m+b ≤ n := by omega
    by_cases he : i=1 ∧ b-i=2 ∧ m-i=2 ∧ n-b-(m-i) ≤ 3
    · have hor : n=7 ∨ n=8 := by omega
      rw [show m=3 by omega,show b=3 by omega,he.1]
      rcases hor with rfl|rfl <;> norm_num [hyper,Nat.choose]
    have hh := mechanism (a:=i) (c:=b-i) (d:=m-i) (u:=n-b-(m-i))
      hp (by omega) (by omega) (by omega) (by omega) (by omega) he
    linarith only [mul_le_mul_of_nonneg_left hh (nonneg n m b i),three hu hp hi hj]
  norm_num [hyper,hi,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

theorem small_peak (hm : 3 ≤ m) (hm' : 2*m ≤ n) (hb : 0 < b) (hb' : 4*b < n)
    (hp : 0 < i) (hi : i ≤ m) : hyper n m b i ≤ 9/16 := by
  rcases le_or_gt 3 b with hh|hh
  · exact (peak (by omega) hm hh hm' (by omega) hp hi).trans (by norm_num)
  rw [transpose (by omega) (by omega)]
  interval_cases b
  · exact (one_le_half (by omega) hm' hp).trans (by norm_num)
  have h₁ : 9 ≤ n := by omega
  have hn : 1 < n := by omega
  by_cases hx : i ≤ 2
  · interval_cases i
    · refine (mass_one_le hn (by omega)).trans ?_
      have hv : 9 ≤ (n:ℝ) := by exact_mod_cast h₁
      rw [div_le_iff₀ (by linarith : 0 < 2*((n:ℝ)-1))]
      linarith
    exact (mass_two_le hn hm').trans (by norm_num)
  norm_num [hyper,hx]

theorem by_min (hb : b ≤ n) (hi : i ≤ m) :
    ∃ j ≤ m, hyper n m b i = hyper n m (min b (n-b)) j := by
  rcases le_total b (n-b) with h|h
  · exact ⟨i,hi,by rw [min_eq_left h]⟩
  exact ⟨m-i,Nat.sub_le _ _,by rw [min_eq_right h]; exact reflect hb hi⟩

end Margin.Atom
