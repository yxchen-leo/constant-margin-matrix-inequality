module

public import Interpolation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! Elementary bounds on single hypergeometric masses, with explicit
conventions outside the support. -/
noncomputable section
namespace Margin.Atom
open Finset Real Sample Board
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n b i j a c d u : ℕ}


theorem nonneg (n m b i : ℕ) : 0 ≤ hyper n m b i := by
  rw [hyper]
  split <;> positivity

theorem total (hm : m ≤ n) (hb : b ≤ n) : ∑ i ∈ range (m+1), hyper n m b i = 1 := by
  have h (i : ℕ) (hi : i ∈ range (m+1)) :
      hyper n m b i = (↑(b.choose i * (n-b).choose (m-i):ℕ):ℝ) / n.choose m := by
    rw [hyper,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.cast_mul]
  have hh := Nat.add_choose_eq b (n-b) m
  rw [Nat.add_sub_of_le hb,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => b.choose i * (n-b).choose j)] at hh
  rw [sum_congr rfl h,← sum_div,← Nat.cast_sum,← hh,
    div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')]

theorem reflect (hb : b ≤ n) (hi : i ≤ m) :
    hyper n m b i = hyper n m (n-b) (m-i) := by
  rw [hyper,hyper,ite_eq_left hi,ite_eq_left (Nat.sub_le _ _),Nat.sub_sub_self hb,
    Nat.sub_sub_self hi,mul_comm]

theorem choose_swap (n i j : ℕ) :
    n.choose i * (n-i).choose j = n.choose j * (n-j).choose i := by
  have h₁ := Nat.choose_mul (n:=n) (k:=i+j) (s:=i) (by omega)
  have h₂ := Nat.choose_mul (n:=n) (k:=i+j) (s:=j) (by omega)
  rw [Nat.add_sub_cancel_left] at h₁
  rw [Nat.add_sub_cancel] at h₂
  rw [← h₁,← h₂,show (i+j).choose i=(i+j).choose j from by
    simpa using Nat.choose_symm (show j ≤ i+j by omega)]

theorem transpose (hm : m ≤ n) (hb : b ≤ n) (i : ℕ) :
    hyper n m b i = hyper n b m i := by
  by_cases hi : i ≤ m
  · by_cases hj : i ≤ b
    · rw [hyper,ite_eq_left hi,hyper,ite_eq_left hj,div_eq_div_iff
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne')]
      have h : n.choose b * b.choose i * (n-b).choose (m-i) =
          n.choose m * m.choose i * (n-m).choose (b-i) := by
        rw [Nat.choose_mul hj,Nat.choose_mul hi,mul_assoc,mul_assoc,← show n-i-(b-i)=n-b by omega,
          choose_swap,show n-i-(m-i)=n-m by omega]
      rw [mul_comm _ (n.choose b:ℝ),mul_comm _ (n.choose m:ℝ),← mul_assoc,← mul_assoc]
      exact_mod_cast h
    simp [hyper,hi,hj,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
  simp [hyper,hi,Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

theorem ratio_step :
    (b.choose (i+1):ℝ) / n.choose (i+1) =
      ((b.choose i:ℝ) / n.choose i) * ((↑(b-i:ℕ):ℝ) / (↑(n-i:ℕ):ℝ)) := by
  have h (r : ℕ) : (r.choose (i+1):ℝ) =
      (r.choose i:ℝ) * (↑(r-i:ℕ):ℝ) / (i+1:ℝ) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.choose_succ_right_eq r i
  rw [h,h,div_div_div_cancel_right₀ (by positivity),div_mul_div_comm]

theorem sample_le (hn : 0 < n) (hb : b ≤ n) (hm : m ≤ n) :
    (b.choose m:ℝ)/n.choose m ≤ ((b:ℝ)/n)^m := by
  induction m with
  | zero => simp
  | succ i ih =>
    by_cases hi : i ≤ b
    · rw [ratio_step,pow_succ]
      have hv : 0 < (n:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hm)
      apply mul_le_mul (ih (by omega)) _ (by positivity) (by positivity)
      rw [Nat.cast_sub hi,Nat.cast_sub (Nat.le_of_succ_le hm),div_le_div_iff₀ hv (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hb)
        (Nat.cast_nonneg (α:=ℝ) i)]
    rw [Nat.choose_eq_zero_of_lt (show b < i+1 by omega),Nat.cast_zero,zero_div]
    positivity

theorem sample_lt (hb : b < n) (hp : 0 < b) (hm : 2 ≤ m) (hu : m ≤ n) :
    (b.choose m:ℝ)/n.choose m < ((b:ℝ)/n)^m := by
  have hn := hp.trans hb
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  by_cases hi : i < b
  · have hv : 0 < (n:ℝ)-i := sub_pos.mpr (Nat.cast_lt.mpr hu)
    have hx := sample_le hn hb.le (Nat.le_of_succ_le hu)
    rw [ratio_step,pow_succ]
    refine (mul_le_mul_of_nonneg_right hx (by positivity :
      0 ≤ (↑(b-i:ℕ):ℝ) / (↑(n-i:ℕ):ℝ))).trans_lt (mul_lt_mul_of_pos_left ?_ (by positivity))
    rw [Nat.cast_sub hi.le,Nat.cast_sub (Nat.le_of_succ_le hu),div_lt_div_iff₀ hv (by positivity)]
    linarith only [mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr hb)
      (Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < i by omega))]
  rw [Nat.choose_eq_zero_of_lt (show b < i+1 by omega),Nat.cast_zero,zero_div]
  positivity

theorem h_zero (hb : b ≤ n) (hm : m ≤ n) (hn : 0 < n) :
    hyper n m b 0 ≤ (1-(b:ℝ)/n)^m := by
  simpa [hyper,Nat.cast_sub hb,sub_div,div_self (Nat.cast_ne_zero (R:=ℝ) |>.mpr hn.ne')]
    using sample_le hn (Nat.sub_le n b) hm

theorem h_zero_lt (hp : 0 < b) (hb : b < n) (hm : 2 ≤ m) (hu : m ≤ n) :
    hyper n m b 0 < (1-(b:ℝ)/n)^m := by
  have hn := hp.trans hb
  simpa [hyper,Nat.cast_sub hb.le,sub_div,div_self (Nat.cast_ne_zero (R:=ℝ) |>.mpr hn.ne')]
    using sample_lt (show n-b < n by omega) (Nat.sub_pos_of_lt hb) hm hu

theorem mixed_lt (hm : 0 < m) (hb : 0 < b) (hu : m+b ≤ n) {i : ℕ} (hi : i ≤ m) :
    hyper n m b i < 1 := by
  have hp := hyper_pos (n:=n) (r:=m) (b:=b) (j:=0) (by omega) (by omega)
    (by omega) (by omega)
  have hq := hyper_pos (n:=n) (r:=m) (b:=b) (j:=1) (by omega) (by omega)
    (by omega) (by omega)
  have h := sum_erase_add (range (m+1)) (hyper n m b) (mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [total (by omega : m ≤ n) (by omega : b ≤ n)] at h
  have hh : 0 < ∑ j ∈ (range (m+1)).erase i, hyper n m b j := by
    apply sum_pos' (fun j _ => nonneg n m b j)
    by_cases he : i=0
    · exact ⟨1,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,hq⟩
    exact ⟨0,mem_erase.mpr ⟨Ne.symm he,mem_range.mpr (by omega)⟩,hp⟩
  linarith only [h,hh]

theorem two_denom (hn : 1 ≤ n) : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 := by
  have hh := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at hh
  rw [eq_div_iff (by norm_num),← Nat.cast_one (R:=ℝ),← Nat.cast_sub hn]
  exact_mod_cast hh

theorem mass_one (hn : 1 < n) (hb : b ≤ n) :
    hyper n 2 b 1 = 2*b*((n:ℝ)-b)/(n*(n-1:ℝ)) := by
  rw [hyper,ite_eq_left (by decide : 1 ≤ 2),Nat.choose_one_right,show 2-1=1 by rfl,
    Nat.choose_one_right,Nat.cast_sub hb,two_denom hn.le,div_div_eq_mul_div]
  ring

theorem mass_one_le (hn : 1 < n) (hb : b ≤ n) :
    hyper n 2 b 1 ≤ (n:ℝ)/(2*((n:ℝ)-1)) := by
  have hv : (1:ℝ) < n := by exact_mod_cast hn
  have hh := sub_pos.mpr hv
  have ha : 0 < (n:ℝ) := by linarith
  rw [mass_one hn hb]
  field_simp
  linarith only [sq_nonneg ((n:ℝ)-2*b)]

theorem mass_two_le (hn : 1 < n) (hb : 2*b ≤ n) :
    hyper n 2 b 2 ≤ 1/4 := by
  have hv : (1:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (n:ℝ) := by linarith
  have hh : (b:ℝ)/n ≤ 1/2 :=
    (div_le_iff₀ hx).mpr (by linarith only [show 2*(b:ℝ) ≤ n by exact_mod_cast hb])
  simpa [hyper] using (sample_le (by omega : 0 < n) (by omega : b ≤ n)
    (by omega : 2 ≤ n)).trans (show ((b:ℝ)/n)^2 ≤ 1/4 by
      nlinarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) b) hx.le])

theorem one_one (n b : ℕ) : hyper n 1 b 1 = (b:ℝ)/n := by simp [hyper]

theorem one_le (hn : 0 < n) (hb : 2*b ≤ n) (hi : i ≤ 1) :
    hyper n 1 b i ≤ 1-(b:ℝ)/n := by
  have ht : (b:ℝ)/n ≤ 1/2 := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    (by linarith only [show 2*(b:ℝ) ≤ n by exact_mod_cast hb])
  interval_cases i
  · simpa only [pow_one] using h_zero (b:=b) (by omega) (show 1 ≤ n by omega) hn
  rw [one_one]
  linarith only [ht]

theorem one_le_half (hn : 0 < n) (hb : 2*b ≤ n) (hi : 0 < i) :
    hyper n 1 b i ≤ 1/2 := by
  by_cases h : i = 1
  · rw [h,one_one]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (by linarith only [show 2*(b:ℝ) ≤ n by exact_mod_cast hb])
  norm_num [hyper,show ¬ i ≤ 1 by omega]

end Margin.Atom
