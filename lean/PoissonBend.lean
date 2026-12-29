module

public import ContinuousMass

@[expose] public section

/-! The binomial-to-Poisson discrepancy is convex between consecutive
integer means. The sum estimate below uses an exact telescoping difference. -/
noncomputable section
namespace Margin.Poisson
open Finset Real Set Rem Board
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n j d b : ℕ} {x y a c t : ℝ}


def link (j : ℕ) (x : ℝ) := log (x-j) - log x

def link₁ (j : ℕ) (x : ℝ) := 1/(x-j) - 1/x

def link₂ (j : ℕ) (x : ℝ) := 1/x^2 - 1/(x-j)^2

def path (j : ℕ) (x : ℝ) := ∑ i ∈ range j, link i x

def path₁ (j : ℕ) (x : ℝ) := ∑ i ∈ range j, link₁ i x

def path₂ (j : ℕ) (x : ℝ) := ∑ i ∈ range j, link₂ i x

theorem has_link (hj : (j:ℝ) < x) : HasDerivAt (link j) (link₁ j x) x :=
  have hp := (Nat.cast_nonneg j).trans_lt hj
  (((hasDerivAt_id' x).sub_const (j:ℝ)).log (sub_ne_zero.mpr hj.ne')).sub
    ((hasDerivAt_id' x).log hp.ne')

theorem has_link₁ (hj : (j:ℝ) < x) : HasDerivAt (link₁ j) (link₂ j x) x := by
  have hp := (Nat.cast_nonneg j).trans_lt hj
  have hc := hasDerivAt_const x (1:ℝ)
  convert (hc.div ((hasDerivAt_id' x).sub_const (j:ℝ)) (sub_ne_zero.mpr hj.ne')).sub
    (hc.div (hasDerivAt_id' x) hp.ne') using 1
  · rfl
  unfold link₂
  ring

theorem has_path (hj : (j:ℝ) < x) : HasDerivAt (path j) (path₁ j x) x :=
  HasDerivAt.fun_sum (A:=fun i => link i) (A':=fun i => link₁ i x) (u:=range j)
    fun _ hi => has_link ((Nat.cast_lt.mpr (mem_range.mp hi)).trans hj)

theorem has_path₁ (hj : (j:ℝ) < x) : HasDerivAt (path₁ j) (path₂ j x) x :=
  HasDerivAt.fun_sum (A:=fun i => link₁ i) (A':=fun i => link₂ i x) (u:=range j)
    fun _ hi => has_link₁ ((Nat.cast_lt.mpr (mem_range.mp hi)).trans hj)

theorem telescope (hj : (j:ℝ) < x) : -((j:ℝ)^2)/(x^2*(x-j)) ≤ path₂ j x := by
  induction j with
  | zero => simp [path₂]
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    have hv : (j:ℝ) < x := by linarith
    have hp := (Nat.cast_nonneg j).trans_lt hv
    have h₁ := sub_pos.mpr hv
    have h₂ := sub_pos.mpr hj
    rw [path₂,sum_range_succ,Nat.cast_succ,← path₂,link₂]
    refine le_trans ?_ (add_le_add_left (ih hv) _)
    field_simp
    linarith [sq_nonneg x]

def E (a c : ℝ) (j : ℕ) (x : ℝ) :=
  path j x + (a*x-j)*link j x + x*(c*log c + a)

def E₁ (a c : ℝ) (j : ℕ) (x : ℝ) :=
  path₁ j x + (a * link j x + (a*x-j)*link₁ j x) + (c*log c + a)

def E₂ (a : ℝ) (j : ℕ) (x : ℝ) :=
  path₂ j x + (2*a*link₁ j x + (a*x-j)*link₂ j x)

theorem has_E (hj : (j:ℝ) < x) : HasDerivAt (E a c j) (E₁ a c j x) x := by
  have hi := hasDerivAt_id' x
  convert ((has_path hj).add ((((hi.const_mul a).sub_const (j:ℝ))).mul (has_link hj))).add
    (hi.mul_const (c*log c+a)) using 1
  · rfl
  simp [E₁]

theorem has_E₁ (hj : (j:ℝ) < x) : HasDerivAt (E₁ a c j) (E₂ a j x) x := by
  have hi := hasDerivAt_id' x
  convert ((has_path₁ hj).add (((has_link hj).const_mul a).add
    (((hi.const_mul a).sub_const (j:ℝ)).mul (has_link₁ hj)))).add_const
    (c*log c+a) using 1
  · rfl
  unfold E₂
  ring

theorem E₂_nonneg (ha : a ≤ 1) (hj : (j:ℝ) < x) : 0 ≤ E₂ a j x := by
  have hp := (Nat.cast_nonneg j).trans_lt hj
  have h₁ := sub_pos.mpr hj
  rw [E₂,link₁,link₂]
  refine le_trans ?_ (add_le_add_left (telescope hj) _)
  field_simp
  linarith [mul_nonneg (mul_nonneg hp.le (sq_nonneg (j:ℝ))) (sub_nonneg.mpr ha)]

theorem has_E₂ (hj : (j:ℝ) < x) : HasDerivAt (deriv (E a c j)) (E₂ a j x) x :=
  (has_E₁ (a:=a) (c:=c) hj).congr_of_eventuallyEq
    ((eventually_gt_nhds hj).mono fun _ ht => (has_E ht).deriv)

theorem E_convex (c : ℝ) (j : ℕ) (ha : 0 < a) (hu : a < 1) :
    ConvexOn ℝ (Ici ((j:ℝ)/a)) (E a c j) := by
  have hpa (x : ℝ) (hx : (j:ℝ)/a < x) : (j:ℝ) < x :=
    (le_div_self (Nat.cast_nonneg _) ha hu.le).trans_lt hx
  refine convexOn_of_deriv2_nonneg (convex_Ici _) ?_ ?_ ?_ ?_
  · rcases Nat.eq_zero_or_pos j with he|he
    · subst j
      rw [show E a c 0 = fun t => t*(c*log c+a) by funext t; simp [E,path,link]]
      fun_prop
    · intro x hx
      have hx' : (j:ℝ)/a ≤ x := hx
      have hh : (j:ℝ) < (j:ℝ)/a := (lt_div_iff₀ ha).mpr
        (mul_lt_of_lt_one_right (Nat.cast_pos.mpr he) hu)
      exact (has_E (hh.trans_le hx')).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun _ h => (has_E (hpa _ h)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun _ h => (has_E₂ (hpa _ h)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    change 0 ≤ deriv (deriv (E a c j)) x
    rw [(has_E₂ (hpa _ hx)).deriv]
    exact E₂_nonneg hu.le (hpa _ hx)

theorem path_succ (j : ℕ) (x : ℝ) : path (j+1) x = path j x + link j x := by
  simp [path,sum_range_succ]

theorem path_eq (hj : (j:ℝ) ≤ x) :
    path j x = log (Gamma (x+1)) - log (Gamma (x-j+1)) - j*log x := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    have ht : 0 < x-j := by linarith
    rw [path_succ,ih (by linarith),Nat.cast_succ,link,
      show x-((j:ℝ)+1)+1 = x-j by ring,shift ht]
    ring

theorem endpoint (hc : 0 < c) (hs : a+c=1) (hx : 0 < x) (he : a*x=j) :
    E a c j x = -log c / 2 + (R x - R (c*x)) := by
  have hv : x-j=c*x := by rw [← he]; linear_combination -x*hs
  have hj : (j:ℝ) ≤ x := sub_nonneg.mp (hv.trans_gt (mul_pos hc hx)).le
  rw [E,he,sub_self,zero_mul,add_zero,path_eq hj,hv,← he,R,R,log_mul hc.ne' hx.ne']
  linear_combination (x - x*log x)*hs

theorem E_join (he : a*x = (j:ℝ)+1) :
    E a c j x = E a c (j+1) x := by
  rw [E,E,he,path_succ,Nat.cast_succ]
  ring

theorem first (ha : 0 < a) (hc : 0 < c) (hs : a+c=1) :
    0 ≤ E a c 1 (1/a) := by
  have hh := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hc) hc.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hc.ne'] at hh
  have he : a*(1/a) = (0:ℕ)+1 := by simp [ha.ne']
  rw [← E_join he]
  simpa [E,path,link] using mul_nonneg (show 0 ≤ 1/a by positivity)
    (show 0 ≤ c*log c+a by linarith)

theorem endpoint_le (ha : 0 < a) (hc : 0 < c) (hs : a+c=1) (hx : 0 < x)
    (hm : a*x=m) (hj : j ≤ m) : E a c j (j/a) ≤ E a c m x := by
  have hq : c ≤ 1 := by linarith
  have hi (i : ℕ) (hi : 0 < i) (him : i ≤ m) : E a c i (i/a) ≤ E a c m x := by
    have hi' : 0 < (i:ℝ)/a := by positivity
    have he : (i:ℝ)/a ≤ x := (div_le_iff₀ ha).mpr
      (by rw [mul_comm,hm]; exact Nat.cast_le.mpr him)
    rw [endpoint hc hs hi' (mul_div_cancel₀ _ ha.ne'),endpoint hc hs hx hm]
    exact add_le_add_right (scale hc hq hi' he) _
  rcases Nat.eq_zero_or_pos j with he|he
  · subst j
    have hp : 0 < m := Nat.cast_pos (α:=ℝ) |>.mp (hm ▸ mul_pos ha hx)
    simpa [show E a c 0 0 = 0 by simp [E,path]] using
      (first ha hc hs).trans (by simpa only [Nat.cast_one] using hi 1 (by decide) hp)
  exact hi j he hj

theorem E_le (ha : 0 < a) (hc : 0 < c) (hs : a+c=1) (hx : 0 < x)
    (hm : a*x=m) (hy : y < x) (hj : (j:ℝ) ≤ a*y) (ht : a*y ≤ j+1) :
    E a c j y ≤ E a c m x := by
  have hu : a < 1 := by linarith
  have hm' : j < m := Nat.cast_lt (α:=ℝ) |>.mp (by
    rw [← hm]
    exact hj.trans_lt (mul_lt_mul_of_pos_left hy ha))
  have hl : (j:ℝ)/a ≤ y := (div_le_iff₀ ha).mpr (by rwa [mul_comm])
  have hr : y ≤ (↑(j+1:ℕ):ℝ)/a := (le_div_iff₀ ha).mpr (by rwa [Nat.cast_succ,mul_comm])
  refine ((E_convex c j ha hu).le_max_of_mem_Icc self_mem_Ici (mem_Ici.mpr (hl.trans hr))
    ⟨hl,hr⟩).trans (max_le (endpoint_le ha hc hs hx hm hm'.le) ?_)
  rw [E_join (show a * ((↑(j+1:ℕ):ℝ)/a) = j+1 by rw [mul_div_cancel₀ _ ha.ne',Nat.cast_succ])]
  exact endpoint_le ha hc hs hx hm hm'

end Margin.Poisson
