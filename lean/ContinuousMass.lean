module

public import Interpolation
public import StirlingScale

@[expose] public section

/-! Gamma interpolation of the exact discrete cost. -/
noncomputable section
namespace Margin.Board
open Finset Real Set Rem Sample
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n d j b : ℕ} {x y a c : ℝ}

def shape (x t : ℝ) := log (Gamma (x+1)) - log (Gamma (t+1)) - log (Gamma (x-t+1))

def smooth (a c x : ℝ) :=
  shape x (a*x) + a*x*log a + (x-a*x)*log c

theorem shape_nat (hj : j ≤ d) : shape d j = log (d.choose j:ℝ) := by
  have hd := Nat.choose_mul_factorial_mul_factorial hj
  have hp : 0 < (d.choose j:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have e := congrArg (fun t : ℕ => log (t:ℝ)) hd
  simp only [Nat.cast_mul] at e
  rw [log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity)] at e
  rw [shape, ← Nat.cast_sub hj, Gamma_nat_eq_factorial,Gamma_nat_eq_factorial,
    Gamma_nat_eq_factorial]
  linarith

theorem smooth_at (hj : j ≤ d) (he : p m n * d = j) :
    smooth (p m n) (q m n) d = score m n d j := by
  rw [smooth,he,shape_nat hj,score]

theorem smooth_eq (ha : 0 < a) (hc : 0 < c) (hs : a+c=1) (hx : 0 < x) :
    smooth a c x + log (2*π*a*c*x)/2 = R x - R (a*x) - R (c*x) := by
  have he : x-a*x = c*x := by linear_combination -x * hs
  unfold smooth shape R
  rw [he,log_mul (by positivity) hx.ne',log_mul (by positivity) hc.ne',
      log_mul (by positivity) ha.ne',log_mul ha.ne' hx.ne',log_mul hc.ne' hx.ne']
  linear_combination (x - x*log x) * hs

theorem smooth_mono (ha : 0 < a) (hc : 0 < c) (hs : a+c=1)
    (hx : 0 < x) (hxy : x < y) :
    smooth a c x + log x / 2 < smooth a c y + log y / 2 := by
  have hy := hx.trans hxy
  have h₁ := smooth_eq ha hc hs hx
  have h₂ := smooth_eq ha hc hs hy
  rw [log_mul (by positivity) hx.ne'] at h₁
  rw [log_mul (by positivity) hy.ne'] at h₂
  linarith [scale ha (by linarith) hx hxy.le,R_lt (mul_pos hc hx) (mul_lt_mul_of_pos_left hxy hc)]

theorem g_lt (hm : 0 < m) (hn : m < n) :
    log (g m n) < -log (2*π*p m n*q m n*n)/2 := by
  have hp := p_pos hm hn
  have hq := q_pos hn
  have hv := Nat.cast_pos (α:=ℝ) |>.mpr (hm.trans hn)
  have he := smooth_eq hp hq (pq hn) hv
  rw [smooth_at hn.le (p_total hn),← log_g hm hn] at he
  have ha := R_lt (mul_pos hp hv) (mul_lt_of_lt_one_left hv (p_lt hn))
  linarith [R_pos (mul_pos hq hv)]

theorem interp_upper (hj : j < d) (h₁ : (j:ℝ) ≤ x) (h₂ : x ≤ j+1) :
    (1-(x-j))*score m n d j + (x-j)*score m n d (j+1) ≤
      shape d x + x * log (p m n) + ((d:ℝ)-x) * log (q m n) := by
  have hh : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
  have h (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :=
    convexOn_log_Gamma.2 (x:=u) (y:=v) hu hv (sub_nonneg.mpr (show x-j ≤ 1 by linarith))
      (sub_nonneg.mpr h₁) (show 1-(x-j)+(x-j)=1 by ring)
  have h₃ := h (j+1) (j+1+1) (by positivity) (by positivity)
  have h₄ := h (d-j+1) (d-(j+1)+1) (by linarith) (by linarith)
  simp only [smul_eq_mul,Function.comp_apply] at h₃ h₄
  rw [show (1-(x-j))*((j:ℝ)+1)+(x-j)*(j+1+1) = x+1 by ring] at h₃
  rw [show (1-(x-j))*((d:ℝ)-j+1)+(x-j)*(d-(j+1)+1) = d-x+1 by ring] at h₄
  rw [score,score,← shape_nat hj.le,← shape_nat hj]
  unfold shape
  push_cast
  linarith only [h₃,h₄]

theorem F_le (hm : 0 < m) (hn : m < n) (hd : 0 < d) :
    F m n d ≤ smooth (p m n) (q m n) d := by
  have hu := interp_upper (m:=m) (n:=n) (part_lt hm hn hd)
    (Nat.floor_le (mul_nonneg (p_pos hm hn).le (Nat.cast_nonneg _)))
    (Nat.lt_floor_add_one _).le
  rw [F,slope,smooth]
  linarith only [hu]

theorem cost_lt (hm : 0 < m) (hn : m < n) (hb : 0 < b) (hd : b < n) :
    cost m n b < -log (1-(b:ℝ)/n)/2 := by
  have hv := Nat.cast_pos (α:=ℝ) |>.mpr (hm.trans hn)
  have h₁ := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.sub_pos_of_lt hd)
  have he := smooth_mono (p_pos hm hn) (q_pos hn) (pq hn)
    h₁ (Nat.cast_lt.mpr (show n-b < n by omega))
  rw [smooth_at hn.le (p_total hn),← log_g hm hn] at he
  rw [cost,show 1-(b:ℝ)/n = (↑(n-b:ℕ):ℝ)/n by rw [Nat.cast_sub hd.le,sub_div,
    div_self hv.ne'], log_div h₁.ne' hv.ne']
  linarith only [he,F_le hm hn (Nat.sub_pos_of_lt hd)]

theorem cost_le (hm : 0 < m) (hn : m < n) (hd : b < n) :
    cost m n b ≤ -log (1-(b:ℝ)/n)/2 := by
  rcases Nat.eq_zero_or_pos b with h|h
  · simp [h,cost_zero hm hn]
  exact (cost_lt hm hn h hd).le

end Margin.Board
