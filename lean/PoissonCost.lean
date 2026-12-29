module

public import PoissonBend
public import Grid
public import ForestCharge
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-! Poisson comparison for the exact, discretely interpolated logarithmic cost. -/
noncomputable section
namespace Margin.Poisson
open Finset Real Set Rem Board OrderFour
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n j d b : ℕ} {x y a c t : ℝ}

def piece (j : ℕ) (t : ℝ) :=
  t * log t - t - log (j.factorial:ℝ) - (t-j)*log (j+1:ℝ)

def P (t : ℝ) := piece ⌊t⌋₊ t

theorem P_at (j : ℕ) : P j = -L j := by
  simp [P,piece,L]
  ring

theorem piece_end (j : ℕ) : piece j (j+1) = -L (j+1) := by
  rw [piece,L,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    log_mul (by positivity) (by positivity)]
  ring

theorem P_eq (hl : (j:ℝ) ≤ t) (hr : t ≤ j+1) : P t = piece j t := by
  rcases hr.eq_or_lt with he|he
  · subst t
    rw [piece_end,← Nat.cast_succ,P_at]
  rw [P,(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr ⟨hl,he⟩]

theorem F_eq (hm : 0 < m) (hn : m < n) (d : ℕ) :
    F m n d = P (p m n*d) + E (p m n) (q m n) (part m n d) d := by
  rcases Nat.eq_zero_or_pos d with hd|hd
  · simp [hd,P,piece,part,E,path,link]
  have hj := part_lt hm hn hd
  have hp := p_pos hm hn
  have hv : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have he := path_eq (Nat.cast_le (α:=ℝ) |>.mpr hj.le)
  have hj' := Nat.cast_lt (α:=ℝ) |>.mpr hj
  rw [F,slope_eq hj,E,he,score,← shape_nat hj.le,shape,Gamma_nat_eq_factorial (part m n d),
    P,← part,piece,link,log_mul hp.ne' hv.ne']
  linear_combination -d*log (q m n) * pq hn

theorem log_g_eq (hm : 0 < m) (hn : m < n) :
    log (g m n) = -L m + E (p m n) (q m n) m n := by
  rw [← F_full hm hn,F_eq hm hn,part,p_total hn,P_at,Nat.floor_natCast]

theorem log_g_lt (hm : 0 < m) (hn : m < n) :
    log (g m n) < -L m - log (q m n)/2 := by
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr (hm.trans hn)
  have hq := q_pos hn
  have hu : q m n < 1 := by linarith [pq hn,p_pos hm hn]
  have hh := R_lt (mul_pos hq hx) (mul_lt_of_lt_one_left hx hu)
  rw [log_g_eq hm hn,endpoint hq (pq hn) hx (p_total hn)]
  linarith

theorem log_g_upper (hm : 0 < m) (hn : m < n) :
    log (g m n) < -L m + p m n/(2*q m n) := by
  have hq := q_pos hn
  have he : 1 - (q m n)⁻¹ = -(p m n)/(q m n) := by
    field_simp
    linarith [pq hn]
  have ht := one_sub_inv_le_log_of_pos hq
  rw [he] at ht
  apply (log_g_lt hm hn).trans_le
  field_simp at ht ⊢
  linarith

theorem cost_le_P (hm : 0 < m) (hn : m < n) (hb : b ≤ n) :
    cost m n b ≤ P ((m:ℝ)-p m n*b) + L m := by
  rcases Nat.eq_zero_or_pos b with hh|hh
  · simp [hh,cost_zero hm hn,P_at]
  have hp := p_pos hm hn
  have ht := E_le hp (q_pos hn) (pq hn) (Nat.cast_pos.mpr (hm.trans hn)) (p_total hn)
    (Nat.cast_lt.mpr (show n-b < n by omega))
    (Nat.floor_le (mul_nonneg hp.le (Nat.cast_nonneg _))) (Nat.lt_floor_add_one _).le
  rw [cost,F_eq hm hn,log_g_eq hm hn,← p_total hn,← mul_sub,← Nat.cast_sub hb]
  unfold part
  linarith only [ht]

theorem L_succ (j : ℕ) :
    L (j+1) = (j+1:ℝ) - j*log (j+1:ℝ) + log (j.factorial:ℝ) := by
  have he := piece_end j
  unfold piece at he
  linarith only [he]

theorem L_step (j : ℕ) : L j < L (j+1) := by
  rw [L_succ,L]
  rcases Nat.eq_zero_or_pos j with hj|hj
  · norm_num [hj]
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hh := log_lt_sub_one_of_pos (show 0 < ((j:ℝ)+1)/j by positivity)
    (ne_of_gt (by rw [one_lt_div hp]; linarith))
  rw [log_div (by positivity) hp.ne'] at hh
  have he := mul_lt_mul_of_pos_right hh hp
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at he
  linarith only [he]

theorem L_mono : StrictMono L := strictMono_nat_of_lt_succ L_step

theorem L_le (m : ℕ) : L m ≤ m := by
  rw [L]
  have hc := Nat.factorial_le_pow m
  have ht := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr hc)
  rw [Nat.cast_pow,log_pow] at ht
  linarith only [ht]

end Margin.Poisson
