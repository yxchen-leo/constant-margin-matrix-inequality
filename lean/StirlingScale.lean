module

public import StirlingTerms

@[expose] public section

/-! Stirling's remainder on the full positive real axis, by telescoping and
the Bohr–Mollerup sequence. No improper-integral differentiations are needed. -/
noncomputable section
namespace Margin.Rem
open Real Finset Filter Set Stirling Real.BohrMollerup
set_option autoImplicit false
set_option maxHeartbeats 750000

open scoped Topology
variable {x y z : ℝ}

def R (x : ℝ) := log (Gamma (x+1)) - (x+1/2) * log x + x - log (2*π) / 2

theorem shift {t : ℝ} (ht : 0 < t) :
    log (Gamma (t+1)) = log (Gamma t) + log t := by
  rw [Gamma_add_one ht.ne',log_mul ht.ne' (Gamma_pos_of_pos ht).ne', add_comm]

theorem diff (hx : 0 < x) : R x - R (x+1) = D x := by
  rw [R,R,D,shift (show 0 < x+1 by positivity)]
  ring

theorem eq_U (hx : 0 < x) (r : ℕ) : U r x = R x - R (x+r) := by
  induction r generalizing x with
  | zero => simp [U]
  | succ r ih =>
    rw [U,← diff hx,ih (by positivity),Nat.cast_succ,show x+1+r = x+(r+1:ℝ) by ring]
    ring

theorem nat_limit : Tendsto (fun r : ℕ => R r) atTop (𝓝 0) := by
  have ht := (tendsto_stirlingSeq_sqrt_pi.log (sqrt_pos.mpr pi_pos).ne').sub_const (log √π)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [R,Gamma_nat_eq_factorial,log_stirlingSeq_formula,log_sqrt pi_pos.le,
    log_mul (by norm_num) hr'.ne',log_div hr'.ne' (exp_pos _).ne',log_exp,
    log_mul (by norm_num) pi_pos.ne']
  ring

theorem log_offset (hx : 0 < x) :
    Tendsto (fun r : ℕ => (x + r + 1/2) * log ((x+r)/r)) atTop (𝓝 x) := by
  have hl : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hu := hl.add (tendsto_const_div_atTop_nhds_zero_nat ((x+1/2)*x))
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have h := one_sub_inv_le_log_of_pos (show 0 < (x+r)/r by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x+r+1/2))
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have h := log_le_sub_one_of_pos (show 0 < (x+r)/r by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ x+r+1/2)) ?_
    field_simp
    linarith

theorem shift_limit (hx : 0 < x) :
    Tendsto (fun r : ℕ => R (x+r)) atTop (𝓝 0) := by
  have ht := (((nat_limit.add_const (log (Gamma x))).sub (tendsto_log_gamma hx)).add_const x).sub
    (log_offset hx)
  rw [zero_add,sub_self,zero_add,sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have he := f_add_nat_eq (f:=fun t => log (Gamma t)) (fun {_} h => shift h) hx (r+1)
  rw [Nat.cast_succ,← add_assoc] at he
  rw [R,R,Gamma_nat_eq_factorial,he,logGammaSeq,log_div (by positivity) hr'.ne']
  ring

theorem U_limit (hx : 0 < x) : Tendsto (fun r => U r x) atTop (𝓝 (R x)) := by
  have h := tendsto_const_nhds (x:=R x) |>.sub (shift_limit hx)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun r => (eq_U hx r).symm)

theorem R_le (hx : 0 < x) (hxy : x ≤ y) : R y ≤ R x :=
  le_of_tendsto_of_tendsto (U_limit (hx.trans_le hxy)) (U_limit hx)
    (Eventually.of_forall (U_le hx hxy))

theorem R_lt (hx : 0 < x) (hxy : x < y) : R y < R x := by
  have hy := hx.trans hxy
  have hd := D_anti hx hy hxy
  rw [← diff hx,← diff hy] at hd
  linarith [R_le (show 0 < x+1 by positivity) (add_le_add_left hxy.le 1)]

theorem R_nonneg (hx : 0 < x) : 0 ≤ R x :=
  le_of_tendsto (shift_limit hx) (Eventually.of_forall fun r => R_le hx (by simp))

theorem R_pos (hx : 0 < x) : 0 < R x :=
  (R_nonneg (show 0 < x+1 by positivity)).trans_lt (R_lt hx (by linarith))

/-- The logarithmic-scale consequence used at the Poisson interpolation endpoints. -/
theorem scale (hz : 0 < z) (hz' : z ≤ 1) (hx : 0 < x) (hxy : x ≤ y) :
    R x - R (z*x) ≤ R y - R (z*y) :=
  have hy := hx.trans_le hxy
  le_of_tendsto_of_tendsto ((U_limit hx).sub (U_limit (mul_pos hz hx)))
    ((U_limit hy).sub (U_limit (mul_pos hz hy)))
    (Eventually.of_forall fun r => mono_U r hz hz' hx hy hxy)

end Margin.Rem
