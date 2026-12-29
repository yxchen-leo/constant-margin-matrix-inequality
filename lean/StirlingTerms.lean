module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Finite Stirling differences, including convexity in the logarithmic scale. -/
noncomputable section
namespace Margin.Rem
open Finset Real Set
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {x y z : ℝ}

def low (u : ℝ) := log (1+u) - u/(1+u) - (u/(1+u))^2 / 2

def high (u : ℝ) := u - u^2/(2*(1+u)) - log (1+u)

theorem low' (hx : 0 < x) : HasDerivAt low (x^2/(1+x)^3) x := by
  have hp : 0 < 1+x := by positivity
  have h := (hasDerivAt_id' x).const_add (1:ℝ)
  have hi := (hasDerivAt_id' x).div h hp.ne'
  convert ((h.log hp.ne').sub hi).sub ((hi.pow 2).div_const 2) using 1
  · rfl
  simp only [Pi.div_apply,pow_one,Nat.reduceSub,Nat.cast_ofNat]
  field_simp
  ring

theorem high' (hx : 0 < x) : HasDerivAt high (x^2/(2*(1+x)^2)) x := by
  have hp : 0 < 1+x := by positivity
  have h := (hasDerivAt_id' x).const_add (1:ℝ)
  convert ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div
    (h.const_mul 2) (by change 2 * (1+x) ≠ 0; positivity))).sub (h.log hp.ne') using 1
  · rfl
  simp only [Pi.pow_apply,pow_one,Nat.reduceSub,Nat.cast_ofNat]
  field_simp
  ring

theorem low_pos (hx : 0 < x) : 0 < low x := by
  have h : StrictMonoOn low (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · unfold low
      exact fun u hu => by
        have : 0 ≤ u := hu
        fun_prop (disch := positivity)
    · rw [interior_Ici]
      intro u hu
      rw [(low' (mem_Ioi.mp hu)).deriv]
      have := mem_Ioi.mp hu
      positivity
  simpa [show low 0 = 0 by simp [low]] using h self_mem_Ici (mem_Ici.mpr hx.le) hx

theorem high_pos (hx : 0 < x) : 0 < high x := by
  have h : StrictMonoOn high (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · unfold high
      exact fun u hu => by
        have : 0 ≤ u := hu
        fun_prop (disch := positivity)
    · rw [interior_Ici]
      intro u hu
      rw [(high' (mem_Ioi.mp hu)).deriv]
      have := mem_Ioi.mp hu
      positivity
  simpa [show high 0 = 0 by simp [high]] using h self_mem_Ici (mem_Ici.mpr hx.le) hx

def D (x : ℝ) := (x+1/2) * (log (x+1)-log x) - 1

def D₁ (x : ℝ) := log (x+1) - log x - (x+1/2)/(x*(x+1))

def D₂ (x : ℝ) := 1 / (2*x^2*(x+1)^2)

def J (x : ℝ) := log (x+1) - log x - 1/(x+1) - 1/(2*(x+1)^2)

theorem hasD (hx : 0 < x) : HasDerivAt D (D₁ x) x := by
  have hi := hasDerivAt_id' x
  have hv := hi.add_const 1
  convert (((hi.add_const (1/2)).mul ((hv.log (by dsimp; positivity)).sub
    (hi.log hx.ne'))).sub_const 1) using 1
  · rfl
  simp only [Pi.sub_apply]
  unfold D₁
  field_simp
  ring

theorem hasD₁ (hx : 0 < x) : HasDerivAt D₁ (D₂ x) x := by
  have hi := hasDerivAt_id' x
  have hv := hi.add_const 1
  convert (((hv.log (by dsimp; positivity)).sub (hi.log hx.ne')).sub
    ((hi.add_const (1/2)).div (hi.mul hv) (by dsimp; positivity))) using 1
  · rfl
  simp only [Pi.mul_apply]
  unfold D₂
  field_simp
  ring

theorem D₁_neg (hx : 0 < x) : D₁ x < 0 := by
  have h := high_pos (show 0 < 1/x by positivity)
  unfold high at h
  rw [show 1+1/x = (x+1)/x by field_simp, log_div (by positivity) hx.ne'] at h
  rw [D₁,sub_neg]
  have he : 1/x - (1/x)^2/(2*((x+1)/x)) = (x+1/2)/(x*(x+1)) := by field_simp; ring
  linarith

theorem J_pos (hx : 0 < x) : 0 < J x := by
  have h := low_pos (show 0 < 1/x by positivity)
  unfold low at h
  rw [show 1+1/x = (x+1)/x by field_simp, log_div (by positivity) hx.ne',
      show 1/x / ((x+1)/x) = 1/(x+1) by field_simp] at h
  unfold J
  convert h using 1
  field_simp

theorem J_eq (hx : 0 < x) : J x = D₁ x + x * D₂ x := by
  unfold J D₁ D₂
  field_simp
  ring

theorem J_desc (hx : 0 < x) : J (x+1) + D₂ (x+1) ≤ J x := by
  have h := Real.one_sub_inv_le_log_of_pos
    (show 0 < (x+1)^2 / (x * (x+1+1)) by positivity)
  rw [log_div (by positivity) (by positivity),log_pow,log_mul hx.ne' (by positivity)] at h
  push_cast at h
  have he : 1 - ((x+1)^2 / (x * (x+1+1)))⁻¹ = 1/(x+1)^2 := by field_simp; ring
  rw [he] at h
  unfold J D₂
  have hh : 1/(x+1)+1/(2*(x+1)^2) - 1/(x+1+1)-1/(2*(x+1+1)^2)
      + 1/(2*(x+1)^2*(x+1+1)^2) = 1/(x+1)^2 := by field_simp; ring
  linarith

def U : ℕ → ℝ → ℝ
  | 0, _ => 0
  | r+1, x => D x + U r (x+1)

def V : ℕ → ℝ → ℝ
  | 0, _ => 0
  | r+1, x => D₁ x + V r (x+1)

def W : ℕ → ℝ → ℝ
  | 0, _ => 0
  | r+1, x => D₂ x + W r (x+1)

theorem hasU (hx : 0 < x) (r : ℕ) : HasDerivAt (U r) (V r x) x := by
  induction r generalizing x with
  | zero => exact hasDerivAt_const _ _
  | succ r ih =>
    have ha := (ih (show 0 < x+1 by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at ha
    exact (hasD hx).add ha

theorem hasV (hx : 0 < x) (r : ℕ) : HasDerivAt (V r) (W r x) x := by
  induction r generalizing x with
  | zero => exact hasDerivAt_const _ _
  | succ r ih =>
    have ha := (ih (show 0 < x+1 by positivity)).comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at ha
    exact (hasD₁ hx).add ha

theorem W_lt (hx : 0 < x) (r : ℕ) : W r (x+1) < J x := by
  induction r generalizing x with
  | zero => exact J_pos hx
  | succ r ih =>
    rw [W]
    linarith [J_desc hx,ih (show 0 < x+1 by positivity)]

theorem log_scale (hx : 0 < x) (r : ℕ) : 0 ≤ V r x + x * W r x := by
  induction r generalizing x with
  | zero => simp [V,W]
  | succ r ih =>
    rw [V,W]
    linarith [J_eq hx,W_lt hx r,ih (show 0 < x+1 by positivity)]

theorem D_anti : StrictAntiOn D (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ hx => (hasD hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx
  rw [(hasD hx).deriv]
  exact D₁_neg hx

theorem U_le (hx : 0 < x) (hxy : x ≤ y) (r : ℕ) : U r y ≤ U r x := by
  induction r generalizing x y with
  | zero => exact le_rfl
  | succ r ih =>
    rw [U,U]
    exact add_le_add (D_anti.antitoneOn hx (hx.trans_le hxy) hxy)
      (ih (by positivity) (by linarith))

theorem mono_V (r : ℕ) : MonotoneOn (fun x => x * V r x) (Ioi 0) := by
  have h (x : ℝ) (hx : 0 < x) := (hasDerivAt_id' x).mul (hasV hx r)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun _ hx =>
    (h _ hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun _ hx => (h _ hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    erw [(h _ hx).deriv,one_mul]
    exact log_scale hx r

theorem mono_U (r : ℕ) (hz : 0 < z) (hz' : z ≤ 1) :
    MonotoneOn (fun x => U r x - U r (z*x)) (Ioi 0) := by
  have h (x : ℝ) (hx : 0 < x) := (hasU hx r).sub
    ((hasU (mul_pos hz hx) r).comp x ((hasDerivAt_id' x).const_mul z))
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun _ hx =>
    (h _ hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun _ hx => (h _ hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    have hp : 0 < x := hx
    erw [(h _ hx).deriv,mul_one]
    have he := mono_V r (mul_pos hz hp) hp (mul_le_of_le_one_left hp.le hz')
    apply nonneg_of_mul_nonneg_left _ hp
    linarith

end Margin.Rem
