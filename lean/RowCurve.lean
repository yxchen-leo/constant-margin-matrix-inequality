module

public import PoissonCost

@[expose] public section

/-! Curvature of the scaled row score, with a direct logarithmic bound
at the truncated corners. We use the coordinate u = m b/N. -/
noncomputable section
namespace Margin.Poisson
open Finset Real Set Rem Board OrderFour
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n j d b : ℕ} {x y a c t : ℝ}


def H (m j : ℕ) (t : ℝ) := ((m:ℝ)^2 + 3*t^2) * (piece j t + L m)

def H₁ (m j : ℕ) (t : ℝ) := 6*t*(piece j t + L m) +
  ((m:ℝ)^2 + 3*t^2) * (log t - log (j+1:ℝ))

def H₂ (m j : ℕ) (t : ℝ) :=
  6*L m - 6*log (j.factorial:ℝ) + 6*j*log (j+1:ℝ)
    - 3*t + (m:ℝ)^2/t + 18*t*(log t-log (j+1:ℝ))

theorem has_piece (ht : 0 < t) (j : ℕ) :
    HasDerivAt (piece j) (log t - log (j+1:ℝ)) t := by
  have hi := hasDerivAt_id' t
  convert (((hasDerivAt_mul_log ht.ne').sub hi).sub_const (log (j.factorial:ℝ))).sub
    ((hi.sub_const (j:ℝ)).mul_const (log (j+1:ℝ))) using 1
  · rfl
  ring

theorem has_weight (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (m:ℝ)^2+3*x^2) (6*t) t := by
  convert (((hasDerivAt_id' t).pow 2).const_mul 3).const_add ((m:ℝ)^2) using 1
  norm_num
  ring

theorem has_H (ht : 0 < t) (m j : ℕ) : HasDerivAt (H m j) (H₁ m j t) t :=
  (has_weight m t).mul ((has_piece ht j).add_const (L m))

theorem has_H₁ (ht : 0 < t) (m j : ℕ) : HasDerivAt (H₁ m j) (H₂ m j t) t := by
  have hi := hasDerivAt_id' t
  convert (((hi.const_mul 6).mul ((has_piece ht j).add_const (L m))).add
    ((has_weight m t).mul ((hi.log ht.ne').sub_const (log (j+1:ℝ))))) using 1
  · rfl
  unfold H₂ piece
  field_simp
  ring

theorem tangent (ht : 0 < t) (ha : 0 < a) :
    (1-log 2)*t - a/2 ≤ t*(log t - log a) := by
  have h := log_le_sub_one_of_pos (show 0 < a/(2*t) by positivity)
  rw [log_div ha.ne' (by positivity),log_mul (by norm_num) ht.ne'] at h
  have he := mul_le_mul_of_nonneg_right h ht.le
  rw [sub_mul,sub_mul,show a/(2*t)*t = a/2 by field_simp] at he
  linarith only [he]

theorem H₂_pos (hj : j < m) (ht : 0 < t) : 0 < H₂ m j t := by
  have hL := L_mono.monotone hj
  rw [L_succ] at hL
  have h₁ : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  have h₂ := ForestCharge.curvature _ _ _ _ h₁ ht (show log 2 ≤ 7/10 by linarith [log_two_lt_d9])
  have h₃ := tangent ht (show 0 < (j:ℝ)+1 by positivity)
  rw [H₂]
  linarith only [h₃,h₂,hL]

theorem H_convex (hj : j < m) : ConvexOn ℝ (Ici 0) (H m j) := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv (H m j)) (H₂ m j x) x :=
    (has_H₁ hx m j).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono fun _ hu => (has_H hu m j).deriv)
  refine convexOn_of_deriv2_nonneg (convex_Ici _) ?_ ?_ ?_ ?_
  · unfold H piece
    fun_prop
  · rw [interior_Ici]
    exact fun _ hx => (has_H hx m j).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    change 0 ≤ deriv (deriv (H m j)) x
    rw [(hd x hx).deriv]
    exact (H₂_pos hj hx).le

def G (m : ℕ) (x : ℝ) :=
  (1+3*(1-x/m)^2) * (P ((m:ℝ)-x) + L m)

theorem G_zero (m : ℕ) : G m 0 = 0 := by simp [G,P_at]

theorem G_grid (ha : b ≤ m) : G m b = gridTerm m b := by
  rw [G,← Nat.cast_sub ha,P_at,gridTerm]
  ring

theorem G_H (hj : j < m) (hl : (j:ℝ) ≤ x) (hr : x ≤ j+1) :
    (m:ℝ)^2 * G m x = H m (m-j-1) (m-x) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_le j |>.trans_lt hj)
  have hh : (↑(m-j-1:ℕ):ℝ) = (m:ℝ)-j-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m-j),Nat.cast_one,Nat.cast_sub hj.le]
  rw [G,H,P_eq (j:=m-j-1) (by linarith) (by linarith)]
  field_simp

theorem G_convex (hj : j < m) : ConvexOn ℝ (Icc (j:ℝ) (j+1)) (G m) := by
  have hm := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_le j |>.trans_lt hj)
  have hh : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv r s hr hs he
  obtain ⟨hu₁,hu₂⟩ := hu
  obtain ⟨hv₁,hv₂⟩ := hv
  have h := (H_convex (show m-j-1 < m by omega)).2
    (x:=m-u) (y:=m-v) (by exact mem_Ici.mpr (by linarith))
    (by exact mem_Ici.mpr (by linarith)) hr hs he
  have hw := (convex_Icc (𝕜:=ℝ) (j:ℝ) (j+1)) ⟨hu₁,hu₂⟩ ⟨hv₁,hv₂⟩ hr hs he
  simp only [smul_eq_mul] at h hw ⊢
  rw [show r*(m-u)+s*(m-v)=(m:ℝ)-(r*u+s*v) by linear_combination (m:ℝ)*he,
    ← G_H hj hu₁ hu₂,← G_H hj hv₁ hv₂,← G_H hj hw.1 hw.2] at h
  exact le_of_mul_le_mul_left (by linarith only [h]) (pow_pos hm 2)

theorem G_trunc (hm : 0 < m) (ha : 0 < a) (hu : a ≤ 1) :
    G m ((m:ℝ)-a) ≤ L m - a*(1-log a)+3*a^2 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : P a = a * log a - a := by
    rw [P_eq (j:=0) (by simpa using ha.le) (by simpa using hu)]
    simp [piece]
  rw [G,sub_sub_cancel,hc,
    show 1-((m:ℝ)-a)/m=a/m by field_simp; ring]
  have hl : a*log a - a + L m ≤ (m:ℝ)^2 := by
    nlinarith [L_le m,log_nonpos ha.le hu]
  have h := mul_le_mul_of_nonneg_left hl (sq_nonneg (a/m))
  rw [div_pow,div_mul_cancel₀ _ (pow_pos hp 2).ne',← div_pow] at h
  linarith only [h]

theorem G_small (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    G m a ≤ 4*a^2 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hv : 0 < (m:ℝ)-a := by linarith
  have hh : (↑(m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub hm,Nat.cast_one]
  have hm₁ := L_succ (m-1)
  rw [Nat.sub_add_cancel hm,hh,sub_add_cancel] at hm₁
  have he : P ((m:ℝ)-a) + L m = a + ((m:ℝ)-a)*log (((m:ℝ)-a)/m) := by
    rw [P_eq (j:=m-1) (by linarith) (by linarith),hm₁,piece,hh,sub_add_cancel,
      log_div hv.ne' hp.ne']
    ring
  have hl : a + ((m:ℝ)-a)*log (((m:ℝ)-a)/m) ≤ a^2 := by
    have hs := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hp)) hv.le
    refine le_trans (add_le_add_right hs _) ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg a)]
  have ht : 1+3*(1-a/m)^2 ≤ 4 := by
    have ht := (div_lt_one hp).mpr (sub_pos.mp hv)
    nlinarith [div_pos ha hp]
  rw [G,he]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
    (mul_le_mul_of_nonneg_right ht (sq_nonneg a))

theorem G_corner (hm : 0 < m) (ha : 0 < a) (hu : a ≤ 1/8) (hs : a+c=1) :
    G m ((m:ℝ)-a) + G m a < L m - a/(2*c) := by
  have hc : 1/2 ≤ c := by linarith
  have hh : a/(2*c) ≤ a := (div_le_iff₀ (by linarith : 0 < 2*c)).mpr (by nlinarith)
  have hl : log a < -1 := by
    have he := log_le_log ha (show a ≤ ((2:ℝ)^3)⁻¹ by norm_num; linarith)
    rw [log_inv,log_pow] at he
    push_cast at he
    linarith [log_two_gt_d9]
  have h := G_trunc hm ha (by linarith)
  have h' := G_small hm ha (by linarith)
  linarith only [h,h',hh,mul_lt_mul_of_pos_left hl ha,mul_le_mul_of_nonneg_left hu ha.le,ha]

end Margin.Poisson
