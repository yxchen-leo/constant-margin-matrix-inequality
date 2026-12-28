module

public import ForestCharge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Analytic estimates for the uniform high-margin range in Section 4.
These estimates do not use the all-order comparison. -/

noncomputable section
namespace LargeMargin
open Finset Real
set_option autoImplicit false

def f (x : ℝ) := -(1-x)^2 * log (1-x)

/-- Multiplying the elementary logarithm inequality by u² removes
the apparent singularity at a full edge. -/
theorem log_gap (u t : ℝ) (hu : 0 ≤ u) (ht : 0 < t) :
    u^2 * (log t - log u) ≤ u*t - u^2 :=
  match hu.eq_or_lt with
  | .inl h => by simp [← h]
  | .inr h =>
    have hv := log_le_sub_one_of_pos (div_pos ht h)
    calc
      _ = u^2 * log (t/u) := by rw [log_div ht.ne' h.ne']
      _ ≤ u^2 * (t/u-1) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
      _ = _ := by
        field_simp

def slope (t : ℝ) := t * (1 + 2 * log t)

theorem tangent (x t : ℝ) (hx : x ≤ 1) (ht : 1/2 ≤ t) :
    f x ≤ -(t^2) * log t + slope t * (x - (1-t)) :=
  have ht' : 0 < t := by linarith
  have hh : 0 ≤ 1 + log t :=
    have h₁ := log_le_sub_one_of_pos (inv_pos.mpr ht')
    have h₂ : t⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ht').mpr (by linarith)
    by
      rw [log_inv] at h₁
      linarith only [h₁,h₂]
  have v := log_gap (1-x) t (sub_nonneg.mpr hx) ht'
  have s := mul_nonneg (sq_nonneg (1-x-t)) hh
  by
    unfold f slope
    linarith only [v,s]

variable {ι : Type*}

def charge (D : ℝ) := (D-1)^2 / D * log (D/(D-1))

/-- The tangent argument needs only D ≥ 2. The index set s can be
the support of a row and the real upper bound need not be integral. -/
theorem row_charge (s : Finset ι) (x : ι → ℝ) (D : ℝ)
    (hD : 2 ≤ D) (hc : (s.card:ℝ) ≤ D)
    (hx : ∀ i ∈ s, x i ≤ 1) (hs : ∑ i ∈ s, x i = 1) :
    ∑ i ∈ s, f (x i) ≤ charge D :=
  let t := (D-1)/D
  let c : ℝ := -t^2 * log t - slope t * (1-t)
  have hd : 0 < D := by linarith
  have ht : 1/2 ≤ t := (le_div_iff₀ hd).mpr (by linarith)
  have hc₀ : 0 ≤ c := by simpa only [f, sub_zero, log_one, mul_zero, zero_sub, mul_neg, ← sub_eq_add_neg, c] using tangent 0 t (by norm_num) ht
  have hl : log t = -log (D/(D-1)) := by
    rw [← log_inv, inv_div]
  have hu : (D:ℝ)*(1-t) = 1 := by
    unfold t
    field_simp
    ring
  have hv : D*t^2 = (D-1)^2/D := by
    unfold t
    field_simp
  calc
    _ ≤ ∑ i ∈ s, (slope t*x i+c) := sum_le_sum fun i hi =>
      (tangent (x i) t (hx i hi) ht).trans_eq (by
        unfold c
        ring)
    _ = slope t + (s.card:ℝ)*c := by
      rw [sum_add_distrib, ← mul_sum, hs, mul_one, sum_const, nsmul_eq_mul]
    _ ≤ slope t + D*c := by exact add_le_add_right (mul_le_mul_of_nonneg_right hc hc₀) _
    _ = charge D := by
      unfold charge c
      rw [← hv, hl]
      linear_combination -slope t * hu

theorem product_lower [LinearOrder ι] (s : Finset ι) (x : ι → ℝ)
    (h : ∀ i, 0 ≤ x i) (h' : ∀ i, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1-x i) :=
  (sub_le_sub_left (sum_le_sum (s := s) (fun i _ =>
    mul_le_of_le_one_right (h i)
      (prod_le_one₀ (s := s.filter (· < i)) (fun j _ => sub_nonneg.mpr (h' j))
        (fun j _ => sub_le_self 1 (h j))))) 1).trans_eq (prod_one_sub_ordered s x).symm

variable {k : ℕ}

/-- Reserve a row through a cell at distance at least 1/k from both endpoints. -/
theorem reserve (hk : 0 < k) (x : Fin k → ℝ)
    (h : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (e : Fin k) (he : 1/(k:ℝ) ≤ min (x e) (1-x e)) :
    ((k:ℝ)-1) / (k:ℝ)^2 ≤ ∏ i, (1-x i) :=
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have h' (i) : x i ≤ 1 :=
    (single_le_sum (s := univ) (fun j _ => h j) (mem_univ i)).trans_eq hs
  have hs' := (sum_erase_add univ x (mem_univ e)).trans hs
  have hg := mul_nonneg (sub_nonneg.mpr (le_min_iff.mp he).1)
    (sub_nonneg.mpr (le_min_iff.mp he).2)
  calc
    _ = (1/(k:ℝ))*(1 - 1/(k:ℝ)) := by
      field_simp
    _ ≤ (1-x e)*x e := by linarith only [hg]
    _ = (1-x e)*(1-∑ i ∈ univ.erase e, x i) :=
      congrArg ((1-x e)*·) (by linarith only [hs'])
    _ ≤ (1-x e)*∏ i ∈ univ.erase e, (1-x i) :=
      mul_le_mul_of_nonneg_left (product_lower _ _ h h') (sub_nonneg.mpr (h' e))
    _ = _ := mul_prod_erase univ (fun i => 1-x i) (mem_univ e)

/-- Summing sparse rows outside r, with the exact exponent in T(k,D). -/
theorem total_charge (B : Fin k → Fin k → ℝ) (r : Fin k) (D : ℝ)
    (hD : 2 ≤ D) (hc : ∀ i, ((univ.filter (fun j => 0 < B i j)).card:ℝ) ≤ D)
    (hx : ∀ i j, 0 ≤ B i j) (hs : ∀ i, ∑ j, B i j = 1) :
    ∑ i ∈ univ.erase r, ∑ j, f (B i j) ≤ ((k:ℝ)-1) * charge D :=
  have row (i : Fin k) : ∑ j, f (B i j) ≤ charge D :=
    have e : ∑ j ∈ univ.filter (fun j => 0 < B i j), B i j = 1 :=
      (sum_filter_of_ne (fun j _ hj => lt_of_le_of_ne (hx i j) (Ne.symm hj))).trans (hs i)
    have ef : ∑ j ∈ univ.filter (fun j => 0 < B i j), f (B i j) = ∑ j, f (B i j) :=
      sum_filter_of_ne fun j _ hj => lt_of_le_of_ne (hx i j)
        (fun h => hj (by simp [← h, f]))
    have hu (j : Fin k) : B i j ≤ 1 :=
      (single_le_sum (s := univ) (fun l _ => hx i l) (mem_univ j)).trans_eq (hs i)
    ef.symm.trans_le (row_charge _ _ D hD (hc i) (fun j _ => hu j) e)
  (sum_le_sum (s := univ.erase r) (fun i _ => row i)).trans_eq (by
    rw [sum_const, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (show 1 ≤ k from Nat.zero_lt_of_lt r.isLt), Nat.cast_one])

def threshold (K D : ℝ) :=
  K^2 / (π*(K-1)) * (D/(D-1))^((K-1)*(D-1)^2/D)

theorem threshold_iff {K D m : ℝ} (hk : 1 < K) (hD : 2 ≤ D) :
    threshold K D ≤ m ↔ exp ((K-1) * charge D) ≤ π*m*((K-1)/K^2) :=
  have h : 0 < D/(D-1) := div_pos (by linarith) (by linarith)
  have hk' : 0 < K := by linarith
  have h₁ := sub_pos.mpr hk
  have e : (D/(D-1))^((K-1)*(D-1)^2/D) = exp ((K-1)*charge D) := by
    rw [rpow_def_of_pos h, charge]
    congr 1
    ring
  by
    rw [threshold, e, div_mul_eq_mul_div, div_le_iff₀ (mul_pos pi_pos h₁),
      ← mul_div_assoc, le_div_iff₀ (pow_pos hk' 2)]
    simp only [mul_comm, mul_assoc]

/-- The large-row case of Section 4 from the row-contraction estimate
and the forest cost estimate. The two estimates are explicit inputs. -/
theorem large_row (B : Fin k → Fin k → ℝ) (r e : Fin k) (D m Z cost : ℝ)
    (hk : 1 < (k:ℝ)) (hD : 2 ≤ D) (hm : 0 ≤ m) (hT : threshold k D ≤ m)
    (hc : ∀ i, ((univ.filter (fun j => 0 < B i j)).card:ℝ) ≤ D)
    (hx : ∀ i j, 0 ≤ B i j) (hs : ∀ i, ∑ j, B i j = 1)
    (he : 1/(k:ℝ) ≤ min (B r e) (1-B r e))
    (hcost : cost ≤ ∑ i ∈ univ.erase r, ∑ j, f (B i j))
    (hrow : √(π*m*(∏ j, (1-B r j))) * exp (-cost/2) < Z) :
    1 < Z :=
  have hk' : 0 < k := Nat.cast_pos.mp (lt_trans zero_lt_one hk)
  have hp := reserve hk' _ (hx r) (hs r) e he
  have h₀ := hcost.trans (total_charge B r D hD hc hx hs)
  have h : exp cost ≤ π*m*(∏ j, (1-B r j)) :=
    (exp_le_exp.mpr h₀).trans (((threshold_iff hk hD).mp hT).trans
      (mul_le_mul_of_nonneg_left hp (mul_nonneg pi_pos.le hm)))
  have cancel : √(exp cost) * exp (-cost/2) = 1 := by
    rw [← exp_half, ← exp_add]
    simp
    ring
  cancel.ge.trans_lt ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt h)
    (exp_pos _).le).trans_lt hrow)

/-- Chord estimate on all the non-reserved small edges. -/
theorem chord (x t : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t < 1) :
    x * log (1-t) ≤ t * log (1-x) :=
  have h₁ := sub_pos.mpr (hxt.trans_lt ht)
  have h₂ := sub_pos.mpr ht
  have h₃ := log_le_sub_one_of_pos (div_pos h₂ h₁)
  have h₄ := log_le_sub_one_of_pos (inv_pos.mpr h₁)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hx
  have h₆ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hxt)
  have he : x*((1-t)/(1-x)-1)+(t-x)*((1-x)⁻¹-1)=0 := by
    field_simp
    ring
  by
    rw [log_div h₂.ne' h₁.ne'] at h₅
    rw [log_inv] at h₆
    linarith only [he,h₅,h₆]

theorem small_floor (K t : ℝ) (hk : 4 ≤ K) (ht : t < 1/K) :
    9/16 < (1-t)^(K/2) :=
  have h : 0 < K := by linarith
  have hu : 1/K ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hk
  have hc := chord (1/K) (1/4) (by positivity) hu (by norm_num)
  have he := mul_le_mul_of_nonneg_left hc h.le
  have ht' : 0 < 1 - 1/K := by linarith
  have hr := log_lt_log ht' (sub_lt_sub_left ht 1)
  have hp : K * (1/K) = 1 := mul_one_div_cancel h.ne'
  have he' : 1 * log (1-1/4) ≤ K * (1/4 * log (1-1/K)) := by
    simpa only [← mul_assoc, hp] using he
  have hi := mul_lt_mul_of_pos_left hr h
  calc
    (9:ℝ)/16 = ((1:ℝ)-1/4)^2 := by norm_num
    _ = exp (2 * log (1-1/4)) := by
      simpa only [log_pow, Nat.cast_ofNat] using (exp_log (show 0 < ((1:ℝ)-1/4)^2 by norm_num)).symm
    _ < _ := by
      rw [rpow_def_of_pos (by linarith)]
      exact exp_lt_exp.mpr (by linarith only [he', hi])

theorem small_charge (s : Finset ι) (x : ι → ℝ) (K t : ℝ)
    (ht : 0 < t) (hu : t < 1) (hx : ∀ i ∈ s, 0 ≤ x i)
    (he : ∀ i ∈ s, x i ≤ t) (hs : ∑ i ∈ s, x i ≤ K*t) :
    K * log (1-t) ≤ ∑ i ∈ s, log (1-x i) :=
  have hn : log (1-t) ≤ 0 := log_nonpos (sub_nonneg.mpr hu.le) (sub_le_self _ ht.le)
  have h₁ := mul_le_mul_of_nonpos_right hs hn
  have h₂ := sum_le_sum (s := s) fun i hi => chord _ t (hx i hi) (he i hi) hu
  le_of_mul_le_mul_left (a := t) (by
    rw [← sum_mul, ← mul_sum] at h₂
    linarith only [h₁,h₂]) ht

/-- Small-row branch, with separate alternatives for the zero atom
and the bound on nonzero atoms of the hypergeometric law. -/
theorem small_row (s : Finset ι) (x : ι → ℝ) (K m t H Z : ℝ)
    (hk : 4 ≤ K) (hm : K/2 ≤ m) (ht : 0 < t) (ht' : t < 1/K)
    (hx : ∀ i ∈ s, 0 ≤ x i) (he : ∀ i ∈ s, x i ≤ t) (hs : ∑ i ∈ s, x i ≤ K*t)
    (hH : 0 < H) (hatom : H < (1-t)^m ∨ H ≤ 9/16)
    (hedge : exp ((∑ i ∈ s, log (1-x i))/2) / H ≤ Z) :
    1 < Z :=
  have hu : t < 1 := ht'.trans_le (one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq one_div_one)
  have hle : H < (1-t)^(K/2) :=
    hatom.elim (fun h => h.trans_le (rpow_le_rpow_of_exponent_ge
        (sub_pos.mpr hu) (sub_le_self _ ht.le) hm))
      (fun h => h.trans_lt (small_floor _ _ hk ht'))
  have hc := small_charge s x K t ht hu hx he hs
  have hh : (1-t)^(K/2) ≤ exp ((∑ i ∈ s, log (1-x i))/2) := by
    rw [rpow_def_of_pos (sub_pos.mpr hu), exp_le_exp]
    linarith only [hc]
  ((one_lt_div hH).mpr (hle.trans_le hh)).trans_le hedge

end LargeMargin
