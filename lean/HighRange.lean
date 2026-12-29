module

public import OrderFourCases
public import SmallSide
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The independent high-margin bound and the fourth order, with exact
checks of the six threshold roundings in the introduction. -/
noncomputable section
namespace Margin.Board
open Finset Real Sample Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k} {e : Cell k} {r : Fin k}

theorem large (h : Input m n B) (hk : 4 ≤ (k:ℝ)) (hm : 3 ≤ m)
    (hs : 2*m ≤ n) (ha : (k:ℝ)/2 ≤ m) {D : ℝ} (hD : 2 ≤ D)
    (hc : ∀ i, ((univ.filter fun j => 0 < B i j).card:ℝ) ≤ D)
    (ht : LargeMargin.threshold k D ≤ m) (hB : ¬ ∃ p, B = scaled p n) : 1 < Z m n B := by
  obtain ⟨f,hp,hl⟩ := mixed (h.pos.trans h.lt) h.marg hB
  obtain ⟨e,_,he⟩ := exists_max_image univ (dist n B) ⟨f,mem_univ _⟩
  rcases le_or_gt (1/(k:ℝ)) (dist n B e) with hx|hx
  · exact large_row h hs (by linarith) hD hc ht hx
  have hv : 0 < dist n B f := by
    rw [dist_eq h]
    exact div_pos (Nat.cast_pos.mpr (lt_min hp (Nat.sub_pos_of_lt hl)))
      (Nat.cast_pos.mpr (h.pos.trans h.lt))
  exact small_row h hk hm hs ha (hv.trans_le (he _ (mem_univ f))) hx
    (fun j => he j (mem_univ _))

open LargeMargin

theorem round_bound {K M D : ℝ} (hK : 1 < K) (hM : 1 ≤ M) (hD : 1 < D)
    (d j : ℕ) (he : (K-1)*(D-1)^2/D*d = j)
    (hl : ((M-1)*3.1416)^d < (K^2/(K-1))^d * (D/(D-1))^j)
    (hu : (K^2/(K-1))^d * (D/(D-1))^j < (M*3.1415)^d) :
    M-1 < threshold K D ∧ threshold K D < M := by
  have hk := sub_pos.mpr hK
  have hd := sub_pos.mpr hD
  have h₁ : 0 < K := by linarith
  have h₂ : 0 < D := by linarith
  have hm : 0 < M := by linarith
  have h : threshold K D * π = K^2/(K-1) * (D/(D-1))^((K-1)*(D-1)^2/D) := by
    rw [threshold]
    have hp := pi_pos
    field_simp
  have ht : (threshold K D * π)^d = (K^2/(K-1))^d * (D/(D-1))^j := by
    rw [h,mul_pow,← Real.rpow_mul_natCast (by positivity),he,rpow_natCast]
  have hv : 0 ≤ threshold K D * π := by rw [h]; positivity
  rw [← ht] at hl hu
  have hl' := lt_of_pow_lt_pow_left₀ d hv hl
  have hu' := lt_of_pow_lt_pow_left₀ d (by positivity) hu
  exact ⟨lt_of_mul_lt_mul_right
    ((mul_le_mul_of_nonneg_left pi_lt_d4.le (sub_nonneg.mpr hM)).trans_lt hl') pi_pos.le,
    lt_of_mul_lt_mul_right (hu'.trans_le (mul_le_mul_of_nonneg_left pi_gt_d4.le hm.le)) pi_pos.le⟩

theorem threshold_examples :
    (11 < threshold 4 4 ∧ threshold 4 4 < 12) ∧
    (34 < threshold 5 5 ∧ threshold 5 5 < 35) ∧
    (102 < threshold 6 6 ∧ threshold 6 6 < 103) ∧
    (8 < threshold 4 3 ∧ threshold 4 3 < 9) ∧
    (17 < threshold 5 3 ∧ threshold 5 3 < 18) ∧
    (34 < threshold 6 3 ∧ threshold 6 3 < 35) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert round_bound (K:=4) (D:=4) (M:=12) (by norm_num) (by norm_num)
      (by norm_num) 4 27 (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  · convert round_bound (K:=5) (D:=5) (M:=35) (by norm_num) (by norm_num)
      (by norm_num) 5 64 (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  · convert round_bound (K:=6) (D:=6) (M:=103) (by norm_num) (by norm_num)
      (by norm_num) 6 125 (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  · convert round_bound (K:=4) (D:=3) (M:=9) (by norm_num) (by norm_num)
      (by norm_num) 3 12 (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  · convert round_bound (K:=5) (D:=3) (M:=18) (by norm_num) (by norm_num)
      (by norm_num) 3 16 (by norm_num) (by norm_num) (by norm_num) using 2
    norm_num
  convert round_bound (K:=6) (D:=3) (M:=35) (by norm_num) (by norm_num)
    (by norm_num) 3 20 (by norm_num) (by norm_num) (by norm_num) using 2
  norm_num

theorem four {B : Table 4} (h : Input m n B) (hs : 2*m ≤ n)
    (hB : ¬ ∃ p, B = scaled p n) : 1 < Z m n B := by
  rcases le_or_gt m 11 with hu|hu
  · exact (Orbit.alternative h hs hu hB).elim (strict_S h) id
  have hm : (12:ℝ) ≤ m := by exact_mod_cast hu
  refine large h (by norm_num) (by omega) hs (by push_cast; linarith)
    (D:=4) (by norm_num) ?_ (threshold_examples.1.2.le.trans hm) hB
  intro i
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin 4)

end Margin.Board
