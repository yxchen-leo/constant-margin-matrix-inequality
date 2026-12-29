module

public import BetheGroups

@[expose] public section

/-! A finite-degree lower bound for every supported doubly stochastic point. -/
noncomputable section
namespace Margin.Bethe
open Finset Cross Parts Binary Polar MatchingSlot
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
variable {a : Couple k n} {i j : Fin k}


open Real

def stretch (x p : ℝ) := if 0 < p ∧ p < 1 then x / p / (1-p) else 1

theorem ypos {x p : ℝ} (hx : 0 ≤ x) (hs : x = 0 → p = 0) (hp : 0 < p) : 0 < x :=
  hx.lt_of_ne fun h => hp.ne' (hs h.symm)

theorem stretch_pos {x p : ℝ} (hx : 0 ≤ x) (hs : x = 0 → p = 0) : 0 < stretch x p := by
  unfold stretch
  split
  next h => exact div_pos (div_pos (ypos hx hs h.1) h.1) (sub_pos.mpr h.2)
  exact one_pos

theorem factor_eq {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (hu : p < 1) :
    factor x p = stretch x p ^ p * (1-p) := by
  have hq := sub_pos.mpr hu
  rw [factor,stretch,ite_eq_left ⟨hp,hu⟩,div_rpow (div_pos hx hp).le hq.le,
    rpow_sub hq,rpow_one]
  ring

def charge (n d : ℕ) (x p : ℝ) :=
  p^d * p^d * stretch x p ^ ((d:ℝ)-n*p) *
    (if 0 < p ∧ p < 1 then fee p (1-p) n d (n-d) else 1) * factor x p ^ n

theorem inside {x p : ℝ} {d : ℕ} (hx : 0 < x) (hp : 0 < p) (hu : p < 1) (hd : d ≤ n) :
    charge n d x p = (n.choose d:ℝ)⁻¹ * x^d := by
  have hq := sub_pos.mpr hu
  have ht : 0 < stretch x p := stretch_pos hx.le (fun h => (hx.ne' h).elim)
  have ee : stretch x p ^ ((n:ℝ)*p) = (stretch x p ^ p)^n := by
    rw [mul_comm,rpow_mul_natCast ht.le]
  rw [charge,ite_eq_left ⟨hp,hu⟩,rpow_sub ht,rpow_natCast,ee,factor_eq hx hp hu,
    mul_pow,fee,ite_eq_left (Nat.add_sub_of_le hd)]
  rw [show (1-p)^n = (1-p)^(n-d) * (1-p)^d from
    by rw [← pow_add,Nat.sub_add_cancel hd]]
  have hn : 0 < (n.choose d:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hs := rpow_pos_of_pos ht p
  field_simp
  rw [← mul_pow, ← mul_pow, stretch, ite_eq_left ⟨hp,hu⟩]
  congr 1
  field_simp

theorem cell {x p : ℝ} {d : ℕ} (hx : 0 ≤ x) (hs : x = 0 → p = 0)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hd : d ≤ n)
    (h0 : p = 0 → d = 0) (h1 : p = 1 → d = n) :
    charge n d x p = (n.choose d:ℝ)⁻¹ * x^d := by
  rcases hp.eq_or_lt with hp|hp
  · rw [h0 hp.symm,← hp]
    simp [charge,stretch,factor]
  rcases hu.eq_or_lt with hu|hu
  · rw [h1 hu,hu]
    simp [charge,stretch,factor]
  exact inside (ypos hx hs hp) hp hu hd

def amount (X Y : Fin k → Fin k → ℝ) (t : Ports k) :=
  if t.1 then stretch (X t.2.1 t.2.2) (Y t.2.1 t.2.2) else 1

theorem scale_value (X Y : Fin k → Fin k → ℝ) (a : Couple k n) :
    Binary.tilt powers (index Y n) (amount X Y) a =
      ∏ i, ∏ j, stretch (X i j) (Y i j) ^ ((hist a.1 i j:ℝ) - n*Y i j) := by
  simp [Binary.tilt, index, powers, amount, Fintype.prod_prod_type]

theorem both (ha : aligned a) :
    raw Y a = ∏ i, ∏ j, Y i j ^ hist a.1 i j * Y i j ^ hist a.1 i j := by
  unfold raw monomial
  rw [prod_comm (f:=fun i j => Parts.flip Y i j ^ hist a.2 i j)]
  simp only [prod_mul_distrib,show hist a.1 = _ from ha,Parts.flip]

theorem paid_product (ha : aligned a) :
    (∏ e ∈ live Y, paid Y a e) =
      ∏ i, ∏ j, if 0 < Y i j ∧ Y i j < 1 then
        fee (Y i j) (1-Y i j) n (hist a.1 i j) (n-hist a.1 i j) else 1 := by
  simp only [live,prod_filter,Fintype.prod_prod_type,paid,show hist a.1 = _ from ha, Parts.flip]

def adjusted (X Y : Fin k → Fin k → ℝ) (a : Couple k n) :=
  raw Y a * Binary.tilt powers (index Y n) (amount X Y) a * ∏ e ∈ live Y, paid Y a e

theorem aligned_value (ha : aligned a) (hx : ∀ i j, 0 ≤ X i j) (hy : DS Y)
    (hs : Supported X Y) (hw : raw Y a ≠ 0) :
    adjusted X Y a * value X Y ^ n = prob n (hist a.1) * monomial X (hist a.1) := by
  rw [adjusted,scale_value,paid_product ha,both ha]
  simp only [value,prob,monomial,← prod_pow,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
    have he := certain hy (left_ne_zero_of_mul hw) i j
    cell (hx i j) (hs i j) (hy.nonneg i j) (hy.le i j) (hist_le _ _ _) he.1 he.2

theorem val_nonneg (hx : ∀ i j, 0 ≤ X i j) (hy : DS Y) : 0 ≤ value X Y :=
  prod_nonneg fun i _ => prod_nonneg fun j _ =>
    mul_nonneg (rpow_nonneg (div_nonneg (hx i j) (hy.nonneg i j)) _)
      (rpow_nonneg (sub_nonneg.mpr (hy.le i j)) _)

open scoped Classical

/-- The lower estimate at every finite degree, without a positivity
hypothesis on the entries or a comparison between degrees. -/
theorem finite_lower (hx : ∀ i j, 0 ≤ X i j) (hy : DS Y)
    (hs : Supported X Y) (n : ℕ) : value X Y ^ n ≤ evaluate n X := by
  have ht (t : Ports k) : 0 < amount X Y t := by
    unfold amount
    split
    · exact stretch_pos (hx _ _) (hs _ _)
    · exact one_pos
  have hh : 1 ≤ ∑ a : Couple k n, adjusted X Y a := lower ht hy n
  have hl := mul_le_mul_of_nonneg_right hh (pow_nonneg (val_nonneg hx hy) n)
  rw [one_mul,sum_mul] at hl
  rw [← sum_profiles]
  refine hl.trans (sum_le_sum fun a _ => ?_)
  have hp : 0 ≤ if aligned a then prob n (hist a.1) * monomial X (hist a.1) else 0 := by
    split
    · exact mul_nonneg (prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
        (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg (hx i j) _)
    exact le_rfl
  by_cases ha : adjusted X Y a = 0
  · rw [ha, zero_mul]; exact hp
  unfold adjusted at ha
  have hw := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have h := agree hy hw (right_ne_zero_of_mul ha)
  rw [ite_eq_left h]
  exact (aligned_value h hx hy hs hw).le

end Margin.Bethe
