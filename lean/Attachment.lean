module

public import MatchingSlot
public import HKV28.BooleanPolar

@[expose] public section

/-! Ingredients of the forest argument in Section 2. -/
noncomputable section
namespace ForestSample
open Finset
set_option autoImplicit false

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq J]

def fibre (p : X → ℝ) (f : X → J) (b : J) :=
  ∑ x, if f x = b then p x else 0

def attach (p : X → ℝ) (q : Y → ℝ) (f : X → J) (g : Y → J) (x : X) (y : Y) :=
  if g y = f x then p x * q y / fibre q g (f x) else 0

theorem fibre_pos (p : X → ℝ) (f : X → J) (hp : ∀ x, 0 ≤ p x)
    (x : X) (h : p x ≠ 0) : 0 < fibre p f (f x) :=
  sum_pos' (fun i _ => ite_nonneg (hp i) le_rfl)
    ⟨x, mem_univ _, (ite_eq_left (rfl : f x = f x)).symm ▸ lt_of_le_of_ne (hp x) h.symm⟩

theorem left (p : X → ℝ) (q : Y → ℝ) (f : X → J) (g : Y → J)
    (hp : ∀ x, 0 ≤ p x) (h : fibre p f = fibre q g) (x : X) :
    ∑ y, attach p q f g x y = p x :=
  have e : ∑ y, attach p q f g x y = p x * fibre q g (f x) / fibre q g (f x) := by
    simp only [attach, fibre, mul_sum, mul_ite, mul_zero, sum_div, ite_div, zero_div]
  e.trans (if h₀ : p x = 0 then by simp [h₀] else
    mul_div_cancel_right₀ _ ((fibre_pos p f hp x h₀).trans_eq (congrFun h _)).ne')

theorem right (p : X → ℝ) (q : Y → ℝ) (f : X → J) (g : Y → J)
    (hq : ∀ y, 0 ≤ q y) (h : fibre p f = fibre q g) (y : Y) :
    ∑ x, attach p q f g x y = q y :=
  have e (x : X) : attach p q f g x y = attach q p g f y x :=
    if he : g y = f x then by
      simp [attach, he, h, mul_comm]
    else by simp [attach, he, Ne.symm he]
  (sum_congr rfl (fun x _ => e x)).trans (left _ _ _ _ hq h.symm y)

theorem normalized (p : X → ℝ) (q : Y → ℝ) (f : X → J) (g : Y → J)
    (hp : ∀ x, 0 ≤ p x) (h : fibre p f = fibre q g) (hp' : ∑ x, p x = 1) :
    ∑ x, ∑ y, attach p q f g x y = 1 :=
  (sum_congr rfl (fun x _ => left _ _ _ _ hp h x)).trans hp'

/-- Both orientations in the vertex step use the same signed shift.
Only feasible monomials are included in the sample space. -/
theorem shift_polar (d : ℕ) (w : X → ℂ) (k l : X → ℕ) (t : ℤ)
    (hshift : ∀ a, (l a:ℤ) = (k a:ℤ) + t) (hl : ∀ a, l a ≤ d)
    (h : ∀ z : ℂ, HKV.Up z → (∑ a, w a * z^(k a)) ≠ 0)
    (v : Fin d → ℂ) (hv : ∀ i, HKV.Up (v i)) :
    (∑ a, w a * HKV.pol (l a) v) ≠ 0 :=
  HKV.polar_up d w l (fun a _ => hl a) (fun z hz =>
    have e (a : X) : z^(l a) = z^(k a)*z^t :=
      calc
        _ = z^(l a:ℤ) := (zpow_natCast z _).symm
        _ = _ := by rw [hshift, zpow_add₀ (HKV.up_ne hz), zpow_natCast]
    ne_of_eq_of_ne (by simp only [e, ← mul_assoc, ← sum_mul])
      (mul_ne_zero (h z hz) (zpow_ne_zero t (HKV.up_ne hz)))) v hv

variable {ι : Type} [Fintype ι]

def potential (w : X → ℝ) (n : ι → X → ℕ) (z : ι → ℝ) :=
  ∑ x, w x * ∏ i, z i ^ n i x

def mean (w : X → ℝ) (n : ι → X → ℕ) (i : ι) :=
  ∑ x, (n i x:ℝ) * w x

theorem lower (w : X → ℝ) (n : ι → X → ℕ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
    ∏ i, z i ^ mean w n i ≤ potential w n z :=
  have hr (i : ι) : z i ^ mean w n i = ∏ x, (z i ^ n i x) ^ w x := by
    simp only [mean, Real.rpow_sum_of_pos (hz i), Real.rpow_natCast_mul (hz i).le]
  have he (x : X) : ∏ i, (z i ^ n i x) ^ w x = (∏ i, z i ^ n i x) ^ w x :=
    Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hz i).le _) _
  calc
    _ = ∏ x, (∏ i, z i ^ n i x) ^ w x := by
      simp only [hr]
      rw [prod_comm]
      exact prod_congr rfl fun x _ => he x
    _ ≤ _ := Real.geom_mean_le_arith_mean_weighted _ w _ (fun x _ => hw x) hs
      (fun x _ => prod_nonneg fun i _ => pow_nonneg (hz i).le _)

/-- The capacity lower bound is attained at the all-ones vector. -/
theorem capacity (w : X → ℝ) (n : ι → X → ℕ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    IsLeast {v : ℝ | ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧
      potential w n z / (∏ i, z i ^ mean w n i) = v} 1 :=
  ⟨⟨fun _ => 1, fun _ => one_pos, by simp [potential, hs]⟩,
    fun _ ⟨z, hz, e⟩ =>
      ((one_le_div (prod_pos (fun i _ => Real.rpow_pos_of_pos (hz i) (mean w n i)))).mpr
        (lower w n hw hs z hz)).trans_eq e⟩

end ForestSample
