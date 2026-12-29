module

public import CountRange

@[expose] public section

/-! Closing the shifted ports recovers the original normalized coefficient.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Calibration
open Finset Sample Sample.Setup Board Channel Quota Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k} (h : Input m n B)

def coordinates (x y : Cell k → ℂ) : Vertex k → Fin k → ℂ :=
  Sum.elim (fun i j => x (i,j)) (fun j i => y (i,j))

def term (x y : Cell k → ℂ) (a : Sampled h) (e : Cell k) :=
  (rate (B e.1 e.2) m (a₁ a.val e.1 e.2):ℂ) * x e^(a₁ a.val e.1 e.2) *
  ((rate (B e.1 e.2) (n-m) (a₂ a.val e.1 e.2):ℂ) * y e^(a₂ a.val e.1 e.2))

theorem initial [NeZero k] (t : ℂ) (x y : Cell k → ℂ)
    (hx : ∀ e, half t (x e)) (hy : ∀ e, half t (y e)) :
    (∑ a : Sampled h, ((data h).base a.val:ℂ) * ∏ e, term h x y a e) ≠ 0 := by
  have hz : ∀ v i, Polar.Up (t * coordinates x y v i) :=
    fun v i => match v with
    | .inl j => hx (j,i)
    | .inr j => hy (i,j)
  refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_) ((data h).open_all t _ hz)
  congr 1
  rw [Fintype.prod_sum_type]
  unfold term
  rw [prod_mul_distrib,Fintype.prod_prod_type,Fintype.prod_prod_type_right]
  rfl

def shift (x y : Cell k → ℂ) := ∏ e, x e ^ low h e * y e ^ high h e
def price (_ : Input m n B) := ∏ e : Cell k, (factor (B e.1 e.2) m (n-m):ℂ)

theorem opened [NeZero k] (t : ℂ) : (pair h).Opened t := by
  intro x y hx hy
  have hp : price h ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => Complex.ofReal_ne_zero.mpr (factor_pos ..).ne'
  apply left_ne_zero_of_mul (b:=shift h x y)
  refine ne_of_eq_of_ne ?_ (mul_ne_zero (initial h t x y hx hy) hp)
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  change (((data h).base a.val * ∏ e, l h e (row h e a) * u h e (col h e a):ℝ):ℂ) *
    (∏ e, x e ^ (row h e a) * y e ^ (col h e a)) * shift h x y = _
  rw [Complex.ofReal_mul,Complex.ofReal_prod,shift,price,mul_assoc,mul_assoc,mul_assoc]
  congr 1
  simp only [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [l,u,row_add,col_add,term, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [← row_add h e, ← col_add h e,pow_add,pow_add]
  ring

theorem convert : (pair h).Z (fun _ => (1:ℝ)) = (Z m n B:ℝ) := by
  rw [(experiment h).expand,← full h,
    ← (data h).on_live ((net h).weight univ) (by intro a ha; simp [Links.weight,ha])]
  refine sum_congr rfl fun a _ => ?_
  change (data h).base a.val * ∏ e, (if row h e a + col h e a = q h e then
    (hyper n m (B e.1 e.2) (row h e a + low h e))⁻¹ else 0) = _
  rw [Links.weight]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  simp only [balance,row_add]
  rfl

include h in
theorem lower [NeZero k] : 1 ≤ Z m n B := by
  let : Nonempty (Sampled h) := (data h).inhabited
  have he := (experiment h).lower ⟨opened h _, opened h _, support h⟩
  rw [convert] at he
  exact_mod_cast he

end Margin.Calibration
