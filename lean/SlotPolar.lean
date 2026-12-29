module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.GCongr
public import MatchingSlot

@[expose] public section

/-! One coordinate of a symmetric polarization. The reciprocal distances
to the roots lie in a convex disk described by a squared norm. -/
noncomputable section
namespace Margin.Polar
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

def Up (z : ℂ) : Prop := 0 < z.im

theorem up_ne {z : ℂ} (hz : Up z) : z ≠ 0 :=
  fun h => (show ¬Up 0 by simp [Up]) (h ▸ hz)

def centre (x : ℂ) : ℂ := -2 * Complex.I * x.im

theorem disk {x r : ℂ} (hx : Up x) (hne : x ≠ r) :
    ‖1 + centre x * (1 / (x-r))‖ ≤ 1 ↔ r.im ≤ 0 :=
  have h (z : ℂ) : ‖1 + centre x * z‖ ^ 2 =
      1 + 4*x.im*(x.im*Complex.normSq z + z.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, centre, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im]
    ring
  have hpos : 0 < Complex.normSq (x-r) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have e : ‖1 + centre x * (1 / (x-r))‖ ^ 2 = 1 + 4*x.im*(r.im / Complex.normSq (x-r)) := by
    rw [h, one_div, Complex.normSq_inv, Complex.inv_im, Complex.sub_im, ← div_eq_mul_inv, ← add_div,
      ← sub_eq_add_neg, sub_sub_cancel]
  have h4 : 0 < 4*x.im := mul_pos (by norm_num) hx
  by rw [← sq_le_one_iff₀ (norm_nonneg _), e, add_le_iff_nonpos_right, ← mul_div_assoc,
    div_le_iff₀ hpos, zero_mul, ← mul_zero (4*x.im), mul_le_mul_iff_right₀ h4, mul_zero]

theorem aggregate {x : ℂ} (hx : Up x) (s : Multiset ℂ) :
    ∀ d : ℕ, s.card ≤ d → (∀ r ∈ s, ¬Up r) →
      ‖(d:ℂ) + centre x * (s.map fun r => 1 / (x-r)).sum‖ ≤ d :=
  Multiset.induction_on s
    (fun d _ _ => by simp)
    (fun r t ih d h hr =>
      have hd : 1 ≤ d := le_trans (Nat.succ_pos t.card) (by simpa using h)
      have hn := hr r (Multiset.mem_cons_self _ _)
      have hs := ih (d-1) (by simpa using Nat.le_sub_one_of_lt (by simpa using h : t.card < d))
        (fun z hz => hr z (Multiset.mem_cons_of_mem hz))
      have hu := (disk hx (fun (e : x = r) => hn (e ▸ hx))).mpr (le_of_not_gt hn)
      have H := (norm_add_le _ _).trans (add_le_add hu hs)
      by simpa only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_sub hd, Nat.cast_one,
        mul_add, add_add_add_comm 1 _ ((d:ℂ)-1), add_sub_cancel, add_sub_cancel_left] using H)

theorem open_one {d : ℕ} (hd : 0 < d) (p : ℂ[X]) (hp : p.natDegree ≤ d)
    (hn : ∀ z, Up z → p.eval z ≠ 0) {x y : ℂ} (hx : Up x) (hy : Up y) :
    (d:ℂ)*p.eval x + (y-x)*p.derivative.eval x ≠ 0 :=
  have px := hn x hx
  have hnz : p ≠ 0 := fun e => px (by simp [e])
  have pd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  fun he =>
    have hxy : x ≠ y := fun e => mul_ne_zero pd px (by simpa [e] using he)
    have hs := IsAlgClosed.splits p
    have h := aggregate hx p.roots d (hs.natDegree_eq_card_roots ▸ hp)
      (fun r hr h₁ => hn r h₁ ((mem_roots hnz).mp hr))
    have e : p.derivative.eval x / p.eval x = (d:ℂ) * (1 / (x-y)) :=
      (div_eq_div_iff px (sub_ne_zero.mpr hxy)).mpr (by linear_combination -he) |>.trans
        (mul_one_div (d:ℂ) (x-y)).symm
    have eq : (d:ℂ) + centre x * (p.roots.map fun r => 1 / (x-r)).sum =
        (d:ℂ) * (1 + centre x * (1 / (x-y))) := by
      rw [← hs.eval_derivative_div_eval_of_ne_zero px, e, mul_add, mul_one,
        mul_left_comm (centre x)]
    have hl : ‖1 + centre x * (1 / (x-y))‖ ≤ 1 := by
      simpa only [eq, norm_mul, Complex.norm_natCast, mul_le_iff_le_one_right
        (Nat.cast_pos.mpr hd : 0 < (d:ℝ))] using h
    (not_le.mpr hy) ((disk hx hxy).mp hl)

/-- In one of d exchangeable positions the marked count is either one or zero. -/
def chance (d r : ℕ) (b : Bool) : ℝ :=
  if b then (r:ℝ)/d else ((d-r:ℕ):ℝ)/d

def release (d r : ℕ) (x y : ℂ) :=
  ∑ b, (chance d r b:ℂ) * y ^ b.toNat * x ^ (r - b.toNat)

theorem release_mul {r d : ℕ} (hr : r ≤ d) (hd : 0 < d) (x y : ℂ) :
    (d:ℂ)*release d r x y = d*x^r + (y-x)*((r:ℂ)*x^(r-1)) :=
  have h0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h1 : x * ((r:ℂ)*x^(r-1)) = r*x^r :=
    match r with
    | 0 => by simp
    | k+1 => by rw [Nat.add_sub_cancel, pow_succ, mul_comm x, mul_assoc]
  by
    simp only [release, Fintype.sum_bool, chance, ite_true, Bool.false_eq_true, ite_false,
      Bool.toNat_true, Bool.toNat_false, Nat.sub_zero, pow_zero, pow_one, mul_one, Complex.ofReal_div,
      Complex.ofReal_natCast, Nat.cast_sub hr, Complex.ofReal_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ h0]
    linear_combination h1

variable {A : Type} [Fintype A]

theorem single {d : ℕ} (hd : 0 < d) (w : A → ℂ) (r : A → ℕ)
    (hr : ∀ a, w a ≠ 0 → r a ≤ d)
    (hs : ∀ x, Up x → (∑ a, w a * x ^ r a) ≠ 0)
    {x y : ℂ} (hx : Up x) (hy : Up y) :
    (∑ a, w a * release d (r a) x y) ≠ 0 :=
  let p : ℂ[X] := ∑ a, C (w a) * X ^ r a
  have deg : p.natDegree ≤ d :=
    natDegree_sum_le_of_forall_le univ (fun a => C (w a) * X ^ r a) fun a _ =>
      if h : w a = 0 then by simp [h]
      else (natDegree_C_mul_X_pow_le _ _).trans (hr a h)
  have nonzero : ∀ z, Up z → p.eval z ≠ 0 :=
    fun z hz => by simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using hs z hz
  have he (a : A) : (d:ℂ)*(w a * release d (r a) x y) =
      d*(w a * x^r a) + (y-x)*(w a * r a * x^(r a-1)) :=
    if h : w a = 0 then by simp [h] else
      by linear_combination w a * release_mul (hr a h) hd x y
  right_ne_zero_of_mul (a := (d:ℂ)) (by
    simpa only [p, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X, mul_sum, he, sum_add_distrib] using open_one hd p deg nonzero hx hy)

/-- A quadratic splitting is the two-position polarization. -/
theorem quadratic (a b c : ℂ) (h : ∀ z, Up z → a + b*z + c*z^2 ≠ 0)
    {x y : ℂ} (hx : Up x) (hy : Up y) : a + b*((x+y)/2) + c*(x*y) ≠ 0 :=
  let e : Fin 3 → ℂ := ![a,b,c]
  have hf : ∀ z, Up z → (∑ i : Fin 3, e i * z ^ i.val) ≠ 0 :=
    fun z hz => by simpa [Fin.sum_univ_three, e] using h z hz
  ne_of_eq_of_ne (by
    norm_num [Fin.sum_univ_three, e, release, chance, Fintype.sum_bool]
    ring) (single (d := 2) (by decide) e Fin.val (fun i _ => Nat.le_of_lt_succ i.isLt) hf hx hy)

end Margin.Polar
