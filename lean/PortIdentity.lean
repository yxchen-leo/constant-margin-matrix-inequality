module

public import Channel

@[expose] public section

/-! Contracting an arbitrary complex weight on a pair of binary positions.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary Polynomial
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d i j : ℕ} {A : Type} [Fintype A]

def half (v x : ℂ) := Up (v*x)
def Safe (v : ℂ) (w : Bool → Bool → ℂ) : Prop :=
  ∀ a b c d : ℂ, (∀ z : ℂ, half v z → a + b*z + c*z + d*z^2 ≠ 0) →
    a*w false false + b*w true false + c*w false true + d*w true true ≠ 0

open Complex (I)
theorem vert (x : ℂ) : half I x ↔ 0 < x.re := by simp [half,Up]

theorem mirror (P : ℂ[X]) (h : ∀ z, half I z → P.eval z ≠ 0) :
    ‖P.eval (-1)‖ ≤ ‖P.eval 1‖ := by
  have hP : P ≠ 0 := fun e => h 1 ((vert _).2 (by simp)) (by simp [e])
  have h0 (r : ℂ) (hr : r ∈ P.roots) : ‖-1-r‖ ≤ 1 * ‖1-r‖ := by
    have hr' : r.re ≤ 0 := le_of_not_gt fun k => h r ((vert _).2 k) ((mem_roots hP).mp hr)
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp
    linarith
  have hs := IsAlgClosed.splits P
  simpa only [hs.eval_eq_prod_roots, norm_mul,one_pow,one_mul] using
    mul_le_mul_of_nonneg_left (product_estimate (le_refl 1) P.roots h0)
      (norm_nonneg P.leadingCoeff)

theorem disk_link {t : ℂ} (ht : ‖t‖ < 1) : Safe I (link t) := by
  intro a b c d h e
  let P := C a + C b*X + C c*X + C d*X^2
  have hn (z : ℂ) (hz : half I z) : P.eval z ≠ 0 := by simpa [P] using h z hz
  have he : P.eval 1 = t * P.eval (-1) := by
    simp [P]
    norm_num [link,sign,show algebraMap ℝ ℂ = Complex.ofRealHom by rfl] at e
    linear_combination 2*e
  have hp := norm_pos_iff.mpr (hn 1 ((vert _).2 (by simp)))
  exact (mul_lt_mul_of_pos_right ht hp).not_ge (by
    rw [one_mul]
    exact le_trans (le_of_eq (congrArg norm he |>.trans (norm_mul _ _)))
      (mul_le_mul_of_nonneg_left (mirror _ hn) (norm_nonneg _)))

def pole (t : ℝ) := (1 + Real.sqrt t)/(1 - Real.sqrt t)
def perturb (t u : ℝ) (a b : Bool) : ℂ :=
  if a = b then if a then ((1-t:ℝ)/2:ℝ) * (((pole t:ℂ)+u*I)*(((pole t)⁻¹:ℝ)+u*I))
    else ((1-t:ℝ)/2:ℝ)
  else ((1-t:ℝ)/2:ℝ) * (((pole t:ℂ)+u*I + (((pole t)⁻¹:ℝ)+u*I))/2)

theorem safe_perturb (t u : ℝ) (ht : t < 1) (hu : 0 < u) : Safe 1 (perturb t u) := by
  intro a b c d h
  have hn : ∀ z, Up z → a + (b+c)*z + d*z^2 ≠ 0 :=
    fun z hz => by simpa [add_mul,add_assoc] using h z (by simpa [half] using hz)
  have hx (x : ℝ) : Up ((x:ℂ)+u*I) := by simpa [Up] using hu
  have e := quadratic _ _ _ hn (hx (pole t)) (hx (pole t)⁻¹)
  have hp : (((1-t)/2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  exact ne_of_eq_of_ne (by simp [perturb];ring) (mul_ne_zero hp e)

theorem reduce_perturb {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (a b : Bool) :
    perturb t 0 a b = (link t a b : ℂ) := by
  have h := Real.sq_sqrt ht
  have hd : 0 < 1 - Real.sqrt t := by nlinarith [Real.sqrt_nonneg t]
  have hd' : 0 < 1 + Real.sqrt t := by positivity
  have hp : pole t ≠ 0 := (div_pos hd' hd).ne'
  have he : (1-t)/2*((pole t+(pole t)⁻¹)/2) = (1+t)/2 := by
    unfold pole
    field_simp
    linear_combination 4*h
  have he' := congrArg Complex.ofReal he
  push_cast at he'
  cases a <;> cases b <;> simp [perturb,hp,he'] <;> norm_num [link, sign,show algebraMap ℝ ℂ = Complex.ofRealHom by rfl] <;> ring

theorem continuous_perturb (t : ℝ) (a b : Bool) : Continuous (fun u => perturb t u a b) := by
  cases a <;> cases b <;> simp [perturb] <;> fun_prop

theorem continuous_act {T : Type} [TopologicalSpace T] {w : T → Bool → Bool → ℂ}
    (h : ∀ a b, Continuous (fun u => w u a b)) (d i j : ℕ) :
    Continuous (fun u => act (w u) d i j) := by
  induction d generalizing i j with
  | zero => simpa only [act] using (continuous_const (X:=T) (y:=(1:ℂ)))
  | succ d ih =>
    simp only [act]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_const.mul (h a b)).mul (ih _ _)

end Margin.Channel
