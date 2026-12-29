module

public import ChannelAction

@[expose] public section

/-! Independent closure of the marked positions.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A : Type} [Fintype E] [Fintype A]

structure Panel (E A : Type) where
  q : E → ℕ
  r : E → A → ℕ
  s : E → A → ℕ
  mass : A → ℝ
  row : ∀ e a, r e a ≤ q e
  col : ∀ e a, s e a ≤ q e
  positive : ∀ a, 0 < mass a

namespace Panel
variable (D : Panel E A)
def Opened (v : ℂ) : Prop :=
  ∀ x y : E → ℂ, (∀ e, half v (x e)) → (∀ e, half v (y e)) →
    (∑ a, (D.mass a : ℂ) * ∏ e, (x e) ^ D.r e a * (y e) ^ D.s e a) ≠ 0

def payoff (p : E → Bool → Bool → ℂ) (a : A) (e : E) :=
  act (p e) (D.q e) (D.r e a) (D.s e a)

theorem close (v : ℂ) (hv : v ≠ 0) (h : D.Opened v)
    (p : E → Bool → Bool → ℂ) (hp : ∀ e, Safe v (p e)) (J : Finset E)
    (x y : E → ℂ) (hx : ∀ e, half v (x e)) (hy : ∀ e, half v (y e)) [DecidableEq E] :
    (∑ a, (D.mass a:ℂ) * (∏ e ∈ J, D.payoff p a e) *
      (∏ e ∈ Jᶜ, x e ^ D.r e a * y e ^ D.s e a)) ≠ 0 := by
  induction J using Finset.induction_on generalizing x y with
  | empty => simpa using h x y hx hy
  | @insert e J he ih =>
    let f (a : A) := (D.mass a:ℂ) * (∏ j ∈ J, D.payoff p a j) *
      (∏ j ∈ (insert e J)ᶜ, x j ^ D.r j a * y j ^ D.s j a)
    have hf : Fit v (D.r e) (D.s e) f := by
      intro b c hb hc
      have hh {x : E → ℂ} {b : ℂ} (hx : ∀ i, half v (x i)) (hb : half v b) (i : E) :
          half v (Function.update x e b i) := by
        by_cases hi : i = e <;> simp [hi,hb,hx]
      refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_)
        (ih _ _ (hh hx hb) (hh hy hc))
      unfold f
      rw [compl_insert, ← prod_erase_mul Jᶜ _ (mem_compl.mpr he),
        Function.update_self,Function.update_self]
      simp only [mul_assoc]
      congr 3
      exact prod_congr rfl fun i hi => by simp [Function.update_of_ne (mem_erase.mp hi).1]
    refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_)
      (contraction hv (hp e) hf (fun a _ => D.row e a) (fun a _ => D.col e a))
    simp only [prod_insert he,f,payoff]
    ring

def Z {R : Type} [CommRing R] [Algebra ℝ R] (t : E → R) :=
  ∑ a, algebraMap ℝ R (D.mass a) * ∏ e, kernel (D.q e) (t e) (D.r e a) (D.s e a)

theorem mapped {R T : Type} [CommRing R] [CommRing T] [Algebra ℝ R] [Algebra ℝ T] (e : R →ₐ[ℝ] T)
    (t : E → R) : e (D.Z t) = D.Z (fun i => e (t i)) := by
  simp only [Z,map_sum,map_mul,map_prod,eval_kernel,e.commutes]

theorem zero_free (h : D.Opened Complex.I) {t : E → ℂ} (ht : ∀ e, ‖t e‖ < 1) :
    D.Z t ≠ 0 := by
  classical
  have hh (_e : E) : half Complex.I 1 := by simp [vert]
  have hz := D.close _ Complex.I_ne_zero h (fun i => link (t i)) (fun i => disk_link (ht i))
    univ (fun _ => 1) (fun _ => 1) hh hh
  simpa [Z, kernel, payoff, show algebraMap ℝ ℂ = Complex.ofRealHom by rfl] using hz

def piece [DecidableEq E] (t : E → ℝ) (e : E) (a : A) :=
  D.mass a * ∏ i ∈ univ.erase e, kernel (D.q i) (t i) (D.r i a) (D.s i a)

omit [Fintype A] in
theorem piece_pos [DecidableEq E] {t : E → ℝ}
    (ht : ∀ e, 0 ≤ t e) (hu : ∀ e, t e < 1) (e : E) (a : A) :
    0 < D.piece t e a :=
  mul_pos (D.positive _) (prod_pos fun i _ =>
    Channel.positive (ht i) (hu i) (D.row i _) (D.col i _))

theorem Z_pos [Nonempty A] {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (hu : ∀ e, t e < 1) :
    0 < D.Z t :=
  sum_pos (fun a _ => mul_pos (D.positive a) (prod_pos fun i _ =>
    Channel.positive (ht i) (hu i) (D.row i a) (D.col i a))) univ_nonempty

theorem bi_piece [DecidableEq E] [Nonempty A] (h : D.Opened 1) {t : E → ℝ}
    (ht : ∀ e, 0 ≤ t e) (hu : ∀ e, t e < 1) (e : E) :
    Bi (D.r e) (D.s e) (fun a => (D.piece t e a : ℂ)) := by
  let f (u : ℝ) (a : A) := (D.mass a:ℂ) *
    ∏ i ∈ univ.erase e, D.payoff (fun j => perturb (t j) u) a i
  have he (a : A) : f 0 a = (D.piece t e a : ℂ) := by
    have hr (i : E) : perturb (t i) 0 = link (t i : ℂ) :=
      funext fun _ => funext fun _ => reduce_perturb (ht i) (hu i) _ _
    unfold f payoff piece
    rw [Complex.ofReal_mul,Complex.ofReal_prod]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    simp only [hr]
    exact (eval_kernel (Algebra.ofId ℝ ℂ) (t i) _ _ _).symm
  rw [← funext he]
  refine bi_lim _ _ (p:=f) ?_ ?_ ?_
  · intro u hu' x y hx hy
    have hx' (_i : E) : half 1 x := by simpa [half] using hx
    have hy' (_i : E) : half 1 y := by simpa [half] using hy
    have hz := D.close 1 one_ne_zero h (fun i => perturb (t i) u)
      (fun i => safe_perturb _ _ (hu i) hu') (univ.erase e) _ _ hx' hy'
    simpa [compl_erase,f,mul_assoc] using hz
  · exact fun a => continuous_const.mul (continuous_finsetProd _ fun i _ =>
      continuous_act (continuous_perturb (t i)) _ _ _)
  · simp_rw [he]
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_ne_zero.mpr
      (sum_pos (fun a _ => D.piece_pos ht hu e a) univ_nonempty).ne'

end Panel

end Margin.Channel
