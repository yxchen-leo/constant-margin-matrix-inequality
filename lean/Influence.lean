module

public import Panels
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

/-! The derivative of the partition sum with respect to one edge.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Polynomial Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A : Type} [Fintype E] [Fintype A] [DecidableEq E] (D : Panel E A)

omit [DecidableEq E] [Fintype E] [Fintype A] in
theorem deg (d i j : ℕ) : (kernel d (X:ℝ[X]) i j).natDegree ≤ d := by
  induction d generalizing i j with
  | zero => simp [kernel,act]
  | succ d ih =>
    unfold kernel
    rw [act]
    refine natDegree_sum_le_of_forall_le _ _ fun a _ =>
      natDegree_sum_le_of_forall_le _ _ fun b _ =>
      natDegree_mul_le.trans ?_
    have he : (link (X:ℝ[X]) a b).natDegree ≤ 1 := by
      unfold link
      change (C _ + C _ * X).natDegree ≤ 1
      exact natDegree_add_le _ _ |>.trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine (Nat.add_le_add ?_ (ih (i-a.toNat) (j-b.toNat))).trans (le_of_eq (Nat.add_comm 1 d))
    exact (natDegree_C_mul_le _ _).trans he

def base {R : Type} [CommRing R] [Algebra ℝ R] (z : E → R) (e : E) (a : A) :=
  algebraMap ℝ R (D.mass a) *
    ∏ i ∈ univ.erase e, kernel (D.q i) (z i) (D.r i a) (D.s i a)

def rate {R : Type} [CommRing R] [Algebra ℝ R] (z : E → R) (e : E) :=
  ∑ a, D.base z e a * aeval (z e) (derivative (kernel (D.q e) (X:ℝ[X]) (D.r e a) (D.s e a)))

def influence (z : E → ℂ) (e : E) := D.rate z e / D.Z z
def slope (z : E → ℝ) (e : E) := D.rate z e / D.Z z

def sectionAt (z : E → ℂ) (e : E) : ℂ[X] :=
  ∑ a, C (D.base z e a) *
    (kernel (D.q e) (X:ℝ[X]) (D.r e a) (D.s e a)).map (algebraMap ℝ ℂ)

theorem section_bound (z : E → ℂ) (e : E) : (D.sectionAt z e).natDegree ≤ D.q e :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (deg _ _ _))

theorem section_deriv (z : E → ℂ) (e : E) :
    (derivative (D.sectionAt z e)).eval (z e) = D.rate z e := by
  simp only [sectionAt,derivative_sum,derivative_C_mul,derivative_map,eval_finsetSum,
    eval_mul,eval_C,eval_map]
  rfl

theorem section_eval (z : E → ℂ) (e : E) (x : ℂ) :
    (D.sectionAt z e).eval x = D.Z (Function.update z e x) := by
  rw [sectionAt,eval_finsetSum,Z]
  refine sum_congr rfl fun a _ => ?_
  rw [eval_mul,eval_C,eval_map]
  have he (p : ℝ[X]) : p.eval₂ (algebraMap ℝ ℂ) x = aeval x p := rfl
  rw [he, eval_kernel,aeval_X, ← prod_erase_mul _ _ (mem_univ e),Function.update_self,base,mul_assoc]
  congr 2
  exact prod_congr rfl fun i hi => by simp [Function.update_of_ne (mem_erase.mp hi).1]

theorem ofReal (z : E → ℝ) (e : E) :
    (D.slope z e:ℂ) = D.influence (fun i => z i) e := by
  have eq (x : ℝ) (p : ℝ[X]) : (↑(aeval x p) : ℂ) = aeval (x:ℂ) p :=
    (aeval_algebraMap_apply ℂ x p).symm
  have ec (d i j : ℕ) (x : ℝ) : ((kernel d x i j:ℝ):ℂ) = kernel d (x:ℂ) i j :=
    eval_kernel (Algebra.ofId ℝ ℂ) _ _ _ _
  have ez : ((D.Z z:ℝ):ℂ) = D.Z (fun i => (z i:ℂ)) := D.mapped (Algebra.ofId ℝ ℂ) z
  rw [slope, Complex.ofReal_div,ez,influence]
  simp only [rate,base,Complex.ofReal_sum,Complex.ofReal_mul,eq,Complex.ofReal_prod,ec]
  rfl

omit [DecidableEq E] [Fintype E] [Fintype A] in
theorem root_sum (S : Multiset ℂ) {z : ℂ} {t : ℝ} (ht : t < 1) (hz : ‖z‖ ≤ t)
    (h : ∀ r ∈ S, 1 ≤ ‖r‖) :
    ‖(S.map fun r => 1 / (z-r)).sum‖ ≤ S.card / (1-t) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons r S ih =>
    have he := h r (Multiset.mem_cons_self r S)
    have hr : (1-t) ≤ ‖z-r‖ := by linarith [norm_sub_norm_le r z,norm_sub_rev z r]
    have hf : ‖1/(z-r)‖ ≤ 1/(1-t) := by
      rw [norm_div,norm_one]
      exact one_div_le_one_div_of_le (by linarith) hr
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      add_div,add_comm ((S.card:ℝ)/(1-t))]
    exact (norm_add_le _ _).trans (add_le_add hf (ih (fun x h' => h x (Multiset.mem_cons_of_mem h'))))

def Inside (z : E → ℂ) := ∀ e, ‖z e‖ < 1

theorem control (h : D.Opened Complex.I) {z : E → ℂ} (hz : Inside z)
    (e : E) {t : ℝ} (ht : t < 1) (he : ‖z e‖ ≤ t) :
    ‖D.influence z e‖ ≤ (D.q e:ℝ) / (1-t) := by
  have h0 (x : ℂ) (hx : ‖x‖ < 1) : (D.sectionAt z e).eval x ≠ 0 := by
    rw [section_eval]
    exact D.zero_free h fun i => by by_cases hi : i=e <;> simp [hi,hx,hz i]
  have hp : D.sectionAt z e ≠ 0 := fun hp => h0 _ (hz e) (by simp [hp])
  have hs := IsAlgClosed.splits (D.sectionAt z e)
  have ee := hs.eval_derivative_div_eval_of_ne_zero (h0 _ (hz e))
  rw [section_deriv,section_eval,Function.update_eq_self] at ee
  rw [influence,ee]
  refine (root_sum _ ht he (fun r hr => le_of_not_gt fun hh =>
    h0 r hh ((mem_roots hp).mp hr))).trans ?_
  rw [← hs.natDegree_eq_card_roots]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (D.section_bound z e)) (by linarith)

theorem slope_bound (h : D.Opened Complex.I) {z : E → ℝ} {t : ℝ} (ht : t < 1)
    (hz : ∀ e, |z e| ≤ t) (e : E) :
    |D.slope z e| ≤ (D.q e:ℝ) / (1-t) := by
  have hz' (i : E) : ‖(z i:ℂ)‖ ≤ t := by simpa using hz i
  simpa only [← ofReal,Complex.norm_real,Real.norm_eq_abs] using
    D.control h (fun i => (hz' i).trans_lt ht) e ht (hz' e)

theorem smooth (h : D.Opened Complex.I) (F : ℂ → E → ℂ) (e : E) (u : ℂ)
    (hF : ∀ i, DifferentiableAt ℂ (fun v => F v i) u) (hu : Inside (F u)) :
    DifferentiableAt ℂ (fun v => D.influence (F v) e) u := by
  have hp (i : E) (p : ℝ[X]) : DifferentiableAt ℂ (fun v => aeval (F v i) p) u := by
    have he (x : ℂ) : aeval x p = (p.map (algebraMap ℝ ℂ)).eval x := by rw [eval_map];rfl
    simp only [he]
    exact ((p.map _).hasDerivAt _).differentiableAt.comp u (hF i)
  have hk (i : E) (d a b : ℕ) :
      DifferentiableAt ℂ (fun v => kernel d (F v i) a b) u := by
    simpa only [eval_kernel,aeval_X] using hp i (kernel d (X:ℝ[X]) a b)
  refine DifferentiableAt.div ?_ ?_ (D.zero_free h hu)
  · unfold rate base
    fun_prop (disch:=first | apply hp | apply hk)
  · unfold Z
    fun_prop (disch:=apply hk)

omit [DecidableEq E] [Fintype E] [Fintype A] in
theorem real_rate (d i j : ℕ) (a : ℝ) :
    HasDerivAt (fun x : ℝ => kernel d x i j)
      (aeval a (derivative (kernel d (X:ℝ[X]) i j))) a := by
  have h (p : ℝ[X]) (x : ℝ) : eval x p = aeval x p := by simp
  simpa only [h,eval_kernel,aeval_X] using (kernel d (X:ℝ[X]) i j).hasDerivAt a

theorem log_change (z : ℝ → E → ℝ) (u : ℝ) (f : E → ℝ)
    (h : ∀ i, HasDerivAt (fun v => z v i) (f i) u) (hz : D.Z (z u) ≠ 0) :
    HasDerivAt (fun v => Real.log (D.Z (z v))) (∑ i, D.slope (z u) i * f i) u := by
  have hd (a : A) := HasDerivAt.const_mul (D.mass a) (HasDerivAt.fun_finsetProd (u:=univ)
    (fun i _ => (real_rate (D.q i) (D.r i a) (D.s i a) (z u i)).comp u (h i)))
  have hp := (HasDerivAt.fun_sum (u:=univ) (fun a _ => hd a)).log hz
  convert hp using 1
  · rfl
  simp only [slope,rate,base,Algebra.algebraMap_self_apply,smul_eq_mul,mul_sum,
    Finset.sum_div,sum_mul,Function.comp_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold Z; simp only [Algebra.algebraMap_self_apply]; ring

variable {F B : Type} [Fintype F] [Fintype B] [DecidableEq F]
theorem agree (C' : Panel F B) {z : E → ℂ} {w : F → ℂ} {i : E} {j : F}
    (hz : D.Z z ≠ 0) (hw : C'.Z w ≠ 0) (he : z i = w j)
    (h : ∀ u, D.Z (Function.update z i u) * C'.Z w =
      C'.Z (Function.update w j u) * D.Z z) :
    D.influence z i = C'.influence w j := by
  have hp : D.sectionAt z i * C (C'.Z w) = C'.sectionAt w j * C (D.Z z) := by
    exact Polynomial.funext fun u => by simpa only [eval_mul,eval_C,section_eval] using h u
  have hf := congrArg (fun p => (derivative p).eval (z i)) hp
  simp only [derivative_mul,derivative_C,mul_zero,add_zero,eval_mul,eval_C,section_deriv] at hf
  rw [he,section_deriv] at hf
  exact (div_eq_div_iff hz hw).mpr hf

end Margin.Channel.Panel
