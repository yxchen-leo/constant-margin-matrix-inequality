module

public import PortAverage

@[expose] public section

/-! The matching lower bound for the calibrated grouped model.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel.Law
open Finset Equiv Parts Frequencies
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A : Type} [Fintype E] [Fintype A] {D : Panel E A} {n : ℕ}
variable (P : D.Law)

theorem decompose (v : Fin n → A) (p : Wiring E (Fin n)) :
    D.weight p (fun _ => (1:ℝ)) v =
      Frequencies.prob P.p v * ∏ e, P.cell v e (p e) := by
  have he (e : E) : (∏ a, P.u e (D.s e (v (p e a)))) = ∏ a, P.u e (D.s e (v a)) :=
    Equiv.prod_comp (p e) (fun a => P.u e (D.s e (v a)))
  simp only [weight,bond,over,Algebra.algebraMap_self_apply,P.mass,
    cell,pay,Port,Fintype.prod_prod_type,prod_mul_distrib,Frequencies.prob,he]
  rw [prod_comm (f:=fun i e => P.l e (D.r e (v i))),
    prod_comm (f:=fun i e => P.u e (D.s e (v i)))]
  ring

variable [DecidableEq E] [DecidableEq A]

theorem sum_cover {v : Fin n → A} (he : ∀ a, (count v a:ℝ) = n * P.p a) :
    Fintype.card (Wiring E (Fin n)) * Frequencies.prob P.p v ≤
      ∑ p : Wiring E (Fin n), D.weight p (fun _ => (1:ℝ)) v := by
  simp_rw [P.decompose]
  rw [← mul_sum,← Fintype.prod_sum (P.cell v),mul_comm]
  have h : (Fintype.card (Wiring E (Fin n)):ℝ) = ∏ _e : E, (n.factorial:ℝ) := by
    simp [Wiring,Fintype.card_perm]
  rw [h]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => (fact_pos _).le) (fun e _ => P.one_port he e))
    (prod_nonneg (fun _ _ => (P.pos _).le))

include P in
omit [DecidableEq A] [DecidableEq E] in
theorem nonnegative (v : Fin n → A) (p : Wiring E (Fin n)) :
    0 ≤ D.weight p (fun _ => (1:ℝ)) v := by
  rw [P.decompose]
  exact mul_nonneg (prod_nonneg fun _ _ => (P.pos _).le)
    (prod_nonneg fun _ _ => P.cell0 ..)

theorem mean_bound (hn : 0 < n) (c : A → ℕ) (h : ∀ a, (c a:ℝ) = n * P.p a) :
    D.RichAt (Fin n) := by
  have h₁ := lower hn (fun a => (P.pos a).le) P.norm h
  have h₂ : (Fintype.card (Wiring E (Fin n)):ℝ) * portion c P.p n ≤
      ∑ p : Wiring E (Fin n), D.total p 1 := by
    simp only [portion,mul_sum,total,collect]
    rw [sum_comm]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun v _ _ => sum_nonneg fun p _ => P.nonnegative v p))
    exact fun v hv => P.sum_cover (v:=v) (by rw [(mem_filter.mp hv).2]; exact h)
  unfold RichAt
  rw [Fintype.card_fin]
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show (0:ℝ) ≤ Fintype.card (Wiring E (Fin n)) by positivity)
  exact le_trans (by linarith only [h₃]) (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ ((n:ℝ)+1)^Fintype.card A by positivity))

include P in
theorem supply : D.Large := by
  intro N
  obtain ⟨k,hk,hh⟩ := P.common
  choose c hc using hh
  have hm : 0 < (N+1)*k := Nat.mul_pos (Nat.succ_pos _) hk
  refine ⟨(N+1)*k, (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hk),
    P.mean_bound hm (fun a => (N+1)*c a) ?_⟩
  intro a
  simp [hc,mul_assoc]

include P in
omit [DecidableEq A] in
theorem lower [Nonempty A] (h : D.Valid) : 1 ≤ D.Z (fun _ => (1:ℝ)) := by
  classical
  exact D.hard_lower h P.supply

omit [DecidableEq A] [DecidableEq E] in
theorem one_state (a : A) (e : E) :
    P.pay e a a =
      if D.r e a + D.s e a = D.q e then (P.h e (D.first e a))⁻¹ else 0 := by
  split
  next h =>
    have he : D.last e a = D.first e a := Fin.ext (by
      change D.q e - D.s e a = D.r e a
      omega)
    exact (eq_inv_of_mul_eq_one_left (P.pay_eq e a a he))
  next h => simp [pay,at_one (D.row e a) (D.col e a),h]

include P in
omit [DecidableEq A] [DecidableEq E] in
theorem expand : D.Z (fun _ => (1:ℝ)) =
    ∑ a, P.p a * ∏ e, (if D.r e a + D.s e a = D.q e
      then (P.h e (D.first e a))⁻¹ else 0) := by
  refine sum_congr rfl fun a _ => ?_
  simp only [Algebra.algebraMap_self_apply,P.mass, ← P.one_state, pay,
    prod_mul_distrib,mul_assoc]

end Margin.Channel.Panel.Law
