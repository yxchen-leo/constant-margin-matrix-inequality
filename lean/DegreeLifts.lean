module

public import BetheMaximum
public import LiftAverage
public import Independent

@[expose] public section

/-! The degree-n Bethe permanent via the uniform permutation lift. -/
noncomputable section
namespace Margin.Bethe
open Finset Cross Parts Real Filter Topology Independent
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
variable {a : Couple k n} {i j : Fin k}
variable {u v : ℕ}

def degree (X : Square k) (n : ℕ) := expectation n X ^ (n:ℝ)⁻¹

theorem degree_eq (X : Square k) : degree X = degreeRoot X :=
  funext fun n => by rw [degree,average,degreeRoot]

theorem product (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Independent.Range k (min u v) (supportWidth X)) :
    degree X (u+v) ^ (u+v) ≤ degree X u ^ u * degree X v ^ v ∧
    (degree X (u+v) ^ (u+v) = degree X u ^ u * degree X v ^ v ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  rw [degree_eq]
  exact degrees hk hu hv hx hr

theorem lift_limit (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degree X) atTop (𝓝 (ordinary X)) ∧
      ∀ L : ℕ, 0 < L → sInf (degree X '' Set.Ici L) = ordinary X := by
  rw [degree_eq]
  exact variational_limit hx

theorem perm_congr {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (A : Matrix I I ℝ) (B : Matrix J J ℝ) (he : ∀ i j, A i j = B (e i) (e j)) :
    A.permanent = B.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  exact Fintype.prod_equiv e _ _ fun i => by simp [he]

theorem unfold_one (X : Square k) : evaluate 1 X = (Matrix.of X).permanent := by
  have eq (P : Blocks k 1) : (liftMatrix X P).permanent = (Matrix.of X).permanent :=
    perm_congr (Equiv.prodUnique _ _) _ _ fun i j =>
      ite_eq_left (Subsingleton.elim (P i.1 j.1 i.2) j.2)
  rw [← average,expectation]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- The permanent lower bound at a feasible point, obtained by taking one draw. -/
theorem gurvits (hx : ∀ i j, 0 ≤ X i j) (hy : DS Y) (hs : Supported X Y) :
    value X Y ≤ (Matrix.of X).permanent :=
  (pow_one (value X Y)).symm.le.trans ((finite_lower hx hy hs 1).trans_eq (unfold_one X))

def identify (k n : ℕ) : Fin (k*n) ≃ Copies k n :=
  Fintype.equivOfCardEq (by simp [Copies])

def raised (P : Blocks k n) (X : Square k) : Square (k*n) :=
  fun a b => liftMatrix X P (identify k n a) (identify k n b)

theorem raised_nonneg (hx : ∀ i j, 0 ≤ X i j) (P : Blocks k n) :
    ∀ a b, 0 ≤ raised P X a b := fun _ _ => by
  simp only [raised,liftMatrix,Matrix.of_apply]
  split
  · exact hx _ _
  · exact le_rfl

theorem raised_support (hs : Supported X Y) (P : Blocks k n) :
    Supported (raised P X) (raised P Y) := by
  intro a b
  simp only [raised,liftMatrix,Matrix.of_apply]
  split
  · exact hs _ _
  · simp

theorem raised_DS (hy : DS Y) (P : Blocks k n) : DS (raised P Y) := by
  refine ⟨raised_nonneg hy.nonneg P,fun a => ?_,fun b => ?_⟩
  · unfold raised
    rw [(identify k n).sum_comp (liftMatrix Y P (identify k n a))]
    simp only [Fintype.sum_prod_type,liftMatrix,Matrix.of_apply,sum_ite_eq,mem_univ,ite_true]
    exact hy.rows _
  unfold raised
  rw [(identify k n).sum_comp (fun x => liftMatrix Y P x (identify k n b))]
  simp only [Fintype.sum_prod_type,liftMatrix,Matrix.of_apply,← Equiv.eq_symm_apply,
    sum_ite_eq',mem_univ,ite_true]
  exact hy.cols _

theorem lifted_value (X Y : Square k) (P : Blocks k n) :
    value (raised P X) (raised P Y) = value X Y ^ n := by
  let f (a b : Copies k n) := factor (liftMatrix X P a b) (liftMatrix Y P a b)
  have h (a b : Copies k n) : f a b =
      if P a.1 b.1 a.2 = b.2 then factor (X a.1 b.1) (Y a.1 b.1) else 1 := by
    simp only [f,liftMatrix,Matrix.of_apply]
    split
    · rfl
    · simp [factor]
  change (∏ a, ∏ b, f (identify k n a) (identify k n b)) = _
  simp only [(identify k n).prod_comp]
  rw [(identify k n).prod_comp (fun a => ∏ b, f a b)]
  simp only [Fintype.prod_prod_type,h,Fintype.prod_ite_eq,prod_const,card_univ,
    Fintype.card_fin,prod_pow,value]

theorem every_lift (hx : ∀ i j, 0 ≤ X i j) (P : Blocks k n) (hn : 0 < n) :
    ordinary X ^ n ≤ (liftMatrix X P).permanent := by
  by_cases h : (feasible X).Nonempty
  · obtain ⟨Y,hy,e,_⟩ := maximizer hx h
    rw [e, ← lifted_value X Y P]
    exact (gurvits (raised_nonneg hx P) (raised_DS hy.1 P) (raised_support hy.2 P)).trans_eq
      (perm_congr (identify k n) _ _ fun _ _ => rfl)
  rw [empty h,zero_pow hn.ne']
  refine sum_nonneg fun σ _ => prod_nonneg fun i _ => ?_
  simp only [liftMatrix,Matrix.of_apply]
  split
  · exact hx _ _
  · exact le_rfl

end Margin.Bethe
