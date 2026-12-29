module

public import CountProfiles
public import Mathlib.LinearAlgebra.Matrix.Permanent

@[expose] public section

/-! The expected permanent of an independent uniform permutation lift, by counting labelled partitions. -/
noncomputable section
namespace Margin.Parts
open Finset Equiv Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
abbrev Copies (k n : ℕ) := Fin k × Fin n
abbrev Blocks (k n : ℕ) := Fin k → Fin k → Perm (Fin n)

def liftMatrix (X : Fin k → Fin k → ℝ) (P : Blocks k n) :
    Matrix (Copies k n) (Copies k n) ℝ :=
  Matrix.of fun u v => if P u.1 v.1 u.2 = v.2 then X u.1 v.1 else 0

def expectation (n : ℕ) (X : Fin k → Fin k → ℝ) :=
  (∑ P : Blocks k n, (liftMatrix X P).permanent) / Fintype.card (Blocks k n)

def hits (P : Blocks k n) (a : Couple k n) := ∀ i j t, a.1 i t = j ↔ a.2 j (P i j t) = i

def works (P : Blocks k n) (σ : Perm (Copies k n)) :=
  ∀ u, P u.1 (σ u).1 u.2 = (σ u).2

def record (σ : Perm (Copies k n)) : Couple k n :=
  (fun i t => (σ (i,t)).1,fun j s => (σ.symm (j,s)).1)

variable {P : Blocks k n} {a : Couple k n} {σ : Perm (Copies k n)}



theorem hit_of_work (h : works P σ) : hits P (record σ) := by
  intro i j t
  change (σ (i,t)).1 = j ↔ (σ.symm (j,P i j t)).1 = i
  constructor
  · intro e
    have hh : σ (i,t) = (j,P i j t) := Prod.ext e
      ((h (i,t)).symm.trans (congrArg (fun x => P i x t) e))
    rw [← hh,σ.symm_apply_apply]
  intro e
  let v := (j,P i j t)
  have ht : σ.symm v = (i,t) := by
    apply Prod.ext e
    apply (P i j).injective
    have hw := h (σ.symm v)
    rw [σ.apply_symm_apply,show (σ.symm v).1 = i from e] at hw
    exact hw
  exact congrArg Prod.fst ((σ.symm_apply_eq.mp ht).symm)

def recover (h : hits P a) : Perm (Copies k n) where
  toFun u := (a.1 u.1 u.2,P u.1 (a.1 u.1 u.2) u.2)
  invFun v := (a.2 v.1 v.2,(P (a.2 v.1 v.2) v.1).symm v.2)
  left_inv := by
    rintro ⟨i,t⟩
    dsimp only
    rw [(h i _ t).mp rfl,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨j,s⟩
    dsimp only
    have e := (h (a.2 j s) j ((P (a.2 j s) j).symm s)).mpr (by rw [Equiv.apply_symm_apply])
    rw [e,Equiv.apply_symm_apply]

theorem replay (h : works P σ) : recover (hit_of_work h) = σ :=
  Perm.ext fun u => Prod.ext rfl (h u)

theorem reads (h : hits P a) : record (recover h) = a := rfl

open scoped Classical

theorem fixed_lift (X : Fin k → Fin k → ℝ) (P : Blocks k n) :
    (liftMatrix X P).permanent =
      ∑ a : Couple k n, if hits P a then monomial X (hist a.1) else 0 := by
  have term (σ : Perm (Copies k n)) :
      (∏ u, liftMatrix X P u (σ u)) =
        if works P σ then monomial X (hist (record σ).1) else 0 := by
    by_cases h : works P σ
    · rw [ite_eq_left h,ones]
      simp only [liftMatrix,Matrix.of_apply,ite_eq_left (h _)]
      rw [Fintype.prod_prod_type]
      rfl
    rw [ite_eq_right h]
    unfold works at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    exact prod_eq_zero (mem_univ v) (ite_eq_right hv)
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply,term]
  rw [← sum_filter, ← sum_filter]
  exact sum_bij' (fun σ _ => record σ) (fun a ha => recover (mem_filter.mp ha).2)
    (fun _ h => mem_filter.mpr ⟨mem_univ _,hit_of_work (mem_filter.mp h).2⟩)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩)
    (fun _ h => replay (mem_filter.mp h).2) (fun _ h => reads (mem_filter.mp h).2)
    (fun _ _ => rfl)

theorem uniform (a : Couple k n) :
    (∑ P : Blocks k n, if hits P a then (1:ℝ) else 0) / (Fintype.card (Blocks k n):ℝ) =
      if aligned a then prob n (hist a.1) else 0 := by
  let ok (i j : Fin k) (σ : Perm (Fin n)) := ∀ t, a.1 i t = j ↔ a.2 j (σ t) = i
  let f (i j : Fin k) (σ : Perm (Fin n)) : ℝ := if ok i j σ then 1 else 0
  have split (P : Blocks k n) : (if hits P a then (1:ℝ) else 0) =
      ∏ i, ∏ j, f i j (P i j) := by
    simp only [f,prod_boole,mem_univ,forall_const,hits,ok]
    split_ifs with h
    · exact ite_eq_left h
    · exact ite_eq_right h
  have hc : (Fintype.card (Blocks k n):ℝ) = ∏ _ : Fin k, ∏ _ : Fin k, (n.factorial:ℝ) := by
    simp [Blocks,Fintype.card_perm]
  rw [← all_blocks, hc]
  simp only [split]
  rw [← Fintype.prod_sum (fun i (p : Fin k → Perm (Fin n)) => ∏ j, f i j (p j)),
    ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fintype.prod_sum (f i), ← prod_div_distrib]
  exact prod_congr rfl fun j _ => block (a.1 i) (a.2 j) j i

/-- The permutation blocks are independently uniform over all choices.
No support, positivity or asymptotic assumption enters this identity. -/
theorem average (X : Fin k → Fin k → ℝ) (n : ℕ) : expectation n X = evaluate n X := by
  rw [expectation,← sum_profiles]
  simp only [fixed_lift]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have h := congrArg (· * monomial X (hist a.1)) (uniform a)
  simpa only [div_mul_eq_mul_div, sum_mul, ite_mul, one_mul, zero_mul] using h

end Margin.Parts
