import ApplyDouble

/-!
# Identifying the average over independent permutation lifts

The external definition HKV.F averages the permanent itself. Its
expansion theorem is due to yukiiqwq245. The lemmas below identify
the coefficients and index set with those used by Margin.evaluate.
-/

noncomputable section
namespace Margin.Cross
open Finset Filter Topology
open scoped Classical
variable {k m n : ℕ}

theorem cell_factor (n c : ℕ) :
    HKV.cf n c = (CoverMass.factor n c : ℝ) / HKV.fact n := by
  rw [HKV.cf,CoverMass.factor]
  push_cast
  unfold HKV.fact
  rw [div_div,mul_comm _ (n.factorial:ℝ)]

theorem coefficient_matches (n : ℕ) (C : Table k) :
    HKV.coeff n C = (Margin.coeff n C:ℝ) := by
  have e : ((n.factorial:ℝ) ^ (2*(k:ℤ)-(k:ℤ)^2)) =
      (HKV.fact n) ^ (2*k) / (HKV.fact n) ^ (k*k) := by
    have hp := HKV.fact_ne n
    change HKV.fact n ^ (2*(k:ℤ)-(k:ℤ)^2) = _
    rw [zpow_sub₀ hp,← zpow_natCast,← zpow_natCast _ (k*k)]
    push_cast
    rw [sq]
  rw [HKV.coeff,Margin.coeff,CoverMass.coeff,Fintype.prod_prod_type]
  push_cast
  simp only [cell_factor,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,e]
  ring

theorem expectation (X : Fin k → Fin k → ℝ) (n : ℕ) :
    HKV.F n X = evaluate n X := by
  rw [HKV.expansion,evaluate]
  symm
  apply Finset.sum_bij (fun A h => (⟨entries A,(mem_matrices A).mp h⟩ : HKV.Table k n))
  · intro A h
    exact mem_univ _
  · intro A h D h' he
    have e : entries A = entries D := congrArg Subtype.val he
    funext i j
    exact Fin.ext (congrFun (congrFun e i) j)
  · intro C _
    have h : hasMargins n C.val := C.property
    let A : Box k n := fun i j => ⟨C.val i j,Nat.lt_succ_of_le (bound h i j)⟩
    exact ⟨A,(mem_matrices _).mpr h,Subtype.ext rfl⟩
  · intro A _
    rw [coefficient_matches]
    rfl

theorem expectation_equality {l : ℕ} (hk : 0 < k) (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    HKV.F (m+l) X ≤ HKV.F m X * HKV.F l X ∧
    (HKV.F (m+l) X = HKV.F m X * HKV.F l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  simp only [expectation]
  exact evaluations_all_orders hk hm hl hx

theorem permutation_lift_limit {L : ℕ} (hk : 0 < k) (hL : 0 < L)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (fun n => HKV.permB n X) atTop
      (𝓝 (sInf ((fun n => HKV.permB n X) '' Set.Ici L))) := by
  have he : (fun n => HKV.permB n X) = degreeRoot X := by
    funext n
    rw [HKV.permB,expectation,degreeRoot]
  rw [he]
  exact root_limit_all_orders hk hL hx

end Margin.Cross

#print axioms Margin.Cross.coefficient_matches
#print axioms Margin.Cross.expectation
#print axioms Margin.Cross.expectation_equality
#print axioms Margin.Cross.permutation_lift_limit
