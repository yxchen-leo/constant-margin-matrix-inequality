module

public import ApplyDouble
public import DegreeLifts

@[expose] public section

/-! Unrestricted consequences for the mean permanent over uniform permutation blocks.
The expansion, including its normalization, is proved in LiftAverage. -/
noncomputable section
namespace Margin.Cross
open Filter Topology
set_option autoImplicit false

variable {k m : ℕ}

theorem expectation (X : Fin k → Fin k → ℝ) (n : ℕ) :
    Parts.expectation n X = evaluate n X := Parts.average X n

theorem expectation_equality {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Parts.expectation (m+l) X ≤ Parts.expectation m X * Parts.expectation l X ∧
    (Parts.expectation (m+l) X = Parts.expectation m X * Parts.expectation l X ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  simp only [expectation]
  exact evaluations_all_orders hm hl hx

theorem degree_product {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Bethe.degree X (m+l) ^ (m+l) ≤ Bethe.degree X m ^ m * Bethe.degree X l ^ l ∧
    (Bethe.degree X (m+l) ^ (m+l) = Bethe.degree X m ^ m * Bethe.degree X l ^ l ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  rw [Bethe.degree_eq, Independent.root_power hx (Nat.add_pos_left hm _),
    Independent.root_power hx hm, Independent.root_power hx hl]
  exact evaluations_all_orders hm hl hx

theorem permutation_lift_limit {L : ℕ} (hL : 0 < L)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (Bethe.degree X) atTop
      (𝓝 (sInf (Bethe.degree X '' Set.Ici L))) := by
  rw [Bethe.degree_eq]
  exact root_limit_all_orders hL hx

end Margin.Cross
