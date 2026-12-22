import CrossEquality
import TiltNumerical
import HKVAnswer

/-!
# Instantiating the double-cover theorem

The coefficient comparison is due to yukiiqwq245, HKV.coefficientwise
at da72eb5945121186f9d72424a25da563e4517c8f. HKVAnswer translates it
to the original rational statement. This file uses that bound only on
doubled orders and contains no copy of the external proof.
-/

namespace Margin.Cross

variable {k m n : ℕ} {B : Table k}

/-- The imported theorem supplies the one non-strict comparison. -/
theorem doubled_checked (hk : 0 < k) (hm : 0 < m) (hn : m < n) :
    doubledBound k m n := by
  intro D h
  exact verified_MO198423 (2*k) m n (by omega) hm hn D h

theorem rational_all_orders (hk : 0 < k) (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
    (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) :=
  equality_of_double hm hn hb (doubled_checked hk hm hn)

theorem quantitative_all_orders (hk : 0 < k) (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) (np : ¬∃ p, B = scaled p n) :
    1 + 2 / (n.choose m:ℚ)^(2*k) ≤
      (total m n B / (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2)) ^ 2 := by
  have h := (gap_of_double hm hn hb (doubled_checked hk hm hn) np).2
  rw [ratio_total hn.le] at h
  exact h

theorem coefficients_all_orders (hk : 0 < k) (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) :
    coeff n B ≤ convolution m n B ∧
    (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) :=
  coefficient_of_double hm hn hb (doubled_checked hk hm hn)

theorem evaluations_all_orders {l : ℕ} (hk : 0 < k) (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) :=
  evaluation_of_double hm hl hx (doubled_checked hk hm (by omega))

open Filter Topology

/-- No appeal to a conjectural identification of the limiting value. -/
theorem root_limit_all_orders {L : ℕ} (hk : 0 < k) (hL : 0 < L)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) :=
  from_coefficients hL hx (fun _ _ hi hj _ hb _ =>
    (rational_all_orders hk (hL.trans_le hi) (by omega) hb).1)

end Margin.Cross

#print axioms Margin.Cross.rational_all_orders
#print axioms Margin.Cross.quantitative_all_orders
#print axioms Margin.Cross.coefficients_all_orders
#print axioms Margin.Cross.evaluations_all_orders
#print axioms Margin.Cross.root_limit_all_orders
