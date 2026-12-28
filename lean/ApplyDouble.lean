module

public import CrossEquality
public import TiltNumerical
public import HKVAnswer

@[expose] public section

/-!
# Instantiating the double-cover theorem

The coefficient comparison is due to yukiiqwq245, HKV.coefficientwise
at da72eb5945121186f9d72424a25da563e4517c8f. HKVAnswer translates it
to the original rational statement. This file uses that bound only on
doubled orders and contains no copy of the external proof.
-/

namespace Margin.Cross

variable {k m n : ℕ} {B : Fin k → Fin k → ℕ}

/-- For positive order use the translated coefficient comparison.
The empty matrix is the unique scaled permutation in order zero. -/
theorem doubled_checked (hm : 0 < m) (hn : m < n) :
    doubledBound k m n :=
  match k with
  | 0 => fun D _ =>
    have e : D = scaled (Equiv.refl (Fin 0)) n := funext fun i => Fin.elim0 i
    e.symm ▸ (perm_equality (Equiv.refl (Fin 0)) hn.le).ge
  | k+1 => fun D h => verified_MO198423 (2*(k+1)) m n (by omega) hm hn D h

theorem gap_all_orders (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (np : ¬∃ p, B = scaled p n) :
    baseline k m n < total m n B ∧
    1 + 2 / reference k m n ≤ Z m n B ^ 2 :=
  gap_of_double hm hn hb (doubled_checked hm hn) np

theorem rational_all_orders (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
    (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) :=
  equality_of_double hm hn hb (doubled_checked hm hn)

theorem quantitative_all_orders (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) (np : ¬∃ p, B = scaled p n) :
    1 + 2 / (n.choose m:ℚ)^(2*k) ≤
      (total m n B / (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2)) ^ 2 := by
  have h := (gap_all_orders hm hn hb np).2
  rw [ratio_total hn.le] at h
  exact h

theorem coefficients_all_orders (hm : 0 < m) (hn : m < n)
    (hb : hasMargins n B) :
    coeff n B ≤ convolution m n B ∧
    (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) :=
  coefficient_of_double hm hn hb (doubled_checked hm hn)

theorem evaluations_all_orders {l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    evaluate (m+l) X ≤ evaluate m X * evaluate l X ∧
    (evaluate (m+l) X = evaluate m X * evaluate l X ↔
      ∀ p q, supports X p → supports X q → p = q) :=
  evaluation_of_double hm hl hx (doubled_checked hm (by omega))

open Filter Topology

/-- No appeal to a conjectural identification of the limiting value. -/
theorem root_limit_all_orders {L : ℕ} (hL : 0 < L)
    {X : Fin k → Fin k → ℝ} (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) :=
  from_coefficients hL hx (fun _ _ hi hj _ hb _ =>
    (rational_all_orders (hL.trans_le hi) (by omega) hb).1)

end Margin.Cross
