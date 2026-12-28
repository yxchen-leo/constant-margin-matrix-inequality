module

public import MatrixStatement
public import HKV28.Edge
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
The general (non-strict) inequality is due to the public HKV28 proof at
https://github.com/yukiiqwq245/Math/tree/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28 .
This file only translates the coefficient claim to the MathOverflow formulation
registered as mo-198423. The separate final file supplies HKV.coefficientwise.
-/

noncomputable section
open HKV Finset OMA.S_mo_198423
open scoped Classical BigOperators

namespace TableTranslation

variable {n r s : ℕ}

def toA (C : Table n (r+s)) (x : Split r s C) : Sq n (Fin (r+1)) :=
  fun i j => ⟨x.val.1.val i j, Nat.lt_succ_of_le (rowBound (x.val.1.property.1 i) j)⟩

lemma add (C : Table n (r+s)) (x : Split r s C) (i j : Fin n) :
    x.val.1.val i j + x.val.2.val i j = C.val i j :=
  congrArg (fun Q : Table n (r+s) => Q.val i j) x.property

lemma mem (C : Table n (r+s)) (x : Split r s C) :
    toA C x ∈ lowerMatrices r C.val := by
  rw [lowerMatrices, mem_filter]
  refine ⟨mem_univ _, x.val.1.property, ?_⟩
  intro i j
  exact (add C x i j) ▸ Nat.le_add_right (x.val.1.val i j) (x.val.2.val i j)

lemma inj (C : Table n (r+s)) : Function.Injective (toA C) := by
  intro x y h
  apply Subtype.ext
  have h₁ : x.val.1.val = y.val.1.val := by
    funext i j
    exact congrArg (fun f : Sq n (Fin (r+1)) => (f i j).val) h
  apply Prod.ext (Subtype.ext h₁)
  apply Subtype.ext
  funext i j
  have hx := add C x i j
  rw [h₁] at hx
  exact Nat.add_left_cancel (hx.trans (add C y i j).symm)

lemma onto (C : Table n (r+s)) (A : Sq n (Fin (r+1)))
    (h : A ∈ lowerMatrices r C.val) : ∃ x : Split r s C, toA C x = A := by
  rw [lowerMatrices, mem_filter] at h
  let U : Table n r := ⟨fun i j => (A i j).val, h.2.1⟩
  let D : Sq n ℕ := fun i j => C.val i j - U.val i j
  have eq : ∀ i j, U.val i j + D i j = C.val i j :=
    fun i j => Nat.add_sub_of_le (h.2.2 i j)
  have val : Marg s D := by
    constructor
    · intro i
      apply Nat.add_left_cancel (n := r)
      calc
        r + ∑ j, D i j = ∑ j, (U.val i j + D i j) := by
          rw [sum_add_distrib, U.property.1]
        _ = r + s := by simp only [eq, C.property.1]
    · intro j
      apply Nat.add_left_cancel (n := r)
      calc
        r + ∑ i, D i j = ∑ i, (U.val i j + D i j) := by
          rw [sum_add_distrib, U.property.2]
        _ = r + s := by simp only [eq, C.property.2]
  let V : Table n s := ⟨D, val⟩
  have rel : merge (U,V) = C := Subtype.ext (funext fun i => funext (eq i))
  exact ⟨⟨(U,V),rel⟩, rfl⟩

lemma cell {a b d : ℕ} (e : a+b=d) (h₁ : a≤r) (h₂ : b≤s) :
    cf r a * cf s b / cf (r+s) d =
      normJ r s * (bin d a / bin (r+s-d) (r-a)) := by
  have ha : 0 < bin d a := bin_pos (by omega)
  have hb : 0 < bin (r+s-d) (r-a) := bin_pos (by omega)
  have sym : bin d b = bin d a := by
    unfold bin
    rw [Nat.choose_symm_of_eq_add (n:=d) (a:=a) (b:=b) e.symm]
  rw [edge_cf e h₁ h₂, sym, law]
  field_simp [ha.ne', hb.ne', (J_pos r s).ne']

lemma factor (C : Table n (r+s)) (x : Split r s C) :
    (coeff r x.val.1.val * coeff s x.val.2.val / coeff (r+s) C.val) *
      normJ r s ^ (2*(n:ℤ) - (n:ℤ)^2) =
    ∏ i, ∏ j, bin (C.val i j) (toA C x i j).val /
           bin (r+s-C.val i j) (r-(toA C x i j).val) := by
  have hj := (J_pos r s).ne'
  have eq (i j : Fin n) := cell (add C x i j)
    (rowBound (x.val.1.property.1 i) j) (rowBound (x.val.2.property.1 i) j)
  have hp : normJ r s ^ (2*(n:ℤ) - (n:ℤ)^2) =
      normJ r s ^ (2*n) / normJ r s ^ (n*n) := by
    rw [show (2*(n:ℤ) - (n:ℤ)^2) = ((2*n : ℕ):ℤ) - ((n*n : ℕ):ℤ) by push_cast; ring,
        zpow_sub₀ hj, zpow_natCast, zpow_natCast]
  rw [table_ratio, hp]
  simp only [eq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, toA]
  field_simp [hj]

lemma identity (C : Table n (r+s)) :
    conv r s C / coeff (r+s) C.val * normJ r s ^ (2*(n:ℤ) - (n:ℤ)^2) =
      ∑ A ∈ lowerMatrices r C.val, ∏ i, ∏ j,
        bin (C.val i j) (A i j).val / bin (r+s-C.val i j) (r-(A i j).val) := by
  simp only [conv, Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_bij (fun x _ => toA C x)
  · exact fun x _ => mem C x
  · exact fun _ _ _ _ h => inj C h
  · intro A h
    obtain ⟨x,hx⟩ := onto C A h
    exact ⟨x,mem_univ _,hx⟩
  · exact fun x _ => factor C x

theorem of_coeff
    (proof : ∀ {k u v : ℕ} (C : Table k (u+v)), coeff (u+v) C.val ≤ conv u v C) :
    Target := by
  intro k M N _ _ hMN B hm
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hMN.le
  let C : Table k (M+s) := ⟨B,hm⟩
  have hpos : 0 < coeff (M+s) C.val := coeff_pos _ _
  have h : 1 ≤ conv M s C / coeff (M+s) C.val := (one_le_div hpos).2 (proof C)
  have hJ : 0 < normJ M s ^ (2*(k:ℤ) - (k:ℤ)^2) := zpow_pos (J_pos M s) _
  have v := mul_le_mul_of_nonneg_right h hJ.le
  rw [one_mul, identity C] at v
  unfold normJ bin at v
  change ((↑((M+s).choose M) : ℝ) ^ (2*(k:ℤ)-(k:ℤ)^2)) ≤
    ∑ A ∈ lowerMatrices M B, ∏ i, ∏ j,
      ((B i j).choose (A i j).val : ℝ) / ((M+s-B i j).choose (M-(A i j).val) : ℝ) at v
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact v

end TableTranslation
