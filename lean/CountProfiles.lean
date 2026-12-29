module

public import PartitionCount
public import CrossSheets

@[expose] public section

/-! Sum over the two systems of labelled partitions with the same cell counts. -/
noncomputable section
namespace Margin.Parts
open Finset Equiv Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}


abbrev Plan (k n : ℕ) := Fin k → Fin n → Fin k
abbrev Couple (k n : ℕ) := Plan k n × Plan k n

def hist (a : Plan k n) (i j : Fin k) := count (a i) j

def flip {R : Type} (f : Fin k → Fin k → R) (i j : Fin k) := f j i

def aligned (a : Couple k n) : Prop := hist a.1 = flip (hist a.2)

def rows (n : ℕ) (B : Table k) : ℝ :=
  (n.factorial:ℝ)^k / ∏ i, ∏ j, ((B i j).factorial:ℝ)

theorem hist_total (a : Plan k n) (i : Fin k) : ∑ j, hist a i j = n :=
  (total _).trans (Fintype.card_fin _)

theorem aligned_margins {a : Couple k n} (h : aligned a) :
    hasMargins n (hist a.1) :=
  ⟨hist_total _,fun j => by rw [show hist a.1 = _ from h]; exact hist_total _ j⟩

theorem plan_count (h : ∀ i, ∑ j, B i j = n) :
    ((univ.filter fun a : Plan k n => hist a = B).card:ℝ) = rows n B := by
  have e : (univ.filter fun a : Plan k n => hist a = B) =
      univ.filter fun a => ∀ i, count (a i) = B i :=
    filter_congr fun _ _ => funext_iff
  rw [e, ← Fintype.card_subtype, Fintype.card_congr (subtypePiEquivPi
    (p:=fun i (a : Fin n → Fin k) => count a = B i)), Fintype.card_pi,
    rows, eq_div_iff (by positivity)]
  push_cast
  rw [← prod_mul_distrib]
  have ee (i : Fin k) :
      (Fintype.card {a : Fin n → Fin k // count a = B i} : ℝ) *
        (∏ j, ((B i j).factorial:ℝ)) = n.factorial := by
    rw [Fintype.card_subtype]
    exact_mod_cast word_count (h i)
  simp only [ee,prod_const,card_univ,Fintype.card_fin]

def box (a : Plan k n) : Box k n :=
  fun i j => ⟨hist a i j, Nat.lt_succ_of_le ((count_bound _ _).trans_eq (Fintype.card_fin _))⟩

theorem box_iff (a : Plan k n) (D : Box k n) : box a = D ↔ hist a = entries D :=
  ⟨fun e => congrArg entries e,fun e =>
    funext fun i => funext fun j => Fin.ext (congrFun (congrFun e i) j)⟩

open scoped Classical

theorem pair_count {D : Box k n} (hd : hasMargins n (entries D)) :
    (((univ.filter (aligned (k:=k) (n:=n))).filter fun a => box a.1 = D).card:ℝ) =
      rows n (entries D) ^ 2 := by
  have he : (univ.filter aligned).filter (fun a : Couple k n => box a.1 = D) =
      (univ.filter fun a : Plan k n => hist a = entries D) ×ˢ
        (univ.filter fun a : Plan k n => hist a = flip (entries D)) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product,mem_univ,true_and, aligned,box_iff]
    exact ⟨fun ⟨e,f⟩ => ⟨f,congrArg flip (e.symm.trans f)⟩,
      fun ⟨e,f⟩ => ⟨e.trans (congrArg flip f.symm),e⟩⟩
  rw [he, card_product, Nat.cast_mul, plan_count hd.1, plan_count (B:=flip (entries D)) hd.2]
  rw [show rows n (flip (entries D)) = rows n (entries D) from by
    unfold rows flip
    rw [prod_comm], sq]

theorem group (F : Table k → ℝ) :
    (∑ a : Couple k n, if aligned a then F (hist a.1) else 0) =
      ∑ D ∈ matrices k n, rows n (entries D) ^ 2 * F (entries D) := by
  have h : ∀ a ∈ univ.filter (aligned (k:=k) (n:=n)), box a.1 ∈ matrices k n :=
    fun _ ha => (mem_matrices _).mpr (aligned_margins (mem_filter.mp ha).2)
  rw [← sum_filter, ← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun D hd => ?_
  rw [← pair_count ((mem_matrices _).mp hd), ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun a ha => congrArg F ((box_iff _ _).mp (mem_filter.mp ha).2)

def prob (n : ℕ) (B : Table k) : ℝ :=
  ∏ i, ∏ j, (n.choose (B i j) : ℝ)⁻¹

theorem binomial {d : ℕ} (h : d ≤ n) :
    (n.choose d : ℝ)⁻¹ = (d.factorial:ℝ) * (n-d).factorial / n.factorial := by
  have hp : (n.choose d:ℝ) * d.factorial * (n-d).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hh : (0:ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos h)
  field_simp
  linarith

theorem factorization (h : hasMargins n B) :
    rows n B ^ 2 * prob n B = (coeff n B : ℝ) := by
  have ep : 0 < (n.factorial:ℝ) := by positivity
  have eb : 0 < ∏ i, ∏ j, ((B i j).factorial:ℝ) := by positivity
  have e : (n.factorial:ℝ) ^ (2*(k:ℤ)-(k:ℤ)^2) =
      ((n.factorial:ℝ) ^ k)^2 / ((n.factorial:ℝ) ^ k)^k := by
    rw [zpow_sub₀ ep.ne', ← pow_mul, ← pow_mul, mul_comm k 2, sq (k:ℤ)]
    simp only [← Nat.cast_ofNat (R:=ℤ) (n:=2), ← Nat.cast_mul, zpow_natCast]
  simp only [rows,prob,binomial (bound h _ _),coeff,CoverMass.coeff,
    CoverMass.factor,Fintype.prod_prod_type]
  push_cast
  simp only [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,e]
  field_simp

theorem sum_profiles (X : Fin k → Fin k → ℝ) (n : ℕ) :
    (∑ a : Couple k n, if aligned a then prob n (hist a.1) * monomial X (hist a.1) else 0) =
      evaluate n X := by
  rw [group (fun B => prob n B * monomial X B)]
  exact sum_congr rfl fun D hd => by
    rw [← mul_assoc, factorization ((mem_matrices D).mp hd)]

theorem all_blocks (a : Couple k n) :
    (∏ i, ∏ j, chance n (hist a.1 i j) (hist a.2 j i)) =
      if aligned a then prob n (hist a.1) else 0 := by
  by_cases h : aligned a
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
      ite_eq_left (congrFun (congrFun h i) j)
  rw [ite_eq_right h]
  unfold aligned at h
  simp only [funext_iff,flip] at h
  push Not at h
  obtain ⟨i,j,h⟩ := h
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (ite_eq_right h))

theorem ones (X : Fin k → Fin k → ℝ) (a : Plan k n) :
    monomial X (hist a) = ∏ i, ∏ t, X i (a i t) :=
  prod_congr rfl fun _ _ => prod_count _ _

theorem plan_sum {R : Type} [CommSemiring R] (Z : Fin k → Fin k → R) (n : ℕ) :
    (∑ a : Plan k n, ∏ i, ∏ t, Z i (a i t)) = ∏ i, (∑ j, Z i j) ^ n := by
  rw [← Fintype.prod_sum (fun i (f : Fin n → Fin k) => ∏ t, Z i (f t))]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => Z i j),prod_const,card_univ,Fintype.card_fin]

theorem total_one (hy : ∀ i, ∑ j, Y i j = 1) (n : ℕ) :
    (∑ a : Plan k n, monomial Y (hist a)) = 1 := by
  simp only [ones,plan_sum,hy,one_pow,prod_const_one]

end Margin.Parts
