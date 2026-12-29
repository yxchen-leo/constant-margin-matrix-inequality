module

public import CoverDefinitions
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Counting labelled partitions and the permutations carrying one partition to another. -/
noncomputable section
namespace Margin.Parts
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq J]
variable {k n : ℕ}

def count (f : I → J) (j : J) := (univ.filter fun i => f i = j).card

theorem total (f : I → J) : ∑ j, count f j = Fintype.card I := by
  simpa [count] using sum_fiberwise univ f (fun _ => (1:ℕ))

omit [Fintype J] in
theorem count_bound (f : I → J) (j : J) : count f j ≤ Fintype.card I :=
  (card_filter_le _ _).trans_eq card_univ

theorem prod_count {R : Type} [CommMonoid R] (f : I → J) (z : J → R) :
    ∏ j, z j ^ count f j = ∏ i, z (f i) := by
  rw [← prod_fiberwise univ f (fun i => z (f i))]
  exact prod_congr rfl fun j _ => (prod_const _).symm.trans
    (prod_congr rfl fun _ hi => congrArg z (mem_filter.mp hi).2.symm)

omit [Fintype I] [Fintype J] [DecidableEq J] in
def split (f g : I → J) :
    {σ : Perm I // ∀ i, g (σ i) = f i} ≃
    (∀ j, {i // f i = j} ≃ {i // g i = j}) where
  toFun σ j := subtypeEquiv σ.val fun i => by rw [σ.property]
  invFun a := ⟨ofFiberEquiv a, ofFiberEquiv_map a⟩
  left_inv _ := by ext; rfl
  right_inv a := by
    funext j
    ext ⟨i,h⟩
    subst j
    rfl

variable [DecidableEq I]

theorem ways {f g : I → J} [DecidablePred fun σ : Perm I => ∀ i, g (σ i) = f i]
    (h : count f = count g) :
    (univ.filter fun σ : Perm I => ∀ i, g (σ i) = f i).card =
      ∏ j, (count f j).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (split f g), Fintype.card_pi]
  apply prod_congr rfl
  intro j _
  have e : Fintype.card {i // f i = j} = Fintype.card {i // g i = j} := by
    simp only [Fintype.card_subtype]
    exact congrFun h j
  rw [Fintype.card_equiv (Fintype.equivOfCardEq e), Fintype.card_subtype]
  rfl

omit [DecidableEq I] [Fintype J] in
theorem count_eq {f : I → J} {g : T → J} (e : I ≃ T) (h : ∀ i, g (e i) = f i) :
    count f = count g := by
  funext j
  exact card_bij' (fun i _ => e i) (fun t _ => e.symm t)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,(h i).trans (mem_filter.mp hi).2⟩)
    (fun t ht => mem_filter.mpr ⟨mem_univ _,by rw [← h,e.apply_symm_apply]; exact (mem_filter.mp ht).2⟩)
    (fun _ _ => e.symm_apply_apply _) (fun _ _ => e.apply_symm_apply _)

theorem exists_word (b : J → ℕ) (h : ∑ j, b j = n) :
    ∃ f : Fin n → J, count f = b := by
  let e : Fin n ≃ Σ j, Fin (b j) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,h])
  refine ⟨fun a => (e a).1,(count_eq (g:=Sigma.fst) e (fun _ => rfl)).trans ?_⟩
  funext j
  rw [count, ← Fintype.card_subtype]
  have ee : {x : Σ j, Fin (b j) // x.1 = j} ≃ Fin (b j) :=
    { toFun := fun x => x.property ▸ x.val.2
      invFun := fun i => ⟨⟨j,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨i,a⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr ee).trans (Fintype.card_fin _)

theorem word_count {b : J → ℕ} (h : ∑ j, b j = n) :
    (univ.filter fun f : Fin n → J => count f = b).card * (∏ j, (b j).factorial) =
      n.factorial := by
  obtain ⟨g,hg⟩ := exists_word b h
  let S := univ.filter fun f : Fin n → J => count f = b
  let r (σ : Perm (Fin n)) (i : Fin n) := g (σ i)
  have h₁ : Set.MapsTo r (univ : Finset (Perm (Fin n))) S := fun σ _ =>
    mem_filter.mpr ⟨mem_univ _, (count_eq σ (fun _ => rfl)).trans hg⟩
  have h₂ (f : Fin n → J) (hf : f ∈ S) :
      (univ.filter fun σ => r σ = f).card = ∏ j, (b j).factorial := by
    have he := (mem_filter.mp hf).2
    have hx := ways (he.trans hg.symm)
    rw [he] at hx
    exact (congrArg card (filter_congr fun _ _ => funext_iff)).trans hx
  have h₃ := (card_eq_sum_card_fiberwise h₁).trans (sum_congr rfl h₂)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin,sum_const,smul_eq_mul] at h₃
  exact h₃.symm

/-- Two marked subsets. Their sizes must agree for a permutation to
identify them, and in that case the probability is a reciprocal binomial. -/
def chance (n a b : ℕ) : ℝ := if a=b then (n.choose a : ℝ)⁻¹ else 0

def mark (f : Fin n → J) (j : J) (i : Fin n) := decide (f i = j)

omit [Fintype J] in
theorem marked (f : Fin n → J) (j : J) :
    count (mark f j) true = count f j ∧ count (mark f j) false = n-count f j := by
  have h : count (mark f j) true = count f j := by simp [count,mark]
  have h' := total (mark f j)
  rw [Fintype.sum_bool,Fintype.card_fin,h] at h'
  exact ⟨h,by omega⟩

omit [Fintype J] in
theorem block (f g : Fin n → J) (j i : J) :
    (∑ σ : Perm (Fin n), if (∀ t, f t = j ↔ g (σ t) = i) then (1:ℝ) else 0) /
      n.factorial = chance n (count f j) (count g i) := by
  have e (σ : Perm (Fin n)) :
      (∀ t, f t = j ↔ g (σ t) = i) ↔ ∀ t, mark g i (σ t) = mark f j t := by
    apply forall_congr'
    intro t
    rw [eq_comm (a:=mark g i (σ t))]
    simp [mark]
  have ex : (univ.filter fun σ : Perm (Fin n) => ∀ t, f t = j ↔ g (σ t) = i) =
      univ.filter fun σ : Perm (Fin n) => ∀ t, mark g i (σ t) = mark f j t :=
    filter_congr fun σ _ => e σ
  rw [sum_boole,ex,chance]
  split_ifs with h
  · have he : count (mark f j) = count (mark g i) := by
      funext a
      cases a
      · rw [(marked _ _).2,(marked _ _).2,h]
      · rw [(marked _ _).1,(marked _ _).1,h]
    rw [ways he,Fintype.prod_bool,(marked _ _).1,(marked _ _).2]
    have hl := count_bound f j
    rw [Fintype.card_fin] at hl
    have ht : (n.choose (count f j):ℝ) * (count f j).factorial * (n-count f j).factorial =
        n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
    have hp : 0 < (n.choose (count f j):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hl)
    push_cast
    field_simp
    linarith
  · have hh (σ : Perm (Fin n)) : ¬∀ t, mark g i (σ t) = mark f j t := fun ha =>
      h (((marked f j).1.symm.trans (congrFun (count_eq σ ha) true)).trans (marked g i).1)
    simp [hh]

end Margin.Parts
