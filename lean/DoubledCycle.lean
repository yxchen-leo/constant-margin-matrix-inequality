module

public import LowerSums

@[expose] public section

/-! A failure of the proposed comparison at a fixed grouped summand in order twelve. -/
noncomputable section
namespace Margin.Cycle
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

abbrev I := Fin 12
def base (i j : I) : ℕ := if j=i then 1 else if j=i+1 ∨ j=i+2 then 3 else 0
def twice (i j : I) := 2 * base i j
def goal (i j : I) : Fin 7 := if j=i then 1 else if j=i+1 then 5 else 0
def first (i j : I) : Fin 4 := if j=i+1 then 3 else 0
def last (i j : I) : Fin 4 := if j=i then 1 else if j=i+1 then 2 else 0

variable {A D : Box 12 3}

def fits (A D : Box 12 3) : Prop :=
  ∀ i j, (A i j).val + (D i j).val = (goal i j).val

open scoped Classical
def splits := ((lowerMatrices 3 base) ×ˢ (lowerMatrices 3 base)).filter fun p => fits p.1 p.2

def term {m : ℕ} (n : ℕ) (B : Table 12) (A : Box 12 m) :=
  weight m n B A / baseline 12 m n

def grouped := ∑ p ∈ splits, term 7 base p.1 * term 7 base p.2

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

theorem step (i : I) : i ≠ i+1 := by
  exact fun h => (show (0:I) ≠ 1 by decide) (add_left_cancel ((add_zero i).trans h))

theorem legal : hasMargins 7 base ∧ hasMargins 14 twice ∧
    goal ∈ lowerMatrices 6 twice ∧ first ∈ lowerMatrices 3 base ∧ last ∈ lowerMatrices 3 base ∧
      fits first last := by
  simp only [legal_iff,hasMargins,fits]
  decide +kernel

theorem row (ha : hasMargins 3 (entries A)) (h : fits A D) (i : I) :
    (A i i).val + (A i (i+1)).val = 3 := by
  refine Eq.trans ?_ (ha.1 i)
  symm
  refine sum_eq_add_of_mem _ _ (mem_univ _) (mem_univ _) (step i) fun j _ hj => ?_
  have e := h i j
  simp [goal,hj.1,hj.2] at e
  exact congrArg Fin.val e.1

theorem column (ha : hasMargins 3 (entries A)) (h : fits A D) (i : I) :
    (A (i+1) (i+1)).val + (A i (i+1)).val = 3 := by
  refine Eq.trans ?_ (ha.2 (i+1))
  symm
  refine sum_eq_add_of_mem _ _ (mem_univ _) (mem_univ _) (step i).symm fun j _ hj => ?_
  have h' : i+1 ≠ j+1 := fun e => hj.2 (add_right_cancel e.symm)
  have e := h j (i+1)
  simp [goal,hj.1.symm,h'] at e
  exact congrArg Fin.val e.1

theorem diagonal (ha : hasMargins 3 (entries A)) (h : fits A D) (i : I) :
    (A i i).val = (A 0 0).val := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have e := Nat.add_right_cancel ((column ha h i.castSucc).trans (row ha h i.castSucc).symm)
    rw [Fin.coeSucc_eq_succ] at e
    exact e.trans ih

theorem choice (ha : hasMargins 3 (entries A)) (h : fits A D) (h0 : (A 0 0).val = 0) :
    A = first ∧ D = last := by
  have he (i j : I) : (A i j).val = (first i j).val ∧ (D i j).val = (last i j).val := by
    have h₁ := (diagonal ha h i).trans h0
    have h₂ := row ha h i
    have h₃ := h i j
    by_cases hj : j = i
    · subst j
      simp only [first,last,goal,ite_true,ite_eq_right (step i)] at h₃ ⊢
      omega
    by_cases ht : j=i+1
    · subst j
      simp only [first,last,goal,ite_true,ite_eq_right hj] at h₃ ⊢
      omega
    simp only [first,last,goal,ite_eq_right hj,ite_eq_right ht] at h₃ ⊢
    omega
  exact ⟨funext fun i => funext fun j => Fin.ext (he i j).1,
    funext fun i => funext fun j => Fin.ext (he i j).2⟩

theorem possibilities {A D : Box 12 3} (ha : hasMargins 3 (entries A))
    (hd : hasMargins 3 (entries D)) (h : fits A D) :
    (A,D) = (first,last) ∨ (A,D) = (last,first) := by
  have h₀ : (A 0 0).val + (D 0 0).val = 1 := h 0 0
  rcases (show (A 0 0).val = 0 ∨ (D 0 0).val = 0 by omega) with hz|hz
  · obtain ⟨e,e'⟩ := choice ha h hz
    exact Or.inl (Prod.ext e e')
  have he : fits D A := fun i j => (Nat.add_comm _ _).trans (h i j)
  obtain ⟨e,e'⟩ := choice hd he hz
  exact Or.inr (Prod.ext e' e)

theorem only_two (s : Finset (Box 12 3)) (hs : ∀ A ∈ s, hasMargins 3 (entries A))
    (hf : first ∈ s) (hl : last ∈ s) (he : fits first last) :
    ((s ×ˢ s).filter fun p => fits p.1 p.2) = {(first,last),(last,first)} := by
  apply Subset.antisymm
  · rintro ⟨A,D⟩ ha
    have hp := mem_filter.mp ha
    have hm := mem_product.mp hp.1
    rw [mem_insert,mem_singleton]
    exact possibilities (hs _ hm.1) (hs _ hm.2) hp.2
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hf,hl⟩,he⟩
  rw [mem_singleton] at hp
  subst p
  have he' : fits last first := fun i j => (Nat.add_comm _ _).trans (he i j)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hl,hf⟩,he'⟩

theorem margins {k m : ℕ} {B : Table k} (A : Box k m) (h : A ∈ lowerMatrices m B) :
    hasMargins m (entries A) := ((legal_iff A).mp h).1

attribute [local irreducible] Margin.lowerMatrices

theorem pair_set : splits = {(first,last),(last,first)} := by
  obtain ⟨_,_,_,hf,hl,he⟩ := legal
  exact only_two (lowerMatrices 3 base) (margins (B:=base)) hf hl he

theorem values_first :
    Orbit.num base first = 1 ∧ Orbit.den 7 base first = (20*4*35^9)^12 := by
  decide +kernel

theorem values_last :
    Orbit.num base last = 3^12 ∧ Orbit.den 7 base last = (15*4*4*35^9)^12 := by
  decide +kernel

theorem values_goal :
    Orbit.num twice goal = 12^12 ∧ Orbit.den 14 twice goal = (792*8*28*3003^9)^12 := by
  decide +kernel

theorem weights :
    term 7 base first = (7/16)^12 ∧ term 7 base last = (7/16)^12 ∧
      term 14 twice goal = (13/64)^12 := by
  simp only [term,Orbit.weight_frac,baseline,values_first.1,values_first.2,values_last.1,
    values_last.2,values_goal.1,values_goal.2]
  norm_num [show Nat.choose 7 3 = 35 by decide,show Nat.choose 14 6 = 3003 by decide]

theorem normalized_terms {m n : ℕ} (hm : m ≤ n) (B : Table 12) :
    (∑ A ∈ lowerMatrices m B, term n B A) = Z m n B := by
  rw [ratio_total hm,total,sum_div]
  rfl

theorem obstruction :
    hasMargins 7 base ∧ hasMargins 14 twice ∧ goal ∈ lowerMatrices 6 twice ∧
    splits = {(first,last),(last,first)} ∧
    grouped / term 14 twice goal = 2*(49/52)^12 ∧ grouped < term 14 twice goal := by
  obtain ⟨h,h',hg,_⟩ := legal
  refine ⟨h,h',hg,pair_set,?_⟩
  have ne : (first,last) ≠ (last,first) := fun e =>
    (show first 0 0 ≠ last 0 0 by decide) (congrFun (congrFun (congrArg Prod.fst e) 0) 0)
  rw [grouped,pair_set,sum_pair ne]
  norm_num [weights.1,weights.2.1,weights.2.2]

end Margin.Cycle
