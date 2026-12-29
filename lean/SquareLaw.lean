module

public import SplitGroups
public import CrossDouble

@[expose] public section

/-! The vertex experiment on a square matrix. At columns the exponents count
unselected positions so common selections give complementary exponents. -/
noncomputable section
namespace Margin.Board
open Finset Cross Sample Sample.Setup
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k}


abbrev Vertex (k : ℕ) := Fin k ⊕ Fin k
abbrev Config (k n : ℕ) := State (Vertex k) (Fin k) n
abbrev Place (k : ℕ) := Port (Vertex k) (Fin k)

structure Input (m n : ℕ) (B : Table k) : Prop where
  pos : 0 < m
  lt : m < n
  marg : hasMargins n B

def left (e : Cell k) : Place k := (.inl e.1,e.2)
def right (e : Cell k) : Place k := (.inr e.2,e.1)
def side (e : Cell k) (b : Bool) : Place k := if b then left e else right e
def ends (e : Cell k) (b : Bool) := (side e b).1

def data (h : Input m n B) : Setup (Vertex k) (Fin k) n where
  sizes := Sum.elim B (fun j i => B i j)
  quota := Sum.elim (fun _ => m) (fun _ => n-m)
  total := fun v => match v with
    | .inl i => h.marg.1 i
    | .inr j => h.marg.2 j
  pos := fun v => match v with
    | .inl _ => h.pos
    | .inr _ => Nat.sub_pos_of_lt h.lt
  le := fun v => match v with
    | .inl _ => h.lt.le
    | .inr _ => Nat.sub_le ..

def net (h : Input m n B) : Links (data h) (Cell k) where
  atEnd := side
  apart := by
    rintro ⟨i,j⟩ ⟨x,y⟩ b c
    cases b <;> cases c <;> simp [side,left,right,and_comm]
  linked e := ⟨by simp [side,left,right],rfl,Nat.add_sub_of_le h.lt.le⟩

def a₁ (a : Config k n) (i j : Fin k) := (a (.inl i) j).val
def a₂ (a : Config k n) (i j : Fin k) := (a (.inr j) i).val

theorem base_sum (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) :
    (∀ i, (∑ j, a₁ a i j) = m) ∧ (∀ j, (∑ i, a₂ a i j) = n-m) :=
  ⟨fun i => ((data h).raw_spec ha (.inl i)).1,fun j => ((data h).raw_spec ha (.inr j)).1⟩

theorem base_bounds (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) (i j) :
    a₁ a i j ≤ B i j ∧ a₁ a i j ≤ m ∧ m - a₁ a i j ≤ n - B i j :=
  (data h).bounds ha (left (i,j))

theorem base_bounds' (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) (i j) :
    a₂ a i j ≤ B i j ∧ a₂ a i j ≤ n-m ∧ n-m-a₂ a i j ≤ n-B i j :=
  (data h).bounds ha (right (i,j))

abbrev Split (m : ℕ) (B : Table k) := {A // A ∈ lowerMatrices m B}

def config (h : Input m n B) (A : Split m B) : Config k n
  | .inl i, j => ⟨(A.val i j).val,Nat.lt_succ_of_le
      ((Nat.le_of_lt_succ (A.val i j).isLt).trans h.lt.le)⟩
  | .inr j, i => ⟨B i j - (A.val i j).val,Nat.lt_succ_of_le
      ((Nat.sub_le ..).trans (bound h.marg i j))⟩

theorem injective (h : Input m n B) : Function.Injective (config h) :=
  fun _ _ e => Subtype.ext (funext fun i => funext fun j =>
    Fin.ext (congrArg (fun a : Config k n => (a (.inl i) j).val) e))

theorem matched (h : Input m n B) {a : Config k n} {e : Cell k} (he : (net h).kernel e a ≠ 0) :
    a₁ a e.1 e.2 + a₂ a e.1 e.2 = B e.1 e.2 :=
  Classical.byContradiction fun hne => he (ite_eq_right hne)

theorem covers (h : Input m n B) (a : Config k n) (ha : (net h).weight univ a ≠ 0) :
    ∃ A, config h A = a :=
  have ha' := (net h).weight_valid univ a ha
  have hc := base_sum h ha'
  have eq (i j) : a₁ a i j + a₂ a i j = B i j :=
    matched h (e:=(i,j)) (prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) _ (mem_univ _))
  have col (j) : (∑ i, a₁ a i j) = m :=
    have he := (sum_congr (s₁:=univ) rfl fun i _ => eq i j).trans (h.marg.2 j)
    by rw [sum_add_distrib,hc.2] at he; have := h.lt; omega
  let u : Box k m := fun i j => ⟨a₁ a i j,Nat.lt_succ_of_le (base_bounds h ha' i j).2.1⟩
  let A : Split m B := ⟨u,(legal_iff u).mpr ⟨⟨hc.1,col⟩,fun i j => (base_bounds h ha' i j).1⟩⟩
  ⟨A,funext fun v => match v with
    | .inl i => funext fun j => Fin.ext rfl
    | .inr j => funext fun i => Fin.ext (show B i j - a₁ a i j = a₂ a i j from
        (congrArg (· - a₁ a i j) (eq i j).symm).trans (Nat.add_sub_cancel_left ..))⟩

def hits (B : Table k) (A : Box k m) (i j : Fin k) := ((B i j).choose (A i j).val:ℝ)

theorem left_dist (h : Input m n B) (A : Split m B) (i : Fin k) :
    (data h).dist (.inl i) (config h A (.inl i)) =
      (∏ j, hits B A.val i j) / n.choose m :=
  congrArg (· / (n.choose m:ℝ)) (ite_eq_left (((legal_iff _).mp A.property).1.1 i))

theorem right_dist (h : Input m n B) (A : Split m B) (j : Fin k) :
    (data h).dist (.inr j) (config h A (.inr j)) =
      (∏ i, hits B A.val i j) / n.choose m :=
  have he := complement h.marg A.property
  have hd := ((legal_iff _).mp A.property).2
  show ways (fun i => B i j) (n-m) (config h A (.inr j)) / n.choose (n-m) = _ from
    by
      simp only [Nat.choose_symm h.lt.le,ways,config,he.2 j,ite_true,hits,fun i => Nat.choose_symm (hd i j)]

theorem base_formula (h : Input m n B) (A : Split m B) :
    (data h).base (config h A) =
    (∏ e : Cell k, hits B A.val e.1 e.2 * hits B A.val e.1 e.2) /
      (n.choose m:ℝ)^(2*k) := by
  simp only [base,Fintype.prod_sum_type,left_dist,right_dist,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,Fintype.prod_prod_type,prod_mul_distrib,div_mul_div_comm]
  rw [prod_comm (f:=fun j i => hits B A.val i j),two_mul,pow_add]

theorem cancel (h : Input m n B) (A : Split m B) (e : Cell k) :
    hits B A.val e.1 e.2 * hits B A.val e.1 e.2 * (net h).kernel e (config h A) =
      (localMass m n (B e.1 e.2) (A.val e.1 e.2).val : ℝ) :=
  let u := (A.val e.1 e.2).val
  let b := B e.1 e.2
  have hd : u ≤ b := ((legal_iff _).mp A.property).2 _ _
  have hp : (b.choose u:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  have hu : u ≤ m := Nat.le_of_lt_succ (A.val e.1 e.2).isLt
  have H : (net h).kernel e (config h A) = (hyper n m b u)⁻¹ :=
    ite_eq_left (Nat.add_sub_of_le hd)
  by
    rw [H,hyper,ite_eq_left hu,localMass]
    simp only [hits,u,b,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
    field_simp

theorem contribution (h : Input m n B) (A : Split m B) :
    (net h).weight univ (config h A) =
      ((Cross.mass n B A.val / reference k m n:ℚ):ℝ) := by
  rw [Links.weight,base_formula,div_mul_eq_mul_div,← prod_mul_distrib]
  simp only [cancel h A, Fintype.prod_prod_type, Cross.mass,reference,Rat.cast_div,
    Rat.cast_prod, Rat.cast_pow,Rat.cast_natCast]

/-- Full matching gives exactly (1.1), including zero entries and k=0. -/
theorem full (h : Input m n B) : (∑ a, (net h).weight univ a) = (Z m n B:ℝ) :=
  have e := Fintype.sum_of_injective (config h) (injective h)
    (fun A => ((Cross.mass n B A.val / reference k m n:ℚ):ℝ)) ((net h).weight univ)
    (fun a he => Classical.byContradiction fun h' => he (covers h a h'))
    (fun A => (contribution h A).symm)
  e.symm.trans (by
    rw [Z,W,sum_div,Rat.cast_sum]
    exact (sum_subtype (lowerMatrices m B) (p:=fun a => a ∈ lowerMatrices m B) (fun _ => Iff.rfl)
      (fun a => ((Cross.mass n B a / reference k m n:ℚ):ℝ))).symm)

def need (B : Table k) (a : Config k n) (i j : Fin k) := B i j - a₂ a i j

theorem need_col (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) (j) :
    ∑ i, need B a i j = m :=
  calc
    _ = (∑ i, B i j) - ∑ i, a₂ a i j :=
      sum_tsub_distrib _ fun i _ => (base_bounds' h ha i j).1
    _ = _ := by rw [h.marg.2 j,(base_sum h ha).2 j,Nat.sub_sub_self h.lt.le]

theorem reserve_row (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) (r : Fin k)
    (he : ∀ i, i ≠ r → ∀ j, a₁ a i j = need B a i j) :
    ∑ j, need B a r j = m :=
  have e : (∑ i, ∑ j, need B a i j) = ∑ _i : Fin k, m := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => need_col h ha _
  have et (i : {i // i ≠ r}) : ∑ j, need B a i.val j = m :=
    (sum_congr rfl (fun j _ => (he _ i.property j).symm)).trans ((base_sum h ha).1 _)
  by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ r,Fintype.sum_eq_add_sum_subtype_ne (fun _ => m) r] at e
    simpa only [et,add_left_inj] using e

theorem reserve_edge (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) (e : Cell k)
    (he : ∀ f : Cell k, f ≠ e → a₁ a f.1 f.2 = need B a f.1 f.2) :
    a₁ a e.1 e.2 + a₂ a e.1 e.2 = B e.1 e.2 :=
  have hs := reserve_row h ha e.1 fun i hi j =>
    he (i,j) (fun H => hi (congrArg Prod.fst H))
  have h₁ := (base_sum h ha).1 e.1
  have hi (j : {i // i ≠ e.2}) : a₁ a e.1 j.val = need B a e.1 j.val :=
    he (e.1,j.val) (fun H => j.property (congrArg Prod.snd H))
  have H := h₁.trans hs.symm
  have hj : a₁ a e.1 e.2 = need B a e.1 e.2 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ e.2,Fintype.sum_eq_add_sum_subtype_ne (need B a e.1) e.2] at H
    simpa only [hi,add_left_inj] using H
  by rw [hj,need,Nat.sub_add_cancel (base_bounds' h ha _ _).1]

theorem agree_iff (h : Input m n B) {a : Config k n} (ha : (data h).base a ≠ 0) (e : Cell k) :
    a₁ a e.1 e.2 = need B a e.1 e.2 ↔ a₁ a e.1 e.2 + a₂ a e.1 e.2 = B e.1 e.2 :=
  have := (base_bounds' h ha e.1 e.2).1
  by unfold need; omega

end Margin.Board
