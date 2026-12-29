module

public import ShellBound
public import ExchangeSign

@[expose] public section

/-! A permutation for every pair of groups.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A S T : Type} [Fintype E] [Fintype A] [Fintype S] [Fintype T]
variable (D : Panel E A)

abbrev Wiring (E S : Type) := E → Perm S
abbrev Port (E S : Type) := E × S

def over (p : Wiring E S) : Panel (Port E S) (S → A) where
  q i := D.q i.1
  r i a := D.r i.1 (a i.2)
  s i a := D.s i.1 (a (p i.1 i.2))
  row _ _ := D.row _ _
  col _ _ := D.col _ _
  mass a := ∏ s, D.mass (a s)
  positive _ := prod_pos fun _ _ => D.positive _

structure Valid : Prop where
  up : D.Opened 1
  rt : D.Opened Complex.I
  joint : ∀ e i j, i ≤ D.q e → j ≤ D.q e → ∃ a, D.r e a = i ∧ D.s e a = j

variable [DecidableEq S] (p : Wiring E S)

theorem over_open {z : ℂ} (hz : D.Opened z) : (D.over p).Opened z := by
  intro x y hx hy
  let x' := fun (s : S) (e : E) => x (e,s)
  let y' := fun (s : S) (e : E) => y (e,(p e)⁻¹ s)
  have h := (prod_ne_zero_iff (s:=univ)).mpr fun s _ =>
    hz (x' s) (y' s) (fun _ => hx _) (fun _ => hy _)
  rw [Fintype.prod_sum] at h
  refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_) h
  simp only [over,Port,Complex.ofReal_prod,prod_mul_distrib,Fintype.prod_prod_type]
  rw [prod_comm (f:=fun s e => (x' s e) ^ D.r e (a s)),
    prod_comm (f:=fun s e => (y' s e) ^ D.s e (a s))]
  congr 2
  exact prod_congr rfl fun e _ => by
    simpa [y'] using Equiv.prod_comp (p e) (fun s => y' s e ^ D.s e (a s))

theorem valid_over (h : D.Valid) : (D.over p).Valid :=
  ⟨D.over_open p h.up, D.over_open p h.rt, fun e i j hi hj =>
    let ⟨a,ha⟩ := h.joint e.1 i j hi hj
    ⟨fun _ => a, ha⟩⟩

variable {R : Type} [CommRing R] [Algebra ℝ R]

def bond (z : Port E S → R) (a : S → A) (i : Port E S) :=
  kernel (D.q i.1) (z i) (D.r i.1 (a i.2)) (D.s i.1 (a (p i.1 i.2)))

def localWeight (z : Port E S → R) (a : S → A) (s : S) :=
  algebraMap ℝ R (D.mass (a s)) * ∏ e, D.bond p z a (e,s)

def weight (z : Port E S → R) (a : S → A) :=
  algebraMap ℝ R ((D.over p).mass a) * ∏ i, D.bond p z a i

omit [Fintype A] [DecidableEq S] in
theorem weight_eq (z : Port E S → R) (a : S → A) :
    D.weight p z a = ∏ s, D.localWeight p z a s := by
  simp only [weight,localWeight,over,map_prod,prod_mul_distrib,Port,Fintype.prod_prod_type]
  rw [prod_comm]

theorem collect (z : Port E S → R) : (D.over p).Z z = ∑ a, D.weight p z a := rfl

def pressure (t : ℝ) := Real.log ((D.over p).Z fun _ => t) / Fintype.card S

theorem total_zero (p : Wiring E S) :
    (D.over p).Z (fun _ => (0:ℝ)) = D.Z (fun _ => (0:ℝ)) ^ Fintype.card S := by
  rw [collect,← card_univ,← prod_const]
  simp only [Z,Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [weight_eq]
  exact prod_congr rfl fun s _ => congrArg _ (prod_congr rfl fun e _ => by
    simp only [bond,at_zero (D.row e _) (D.col e _)])

theorem alone (t : ℝ) : (D.over (fun _ => (1:Perm Unit))).Z (fun _ => t) = D.Z (fun _ => t) := by
  rw [collect,Z]
  refine Fintype.sum_equiv (Equiv.funUnique Unit A) _ _ fun a => ?_
  rw [weight_eq,Fintype.prod_unique]
  rfl

variable [DecidableEq E]
def flip (U : Finset (Port E S)) (e : E) (s : S) (b : Bool) :=
  if (e,s) ∈ U then !b else b

def twice (p : Wiring E S) (U : Finset (Port E S)) : Wiring E (S × Bool) :=
  fun e => {
    toFun := fun (s,b) => (p e s, flip U e s b)
    invFun := fun (s,b) => ((p e)⁻¹ s, flip U e ((p e)⁻¹ s) b)
    left_inv := by rintro ⟨s,b⟩; simp [flip]; split <;> simp
    right_inv := by rintro ⟨s,b⟩; simp [flip]; split <;> simp }

def repeatOn (z : Port E S → R) (j : Port E (S × Bool)) := z (j.1,j.2.1)
def unpair : ((S × Bool) → A) ≃ (S → A) × (S → A) where
  toFun a := (fun s => a (s,true),fun s => a (s,false))
  invFun b := fun p => if p.2 then b.1 p.1 else b.2 p.1
  left_inv a := by ext ⟨s,b⟩; cases b <;> rfl
  right_inv b := rfl

omit [DecidableEq S] [DecidableEq E] [Fintype A] [Algebra ℝ R] in
theorem regroup (f : Port E (S × Bool) → R) :
    (∏ i, f i) = ∏ i : Port E S, f (i.1,i.2,true) * f (i.1,i.2,false) := by
  simp [Port,Fintype.prod_prod_type,prod_mul_distrib]

def bothWays (z : Port E S → ℝ) (U : Finset (Port E S)) (a b : S → A) (i : Port E S) :=
  if i ∈ U then
    kernel (D.q i.1) (z i) (D.r i.1 (a i.2)) (D.s i.1 (b (p i.1 i.2))) *
    kernel (D.q i.1) (z i) (D.r i.1 (b i.2)) (D.s i.1 (a (p i.1 i.2)))
  else D.bond p z a i * D.bond p z b i

omit [Fintype A] in
theorem paired (z : Port E S → ℝ) (U : Finset (Port E S)) (a b : S → A) :
    D.weight (twice p U) (repeatOn z) (unpair.symm (a,b)) =
      (D.over p).mass a * (D.over p).mass b * ∏ i, D.bothWays p z U a b i := by
  rw [weight,regroup,Algebra.algebraMap_self_apply]
  congr 1
  · simp [over,Fintype.prod_prod_type,prod_mul_distrib,unpair]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U <;> simp [unpair,bond,bothWays,twice,flip,hi,repeatOn]

theorem doubleSum (z : Port E S → ℝ) (U : Finset (Port E S)) :
    (D.over (twice p U)).Z (repeatOn z) =
      ∑ a, ∑ b, (D.over p).mass a * (D.over p).mass b * ∏ i, D.bothWays p z U a b i := by
  rw [collect,← Equiv.sum_comp unpair.symm,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => D.paired _ _ _ _ _

theorem uncrossed (z : Port E S → ℝ) :
    (D.over (twice p ∅)).Z (repeatOn z) = (D.over p).Z z ^ 2 := by
  rw [doubleSum,collect,sq,sum_mul]
  simp only [mul_sum,bothWays,notMem_empty,ite_false,prod_mul_distrib,weight,
    Algebra.algebraMap_self_apply]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem split_one (z : Port E S → ℝ) (e : Port E S) :
    (D.over p).Z z =
      ∑ a, (D.over p).piece z e a * kernel (D.q e.1) (z e)
        (D.r e.1 (a e.2)) (D.s e.1 (a (p e.1 e.2))) := by
  rw [collect]
  refine sum_congr rfl fun a _ => ?_
  rw [weight,Algebra.algebraMap_self_apply,← prod_erase_mul _ _ (mem_univ e),← mul_assoc]
  rfl

theorem single [Nonempty A] (h : D.Valid) (z : Port E S → ℝ)
    (ht : ∀ i, 0 ≤ z i) (hu : ∀ i, z i < 1) (e : Port E S) :
    (D.over (twice p {e})).Z (repeatOn z) ≤ (D.over p).Z z ^ 2 := by
  let M : Mix (S → A) (D.q e.1) :=
    ⟨(D.over p).r e, (D.over p).s e,(D.over p).piece z e, (D.over p).row e, (D.over p).col e,
      (D.over p).piece_pos ht hu e, (D.valid_over p h).joint e⟩
  have hm := M.switching ((D.over p).bi_piece (D.valid_over p h).up ht hu e) (ht e) (hu e)
  rw [doubleSum,split_one _ _ z e]
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)) hm
  rw [← prod_erase_mul _ _ (mem_univ e)]
  have he : (∏ i ∈ univ.erase e, D.bothWays p z {e} a b i) =
      (∏ i ∈ univ.erase e, D.bond p z a i) * ∏ i ∈ univ.erase e, D.bond p z b i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i hi => by simp [bothWays,(mem_erase.mp hi).1]
  rw [he]
  simp only [bothWays,mem_singleton,ite_true,M,piece,over,bond]
  ring

end Margin.Channel.Panel
