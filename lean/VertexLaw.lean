module

public import Attachment
public import GroupBounds
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Finite independent vertex experiments. Refreshing one vertex and integrating
a matched group is a conditional expectation identity with no regularity hypothesis. -/
noncomputable section
namespace Margin.Sample
open Finset Margin.Polar
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {V I E : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] {n : ℕ}


abbrev State (V I : Type) (n : ℕ) := V → Row I n
abbrev Port (V I : Type) := V × I

structure Setup (V I : Type) [Fintype I] (n : ℕ) where
  sizes : V → I → ℕ
  quota : V → ℕ
  total : ∀ v, ∑ j, sizes v j = n
  pos : ∀ v, 0 < quota v
  le : ∀ v, quota v ≤ n

namespace Setup
variable (P : Setup V I n)

def dist (v : V) := law n (P.quota v) (P.sizes v)
def base (a : State V I n) := ∏ v, P.dist v (a v)
def width (e : Port V I) := P.sizes e.1 e.2
def prob (v : V) := (P.quota v:ℝ)/n

def size (e : Port V I) (a : State V I n) := (a e.1 e.2).val

def Valid (w : State V I n → ℝ) := ∀ a, w a ≠ 0 → P.base a ≠ 0

def Marginal (w : State V I n → ℝ) :=
  ∀ (v : V) (f : Row I n → ℝ), (∑ a, w a * f (a v)) = ∑ y, P.dist v y * f y

def Free (v : V) (w : State V I n → ℝ) :=
  ∀ a y, w a * P.dist v y = w (Function.update a v y) * P.dist v (a v)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem width_le (e : Port V I) : P.width e ≤ n :=
  (single_le_sum (f:=P.sizes e.1) (fun _ _ => Nat.zero_le _) (mem_univ e.2)).trans_eq (P.total _)

omit [Fintype V] [DecidableEq V] in
theorem dist_total (v : V) : ∑ y, P.dist v y = 1 :=
  law_total (P.total v) (P.le v)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem dist_nonneg (v : V) (y : Row I n) : 0 ≤ P.dist v y := law_nonneg ..

theorem base_total : ∑ a, P.base a = 1 := by
  simp only [base,← Fintype.prod_sum,P.dist_total,prod_const_one]

omit [DecidableEq I] [DecidableEq V] in
theorem base_nonneg (a : State V I n) : 0 ≤ P.base a :=
  prod_nonneg fun _ _ => P.dist_nonneg ..

omit [DecidableEq I] in
theorem base_free (v : V) : P.Free v P.base :=
  fun a y => by
    rw [base,base,Fintype.prod_eq_mul_prod_subtype_ne _ v,
      Fintype.prod_eq_mul_prod_subtype_ne _ v]
    simp only [Function.update_self,fun t : {u // u ≠ v} => Function.update_of_ne t.property y a,
      mul_comm,mul_left_comm]

omit [Fintype V] [DecidableEq I] in
def refresh (v : V) : State V I n × Row I n ≃ State V I n × Row I n :=
  let f : State V I n × Row I n → State V I n × Row I n :=
    fun t => (Function.update t.1 v t.2, t.1 v)
  have e : Function.Involutive f := fun t => by simp [f,Function.update_idem]
  ⟨f,f,e,e⟩

variable {P}
theorem Free.integrate {v : V} {w : State V I n → ℝ} (h : P.Free v w)
    {R : Type} [CommSemiring R] [Algebra ℝ R] (F : State V I n → R) :
    (∑ a, algebraMap ℝ R (w a) * F a) =
      ∑ a, algebraMap ℝ R (w a) * ∑ y, algebraMap ℝ R (P.dist v y) * F (Function.update a v y) :=
  let G := fun t : State V I n × Row I n =>
    algebraMap ℝ R (w t.1 * P.dist v t.2) * F t.1
  have e (t : State V I n × Row I n) : G (refresh v t) =
      algebraMap ℝ R (w t.1 * P.dist v t.2) * F (Function.update t.1 v t.2) :=
    congrArg (fun b => algebraMap ℝ R b * F (Function.update t.1 v t.2)) (h t.1 t.2).symm
  calc
    _ = ∑ t, G t := by
      rw [Fintype.sum_prod_type]
      simp only [G,← sum_mul, ← map_sum, ← mul_sum, P.dist_total,mul_one]
    _ = ∑ t, G (refresh v t) := ((refresh v).sum_comp G).symm
    _ = _ := by simp only [Fintype.sum_prod_type,e,map_mul,mul_assoc,mul_sum]

variable (P)
theorem base_marginal : P.Marginal P.base :=
  fun v f => by
    simpa only [show ∀ x, algebraMap ℝ ℝ x = x from fun x => rfl,Function.update_self,← sum_mul,P.base_total,one_mul] using
      (P.base_free v).integrate (R:=ℝ) (fun a => f (a v))

omit [DecidableEq I] [DecidableEq V] in
theorem raw_spec {a : State V I n} (h : P.base a ≠ 0) (v : V) :
    (∑ i, (a v i).val) = P.quota v ∧ ∀ i, (a v i).val ≤ P.sizes v i :=
  law_spec (prod_ne_zero_iff.mp h v (mem_univ _))

omit [DecidableEq I] [DecidableEq V] in
theorem bounds {a : State V I n} (h : P.base a ≠ 0) (e : Port V I) :
    size e a ≤ P.width e ∧ size e a ≤ P.quota e.1 ∧
        P.quota e.1 - size e a ≤ n-P.width e :=
  law_bound (P.total _) (prod_ne_zero_iff.mp h e.1 (mem_univ _)) e.2

def expn (M : Finset (Port V I)) (e : Port V I) (a : State V I n) :=
  if e ∈ M then 0 else size e a

def index (M : Finset (Port V I)) (e : Port V I) :=
  if e ∈ M then (0:ℝ) else P.width e * P.prob e.1

def Poly (M : Finset (Port V I)) (w : State V I n → ℝ) : Prop :=
  Stable (expn M) (fun a => (w a:ℂ))

theorem initial : Poly (∅ : Finset (Port V I)) P.base :=
  fun z hz =>
    have h (v : V) : (∑ y, (P.dist v y:ℂ) * (∏ i, z (v,i) ^ (y i).val)) ≠ 0 :=
      ne_of_eq_of_ne (law_series (P.total v) _ _) (average_ne _ (P.total v) (P.le _)
        (fun i => z (v,i)) (fun _ => hz _))
    ne_of_eq_of_ne (by simp only [form,base,expn,notMem_empty,ite_false,size,
      Fintype.prod_prod_type,Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib])
      ((prod_ne_zero_iff (s:=univ)).mpr (fun v _ => h v))

theorem qualified {M : Finset (Port V I)} {w : State V I n → ℝ} (hn : ∀ a, 0 ≤ w a)
    (hs : ∑ a, w a = 1) (hm : P.Marginal w) (hp : Poly M w) :
    Binary.Good (expn M) w (P.index M) :=
  have e : P.index M = ForestSample.mean w (expn M) :=
    funext fun i => if hi : i ∈ M then by simp [index,expn,hi, ForestSample.mean] else
      have H := (hm i.1 (fun y => ((y i.2).val:ℝ)))
      by simpa only [index,expn,hi,ite_false,size,ForestSample.mean,width,prob,dist,mul_comm]
        using ((by simpa only [mul_comm] using H : (∑ a, ((a i.1 i.2).val:ℝ) * w a) =
          ∑ y, ((y i.2).val:ℝ) * P.dist i.1 y).trans
          (law_mean (P.total _) i.2 (P.pos _) (P.le _))).symm
  ⟨hn,hp,e.symm ▸ ForestSample.lower w (expn M) hn hs⟩

end Setup

end Margin.Sample
