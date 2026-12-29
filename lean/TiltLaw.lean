module

public import SquareLaw

@[expose] public section

/-! Conditional binary matching with the exact correction and the allowed
exponential tilt on a row, or on the other groups. -/
noncomputable section
namespace Margin.Board
open Finset Cross Sample Sample.Setup Binary Real
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k}
variable {b i j : ℕ} {a : Config k n}


def p (m n : ℕ) : ℝ := (m:ℝ)/n
def q (m n : ℕ) : ℝ := (↑(n-m:ℕ):ℝ)/n
def g (m n : ℕ) := (n.choose m:ℝ) * p m n ^ m * q m n ^ (n-m)

def correction (m n b i : ℕ) :=
  (n.choose m:ℝ) * p m n ^ i * q m n ^ (b-i) / (n-b).choose (m-i)

def change (m n : ℕ) (t : ℕ → ℝ) (b i : ℕ) :=
  exp (t b * ((i:ℝ) - p m n * b))

/-- The whole splitting proof needs just this supporting-line inequality. -/
def Minorant (m n : ℕ) (loss t : ℕ → ℝ) : Prop :=
  ∀ b i, b ≤ n → i ≤ b → i ≤ m → m-i ≤ n-b →
    exp (-loss b) * change m n t b i ≤ correction m n b i

theorem p_pos (hm : 0 < m) (hn : m < n) : 0 < p m n :=
  div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr (hm.trans hn))

theorem q_pos (hn : m < n) : 0 < q m n :=
  div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)) (Nat.cast_pos.mpr (Nat.zero_le m |>.trans_lt hn))

theorem pq (hn : m < n) : p m n + q m n = 1 := by
  rw [p,q,← add_div,← Nat.cast_add,Nat.add_sub_of_le hn.le,div_self
    (Nat.cast_ne_zero.mpr (Nat.zero_le m |>.trans_lt hn).ne')]

theorem g_pos (hm : 0 < m) (hn : m < n) : 0 < g m n :=
  mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hn.le)) (pow_pos (p_pos hm hn) _))
    (pow_pos (q_pos hn) _)

theorem correction_pos (hm : 0 < m) (hn : m < n) (b i : ℕ) (hf : m-i ≤ n-b) :
    0 < correction m n b i :=
  div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hn.le))
    (pow_pos (p_pos hm hn) _)) (pow_pos (q_pos hn) _)) (Nat.cast_pos.mpr (Nat.choose_pos hf))

theorem change_pos (m n : ℕ) (t : ℕ → ℝ) (b i : ℕ) :
    0 < change m n t b i := exp_pos _

theorem single_edge (hm : 0 < m) (hn : m < n) (hi : i ≤ b) (hr : i ≤ m) (hf : m-i ≤ n-b) :
    (if i+j=b then (hyper n m b i)⁻¹ else 0) =
      correction m n b i * fee (p m n) (q m n) b i j :=
  if he : i+j=b then
    have hp := p_pos hm hn
    have hq := q_pos hn
    have hd := Nat.cast_ne_zero (R:=ℝ) |>.mpr (Nat.choose_pos hi).ne'
    have hc := Nat.cast_ne_zero (R:=ℝ) |>.mpr (Nat.choose_pos hf).ne'
    by
      rw [ite_eq_left he,hyper,ite_eq_left hr,correction,fee, ite_eq_left he,show b-i=j by omega]
      field_simp
  else by simp [fee,he]

theorem exact_cell (h : Input m n B) (ha : (data h).base a ≠ 0) (e : Cell k) :
    (net h).kernel e a = correction m n (B e.1 e.2) (a₁ a e.1 e.2) * (net h).pairFee e a :=
  have he := base_bounds h ha e.1 e.2
  single_edge (j:=a₂ a e.1 e.2) h.pos h.lt he.1 he.2.1 he.2.2

variable {loss t : ℕ → ℝ} {L F : Finset (Cell k)}

def stretch (B : Table k) (t : ℕ → ℝ) (F : Finset (Cell k)) (R : Finset (Fin k)) : Place k → ℝ
  | (.inl i,j) => if (i,j) ∈ F then exp (t (B i j)) else 1
  | (.inr j,i) => if i ∈ R then exp (-t (B i j)) else 1

theorem stretch_pos (B : Table k) (t : ℕ → ℝ) (F : Finset (Cell k)) (R : Finset (Fin k)) :
    ∀ u, 0 < stretch B t F R u
  | (.inl _,_) => by simp [stretch]; split <;> positivity
  | (.inr _,_) => by simp [stretch]; split <;> positivity

def liftedChange (h : Input m n B) (L : Finset (Cell k)) (z : Place k → ℝ)
    (a : Config k n) (u : Place k) :=
  z u ^ (((expn ((net h).ports L) u a:ℕ):ℝ) - (data h).index ((net h).ports L) u)

def rowChange (m n : ℕ) (t : ℕ → ℝ) (B : Table k) (a : Config k n) (i : Fin k) :=
  ∏ j, change m n t (B i j) (need B a i j)

theorem stretch_left (h : Input m n B) (hd : Disjoint L F) (R : Finset (Fin k))
    (a : Config k n) (i j : Fin k) :
    liftedChange h L (stretch B t F R) a (.inl i,j) =
    if (i,j) ∈ F then change m n t (B i j) (a₁ a i j) else 1 :=
  if he : (i,j) ∈ F then
    have hh : (Sum.inl i,j) ∉ (net h).ports L :=
      (net h).free_port (show (i,j) ∉ L from fun hx => disjoint_left.mp hd hx he) true
    by
      rw [liftedChange, stretch, ite_eq_left he,ite_eq_left he,expn, index,ite_eq_right hh,
        ite_eq_right hh,change,exp_mul,mul_comm (p m n)]
      rfl
  else by simp [liftedChange,stretch,he]

theorem stretch_right (h : Input m n B) (ha : (data h).base a ≠ 0) (R : Finset (Fin k))
    (hr : ∀ i ∈ R, ∀ j, (i,j) ∉ L) (i j : Fin k) :
    liftedChange h L (stretch B t F R) a (.inr j,i) =
    if i ∈ R then change m n t (B i j) (need B a i j) else 1 :=
  if he : i ∈ R then
    have hh : (Sum.inr j,i) ∉ (net h).ports L := (net h).free_port (hr i he j) false
    have e : (need B a i j:ℝ) = (B i j:ℝ) - a₂ a i j := Nat.cast_sub (base_bounds' h ha i j).1
    by
      rw [liftedChange, stretch,ite_eq_left he, ite_eq_left he,expn,index,ite_eq_right hh,ite_eq_right hh,
        change,← exp_mul,e]
      exact congrArg exp (show -t (B i j) * ((a₂ a i j:ℝ) - B i j * q m n) = _ from by
        linear_combination t (B i j) * B i j * pq h.lt)
  else by simp [liftedChange,stretch,he]

theorem stretch_all (h : Input m n B) (ha : (data h).base a ≠ 0) (R : Finset (Fin k))
    (hd : Disjoint L F) (hr : ∀ i ∈ R, ∀ j, (i,j) ∉ L) :
    tilt (expn ((net h).ports L)) ((data h).index ((net h).ports L)) (stretch B t F R) a =
      (∏ e ∈ F, change m n t (B e.1 e.2) (a₁ a e.1 e.2)) * ∏ i ∈ R, rowChange m n t B a i :=
  have H (f : Cell k → ℝ) : (∏ i, ∏ j, if (i,j) ∈ F then f (i,j) else 1) = ∏ e ∈ F,f e :=
    calc
      _ = ∏ e ∈ univ.filter (· ∈ F), f e := by rw [prod_filter,Fintype.prod_prod_type]
      _ = _ := by simp
  show (∏ u, liftedChange h L (stretch B t F R) a u) = _ from by
    rw [Fintype.prod_prod_type,Fintype.prod_sum_type]
    simp only [stretch_left h hd, stretch_right h ha R hr]
    rw [H (fun e => change m n t (B e.1 e.2) (a₁ a e.1 e.2)),
      prod_comm (f:= fun j i => if i ∈ R then change m n t (B i j) (need B a i j) else 1)]
    have e (i : Fin k) :
        (∏ j, if i ∈ R then change m n t (B i j) (need B a i j) else 1) =
        if i ∈ R then rowChange m n t B a i else 1 :=
      if hi : i ∈ R then by simp [hi,rowChange] else by simp [hi]
    simp only [e, ← prod_filter, filter_mem_eq_inter,univ_inter]

theorem product_bound (h : Input m n B) (ha : (data h).base a ≠ 0)
    (hl : Minorant m n loss t) (F : Finset (Cell k)) :
    (∏ e ∈ F, exp (-loss (B e.1 e.2))) *
    (∏ e ∈ F, change m n t (B e.1 e.2) (a₁ a e.1 e.2)) *
    (∏ e ∈ F, (net h).pairFee e a) ≤ ∏ e ∈ F, (net h).kernel e a :=
  have he (e : Cell k) := base_bounds h ha e.1 e.2
  by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod₀ (fun e _ => mul_nonneg (mul_nonneg (exp_pos _).le (change_pos ..).le)
        ((net h).fee_nn a e))
      (fun e _ => (mul_le_mul_of_nonneg_right (hl _ _ (bound h.marg _ _) (he e).1
        (he e).2.1 (he e).2.2) ((net h).fee_nn a e)).trans_eq (exact_cell h ha e).symm)

def gain (loss : ℕ → ℝ) (B : Table k) (F : Finset (Cell k)) :=
  ∏ e ∈ F, exp (-loss (B e.1 e.2))

theorem gain_pos (loss : ℕ → ℝ) (B : Table k) (F : Finset (Cell k)) :
    0 < gain loss B F := prod_pos fun _ _ => exp_pos _

theorem rowChange_pos (m n : ℕ) (t : ℕ → ℝ) (B : Table k) (a : Config k n) (i : Fin k) :
    0 < rowChange m n t B a i := prod_pos fun _ _ => change_pos ..

theorem split_point (h : Input m n B) (hd : Disjoint L F)
    (hl : Minorant m n loss t) (R : Finset (Fin k))
    (hr : ∀ i ∈ R, ∀ j, (i,j) ∉ L) (a : Config k n) :
    gain loss B F *
      (((net h).weight L a * tilt (expn ((net h).ports L)) ((data h).index ((net h).ports L))
        (stretch B t F R) a) * ∏ e ∈ F, (net h).pairFee e a) ≤
    (net h).weight (L ∪ F) a * ∏ i ∈ R, rowChange m n t B a i :=
  if ha : (data h).base a = 0 then by simp [Links.weight,ha]
  else
    have H := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (product_bound h ha hl F)
        (prod_pos (s:=R) fun i _ => rowChange_pos m n t B a i).le)
      ((net h).weight_nonneg L a)
    by
      rw [stretch_all h ha R hd hr]
      simpa only [gain,Links.weight,prod_union hd,mul_assoc,mul_left_comm,mul_comm] using H

/-- Nonnegative extra constraints require no stability assumption. -/
theorem split_test (h : Input m n B) (hd : Disjoint L F) (hl : Minorant m n loss t)
    (U : Config k n → ℝ) (hu : ∀ a, 0 ≤ U a) :
    gain loss B F *
      (∑ a, U a * (((net h).weight L a * tilt (expn ((net h).ports L))
        ((data h).index ((net h).ports L)) (stretch B t F ∅) a) * ∏ e ∈ F, (net h).pairFee e a)) ≤
    ∑ a, U a * (net h).weight (L ∪ F) a :=
  by
    rw [mul_sum]
    exact sum_le_sum fun a _ => by
      simpa only [prod_empty,mul_one,mul_left_comm] using
        mul_le_mul_of_nonneg_left (split_point h hd hl ∅ (by simp) a) (hu a)

theorem split (h : Input m n B) (hf : Forest ends L) (hd : Disjoint L F)
    (hl : Minorant m n loss t) (R : Finset (Fin k))
    (hr : ∀ i ∈ R, ∀ j, (i,j) ∉ L) :
    gain loss B F ≤ ∑ a, (net h).weight (L ∪ F) a * ∏ i ∈ R, rowChange m n t B a i :=
  have H := (net h).contract (L:=L) hf hd (stretch_pos B t F R)
  calc
    _ ≤ _ := le_mul_of_one_le_right (gain_pos loss B F).le H
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun a _ => split_point h hd hl R hr a

end Margin.Board
