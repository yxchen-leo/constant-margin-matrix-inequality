module

public import SlotPolar
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-! Coefficients of products of binomials and merging the slots of a group. -/
noncomputable section
namespace Margin.Sample
open Finset Polynomial Margin.Polar
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type} [Fintype I]


def E (c : I → ℕ) (r : ℕ) (z : I → ℂ) :=
  (∏ i, (1+C (z i)*X)^(c i)).coeff r

def average (c : I → ℕ) (r : ℕ) (z : I → ℂ) :=
  E c r z / ((∑ i, c i).choose r : ℂ)

def gen (b k : ℕ) (x : ℂ) := C ((b.choose k : ℂ) * x^k) * X^k

theorem series {b n : ℕ} (h : b ≤ n) (x : ℂ) :
    (1 + C x * X)^b = ∑ k : Fin (n+1), gen b k.val x :=
  calc
    _ = ∑ k ∈ range (b+1), gen b k x := by
      rw [add_comm, add_pow]
      simp only [gen, map_mul, C_eq_natCast, C_pow, mul_pow, one_pow, one_mul, mul_left_comm, mul_comm]
    _ = ∑ k ∈ range (n+1), gen b k x :=
      sum_subset (range_mono (Nat.succ_le_succ h)) (fun k _ hk => by
        simp [gen,Nat.choose_eq_zero_of_lt (lt_of_not_ge (mt Nat.lt_succ_of_le (mt mem_range.mpr hk)))])
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k => gen b k x) (n+1)).symm

abbrev Row (I : Type) (n : ℕ) := I → Fin (n+1)

def ways {n : ℕ} (c : I → ℕ) (r : ℕ) (a : Row I n) : ℝ :=
  if (∑ i, (a i).val) = r then ∏ i, ((c i).choose (a i).val : ℝ) else 0

variable {n r : ℕ}

theorem edge_gen (c : I → ℕ) (a : Row I n) (z : I → ℂ) :
    (∏ i, gen (c i) (a i).val (z i)).coeff r =
      (ways c r a:ℂ) * ∏ i, z i ^ (a i).val := by
  simp only [gen,prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow,
    ways,apply_ite Complex.ofReal,Complex.ofReal_prod,Complex.ofReal_natCast,
    Complex.ofReal_zero,ite_mul,zero_mul]
  exact if_congr eq_comm rfl rfl

theorem expansion [DecidableEq I] (c : I → ℕ) (hc : ∀ i, c i ≤ n) (r : ℕ) (z : I → ℂ) :
    E c r z = ∑ a : Row I n, (ways c r a:ℂ) * ∏ i, z i ^ (a i).val := by
  simp only [E, fun i => series (hc i) (z i),Fintype.prod_sum,finsetSum_coeff,edge_gen]

theorem diag_E (c : I → ℕ) (r : ℕ) (z : ℂ) :
    E c r (fun _ => z) = ((∑ i, c i).choose r:ℂ)*z^r :=
  have hs : ((1+C z*X)^(∑ i, c i)).coeff r =
      ((∑ i, c i).choose r:ℂ)*z^r := by
    rw [series (n := (∑ i, c i)+r) (Nat.le_add_right ..),finsetSum_coeff,
      sum_eq_single (⟨r,by omega⟩ : Fin ((∑ i, c i)+r+1))]
    · simp only [gen,coeff_C_mul_X_pow,ite_true]
    · exact fun b _ hb => by simp only [gen,coeff_C_mul_X_pow,ite_eq_right (show r ≠ b.val from fun e => hb (Fin.ext e.symm))]
    · simp
  by rw [E,prod_pow_eq_pow_sum,hs]

theorem diag (c : I → ℕ) (hr : r ≤ ∑ i, c i) (z : ℂ) :
    average c r (fun _ => z) = z^r := by
  rw [average,diag_E,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne')]

theorem ways_total [DecidableEq I] (c : I → ℕ) (hc : ∀ i, c i ≤ n) (r : ℕ) :
    ∑ a : Row I n, ways c r a = ((∑ i, c i).choose r:ℝ) :=
  Complex.ofReal_injective (by
    simpa using (expansion c hc r (fun _ => 1)).symm.trans (diag_E c r 1))

def law (n r : ℕ) (c : I → ℕ) (a : Row I n) := ways c r a / n.choose r

theorem law_total [DecidableEq I] {c : I → ℕ} (hc : ∑ i, c i = n) (hr : r ≤ n) :
    ∑ a, law n r c a = 1 :=
  have hk (i) : c i ≤ n :=
    (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hc
  by rw [show (∑ a, law n r c a) = _ from (sum_div _ _ _).symm, ways_total c hk r, hc,
    div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne')]

theorem law_nonneg (n r : ℕ) (c : I → ℕ) (a : Row I n) : 0 ≤ law n r c a :=
  div_nonneg (ite_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) le_rfl) (Nat.cast_nonneg _)

theorem law_spec {c : I → ℕ} {a : Row I n} (h : law n r c a ≠ 0) :
    (∑ i, (a i).val) = r ∧ (∀ i, (a i).val ≤ c i) :=
  have hw : ways c r a ≠ 0 := (div_ne_zero_iff.mp h).1
  have he : (∑ i, (a i).val) = r := Classical.byContradiction fun he => hw (by simp [ways,he])
  ⟨he,fun i => le_of_not_gt fun hi =>
    hw ((ite_eq_left he : ways c r a = _).trans (prod_eq_zero (mem_univ i)
      (by rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero])))⟩

theorem law_bound {c : I → ℕ} {a : Row I n} (hc : ∑ i, c i = n)
    (h : law n r c a ≠ 0) (j : I) :
    (a j).val ≤ c j ∧ (a j).val ≤ r ∧ r - (a j).val ≤ n - c j :=
  have e := law_spec h
  have e1 : (a j).val ≤ r :=
    (single_le_sum (f:=fun i => (a i).val) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq e.1
  have e2 : r - (a j).val ≤ n - c j := by
    classical
    have := sum_le_sum (s := univ.erase j) (fun i _ => e.2 i)
    have h₁ := (add_sum_erase univ (fun i => (a i).val) (mem_univ j)).trans e.1
    have h₂ := (add_sum_erase univ c (mem_univ j)).trans hc
    omega
  ⟨e.2 j,e1,e2⟩

def hyper (n r b j : ℕ) : ℝ :=
  if j ≤ r then (b.choose j:ℝ) * (n-b).choose (r-j) / n.choose r else 0

theorem hyper_pos {b j : ℕ} (hr : r ≤ n) (hj : j ≤ b) (hk : j ≤ r)
    (hf : r-j ≤ n-b) : 0 < hyper n r b j :=
  lt_of_lt_of_eq (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (Nat.cast_pos.mpr (Nat.choose_pos hf)))
      (Nat.cast_pos.mpr (Nat.choose_pos hr))) (by rw [hyper,ite_eq_left hk])

theorem hyper_symm {b j s l : ℕ} (hn : r+s=n) (hb : j+l=b) (hc : b ≤ n)
    (hj : j ≤ r) (hl : l ≤ s) : hyper n r b j = hyper n s b l :=
  have sym {a u v : ℕ} (h : u+v=a) : a.choose u = a.choose v :=
    (Nat.choose_symm (show u ≤ a by omega)).symm.trans (congrArg _ (by omega))
  by rw [hyper,hyper,ite_eq_left hj,ite_eq_left hl, sym hb, sym hn, sym
    (show (r-j)+(s-l)=n-b by omega)]

variable [DecidableEq I]

/-- Restriction to the other groups at a vertex. -/
abbrev rest {T : Type} (i : I) (f : I → T) : {j // j ≠ i} → T := fun j => f j.val

theorem law_series {c : I → ℕ} (hc : ∑ j, c j = n) (r : ℕ) (z : I → ℂ) :
    (∑ a, (law n r c a:ℂ) * ∏ i, z i ^ (a i).val) = average c r z :=
  have hk (i) : c i ≤ n :=
    (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hc
  by simp only [average, expansion c hk r z, law, hc, Complex.ofReal_div,
    Complex.ofReal_natCast,div_mul_eq_mul_div,sum_div]

omit [Fintype I] in
theorem joined {T : Type} (i : I) (x : T) (y : {u // u ≠ i} → T) :
    (Equiv.piSplitAt i (fun _ => T)).symm (x,y) i = x ∧
      ∀ t : {u // u ≠ i}, (Equiv.piSplitAt i (fun _ => T)).symm (x,y) t.val = y t :=
  have e := (Equiv.piSplitAt i (fun _ => T)).apply_symm_apply (x,y)
  ⟨congrArg Prod.fst e,fun t => congrFun (congrArg Prod.snd e) t⟩

theorem split_row {c : I → ℕ} (i : I) (j : Fin (n+1))
    (a : Row {u // u ≠ i} n) (hj : j.val ≤ r) :
    ways c r ((Equiv.piSplitAt i (fun _ => Fin (n+1))).symm (j,a)) =
    ((c i).choose j.val:ℝ) * ways (rest i c) (r-j.val) a :=
  have he : j.val + (∑ t, (a t).val) = r ↔ (∑ t, (a t).val) = r-j.val := by omega
  by
    rw [ways,Fintype.sum_eq_add_sum_subtype_ne _ i,Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [(joined i j a).1,(joined i j a).2, he, rest, ways, mul_ite, mul_zero]

theorem outside_total {c : I → ℕ} (hc : ∑ j, c j = n) (i : I) :
    ∑ t, rest i c t = n - c i :=
  have e := (Fintype.sum_eq_add_sum_subtype_ne c i).symm.trans hc
  by unfold rest; omega

theorem restricted {c : I → ℕ} (hc : ∑ t, c t = n) (i : I) {j : ℕ}
    (hj : j ≤ c i) (hr : j ≤ r) (hs : r-j ≤ n-c i)
    (z : {u // u ≠ i} → ℂ) :
    (∑ a, if (a i).val = j then (law n r c a:ℂ) *
        (∏ t, z t ^ (a t.val).val) else 0) =
      (hyper n r (c i) j:ℂ) * average (rest i c) (r-j) z :=
  have hc' : ∀ u, c u ≤ n := fun u =>
    (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ u)).trans_eq hc
  let j' : Fin (n+1) := ⟨j, Nat.lt_succ_of_le (hj.trans (hc' i))⟩
  have cn : ((n-c i).choose (r-j):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  by
    rw [← (Equiv.piSplitAt i (fun _ => Fin (n+1))).symm.sum_comp,
      Fintype.sum_prod_type, sum_eq_single j']
    · have hk : ∀ t, rest i c t ≤ n := fun t => hc' _
      simp only [fun a => (joined i j' a).1, fun a => (joined i j' a).2, show j'.val=j from rfl,
        ite_true,law,fun a => split_row (c:=c) i j' a (show j'.val ≤ r from hr),
        average,expansion _ hk, outside_total hc i, hyper, ite_eq_left hr,
        Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast, sum_div, mul_sum]
      exact sum_congr rfl fun _ _ => by field_simp
    · exact fun b _ hb => sum_eq_zero fun a _ => ite_eq_right (by
        rw [(joined i b a).1]
        exact fun e => hb (Fin.ext e))
    · simp

theorem marginal {c : I → ℕ} (hc : ∑ t, c t = n) (i : I) (j : ℕ) :
    (∑ a, if (a i).val = j then law n r c a else 0) = hyper n r (c i) j :=
  if h : j ≤ c i ∧ j ≤ r ∧ r-j ≤ n-c i then
    have h' := diag (rest i c) (r:=r-j) (h.2.2.trans_eq (outside_total hc i).symm) 1
    Complex.ofReal_injective (by
      simpa [h',apply_ite Complex.ofReal] using restricted hc i h.1 h.2.1 h.2.2 (fun _ => 1))
  else
    have he (a : Row I n) (ha : (a i).val=j) : law n r c a = 0 :=
      Classical.byContradiction fun hh => h (ha ▸ law_bound hc hh i)
    have hz : hyper n r (c i) j = 0 :=
      if hj : j ≤ r then
        if hi : j ≤ c i then
          have hk : n-c i < r-j := lt_of_not_ge fun e => h ⟨hi,hj,e⟩
          by simp [hyper,Nat.choose_eq_zero_of_lt hk]
        else by simp [hyper,Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
      else ite_eq_right hj
    (sum_eq_zero fun a _ => by split <;> first | rfl | exact he a ‹_›).trans hz.symm

theorem choose_moment {b : ℕ} (hb : b ≤ n) (r : ℕ) :
    (∑ j ∈ range (r+1), j * (b.choose j * (n-b).choose (r-j))) =
      b * (n-1).choose (r-1) * (if r = 0 then 0 else 1) :=
  match b,r with
  | 0,_ => by simp [sum_range_succ']
  | _,0 => by simp
  | b+1,r+1 =>
    have H (j : ℕ) : (j+1) * ((b+1).choose (j+1) * (n-(b+1)).choose (r+1-(j+1))) =
        (b+1)*(b.choose j * (n-(b+1)).choose (r-j)) := by
      rw [Nat.add_sub_add_right, ← mul_assoc, mul_comm (j+1),
        ← Nat.add_one_mul_choose_eq, mul_assoc]
    by
      rw [sum_range_succ',zero_mul,add_zero,show n-1=b+(n-(b+1)) by omega,
        Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => b.choose i * (n-(b+1)).choose j)]
      simp only [H,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false,mul_one,mul_sum]

theorem hyper_moment {b : ℕ} (hb : b ≤ n) (hr : 0 < r) (hn : r ≤ n) :
    (∑ j ∈ range (r+1), (j:ℝ) * hyper n r b j) = b * ((r:ℝ)/n) :=
  have h (j : ℕ) (hj : j ∈ range (r+1)) :
      j * hyper n r b j = (↑(j * (b.choose j * (n-b).choose (r-j)):ℕ):ℝ) / n.choose r := by
    rw [hyper,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj)),mul_div_assoc',Nat.cast_mul,Nat.cast_mul]
  have e : (n:ℝ)*((n-1).choose (r-1):ℝ) = n.choose r * (r:ℝ) := by
    exact_mod_cast (show n*(n-1).choose (r-1) = n.choose r * r from by
      simpa [Nat.sub_add_cancel hr,Nat.sub_add_cancel (hr.trans_le hn)] using
        Nat.add_one_mul_choose_eq (n-1) (r-1))
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hr.trans_le hn).ne'
  have hc : (n.choose r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  by
    rw [sum_congr rfl h, ← sum_div, ← Nat.cast_sum,choose_moment hb,ite_eq_right hr.ne',
      mul_one,Nat.cast_mul]
    field_simp
    linear_combination b * e

theorem law_mean {c : I → ℕ} (hc : ∑ t, c t = n) (i : I) (hr : 0 < r) (hn : r ≤ n) :
    (∑ a, ((a i).val:ℝ) * law n r c a) = c i * ((r:ℝ)/n) :=
  have hi : c i ≤ n :=
    (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hc
  calc
    _ = ∑ j ∈ range (r+1), (j:ℝ) * ∑ a, if (a i).val = j then law n r c a else 0 := by
      simp only [mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => by
        rw [sum_ite_eq]
        exact if h : law n r c a = 0 then by simp [h]
          else (ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (law_bound hc h i).2.1))).symm
    _ = _ := by simp_rw [marginal hc i]; exact hyper_moment hi hr hn

end Margin.Sample
