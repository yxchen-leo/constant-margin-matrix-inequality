module

public import GroupBounds

@[expose] public section

/-! A polynomial weight for two equal-sized groups.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d i j : ℕ} {A : Type} [Fintype A]

variable {R : Type} [CommRing R] [Algebra ℝ R]

def sign (a b : Bool) : ℝ := if a = b then -1 else 1

def link (t : R) (a b : Bool) : R :=
  algebraMap ℝ R (1/2) + algebraMap ℝ R (sign a b/2) * t

def act (w : Bool → Bool → R) : ℕ → ℕ → ℕ → R
  | 0, _, _ => 1
  | d+1, i, j => ∑ a : Bool, ∑ b : Bool,
      algebraMap ℝ R (chance (d+1) i a * chance (d+1) j b) *
      w a b * act w d (i-a.toNat) (j-b.toNat)

def kernel (d : ℕ) (t : R) := act (link t) d

theorem eval_act {T : Type} [CommRing T] [Algebra ℝ T] (e : R →ₐ[ℝ] T) (w : Bool → Bool → R)
    (d i j : ℕ) : e (act w d i j) = act (fun a b => e (w a b)) d i j := by
  induction d generalizing i j with
  | zero => simp [act]
  | succ d ih => simp only [act,map_sum,map_mul,e.commutes,ih]

theorem eval_kernel {T : Type} [CommRing T] [Algebra ℝ T] (e : R →ₐ[ℝ] T) (t : R)
    (d i j : ℕ) : e (kernel d t i j) = kernel d (e t) i j := by
  simp only [kernel,eval_act,link,map_mul,map_add,e.commutes]
  rfl

theorem halves (h : i ≤ d+1) : ∑ a, chance (d+1) i a = 1 := by
  simp only [Fintype.sum_bool,chance,ite_true,Bool.false_eq_true,ite_false,Nat.cast_sub h]
  rw [← add_div,add_sub_cancel,div_self (by positivity)]

theorem constant_link (u : R) (hi : i ≤ d) (hj : j ≤ d) :
    act (fun _ _ => u) d i j = u^d := by
  induction d generalizing i j with
  | zero => simp [act]
  | succ d ih =>
    have eq (a b : Bool) :
        algebraMap ℝ R (chance (d+1) i a * chance (d+1) j b) *
          u * act (fun _ _ => u) d (i-a.toNat) (j-b.toNat) =
        algebraMap ℝ R (chance (d+1) i a * chance (d+1) j b) * (u * u^d) := by
      by_cases ha : chance (d+1) i a = 0
      · simp [ha]
      by_cases hb : chance (d+1) j b = 0
      · simp [hb]
      rw [ih (tail_le hi a ha) (tail_le hj b hb),mul_assoc]
    simp only [act,eq,← sum_mul,← map_sum,← mul_sum, halves hi, halves hj,mul_one,map_one,one_mul,
      pow_succ']

theorem at_zero (hi : i ≤ d) (hj : j ≤ d) :
    kernel d (0:R) i j = algebraMap ℝ R ((1/2)^d) := by
  simp only [kernel,show link (0:R) = (fun _ _ => algebraMap ℝ R (1/2)) by ext; simp [link],
    constant_link _ hi hj,map_pow]

theorem at_one (hi : i ≤ d) (hj : j ≤ d) :
    kernel d (1:ℝ) i j = if i+j=d then (d.choose i:ℝ)⁻¹ else 0 := by
  have eq (a b : Bool) : link (1:ℝ) a b = toll 1 1 (a,b) := by
    cases a <;> cases b <;> norm_num [link,sign,toll]
  suffices act (link (1:ℝ)) d i j = fee 1 1 d i j by simpa [kernel,fee] using this
  induction d generalizing i j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [act,fee]
  | succ d ih =>
    rw [act,← fee_rec d i j one_pos one_pos,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : chance (d+1) i a = 0
    · simp [ha,branch]
    by_cases hb : chance (d+1) j b = 0
    · simp [hb,branch]
    rw [ih (tail_le hi a ha) (tail_le hj b hb),eq]
    rfl

variable {t : ℝ}

theorem domination {u v : Bool → Bool → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ a b, 0 ≤ u a b) (hv : ∀ a b, c * u a b ≤ v a b) (d i j : ℕ) :
    0 ≤ act u d i j ∧ c^d * act u d i j ≤ act v d i j := by
  induction d generalizing i j with
  | zero => simp [act]
  | succ d ih =>
    simp only [act,mul_sum]
    have aux (a b : Bool) := mul_nonneg (chance_nonneg (d+1) i a) (chance_nonneg (d+1) j b)
    constructor
    · exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (aux a b) (hu a b)) (ih _ _).1
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    simp only [Algebra.algebraMap_self_apply]
    have hab := mul_le_mul (hv a b) (ih (i-a.toNat) (j-b.toNat)).2
      (mul_nonneg (pow_nonneg hc _) (ih _ _).1) ((mul_nonneg hc (hu a b)).trans (hv a b))
    rw [pow_succ,show ∀ l r x : ℝ, c^d*c*(l*r*x) = l*(c*r*(c^d*x)) by intros; ring,
      mul_assoc _ (v _ _)]
    exact mul_le_mul_of_nonneg_left hab (aux a b)

theorem link_eq (t : ℝ) (a b : Bool) : link t a b = if a=b then (1-t)/2 else (1+t)/2 := by
  simp [link,sign]
  split <;> ring

theorem bounds (ht : 0 ≤ t) (hu : t ≤ 1) (hi : i ≤ d) (hj : j ≤ d) :
    ((1-t)/2)^d ≤ kernel d t i j ∧ kernel d t i j ≤ 1 := by
  have hp (a b : Bool) : (1-t)/2 ≤ link t a b ∧ link t a b ≤ 1 := by
    rw [link_eq]; split <;> constructor <;> linarith
  have hn : 0 ≤ (1-t)/2 := by linarith
  have l := (domination (u:=fun _ _ => 1) (v:=link t) hn (by simp)
    (by simpa using fun a b => (hp a b).1) d i j).2
  have r := (domination (u:=link t) (v:=fun _ _ => 1) (c:=1) zero_le_one
    (fun a b => hn.trans (hp a b).1) (by simpa using fun a b => (hp a b).2) d i j).2
  simpa [kernel,constant_link _ hi hj] using And.intro l r

theorem to_hard (ht : 0 ≤ t) (hu : t ≤ 1) (d i j : ℕ) :
    ((1+t)/2)^d * kernel d (1:ℝ) i j ≤ kernel d t i j := by
  refine (domination (by linarith) ?_ ?_ d i j).2
  · intro a b
    rw [link_eq]; split <;> norm_num
  intro a b
  rw [link_eq,link_eq]
  split <;> ring_nf <;> linarith

theorem positive (ht : 0 ≤ t) (hu : t < 1) (hi : i ≤ d) (hj : j ≤ d) :
    0 < kernel d t i j :=
  (pow_pos (by linarith : 0 < (1-t)/2) _).trans_le (bounds ht hu.le hi hj).1

end Margin.Channel
