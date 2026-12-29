module

public import Channel

@[expose] public section

/-! The binomial weights in the generating polynomial of a cut.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d i j : ℕ} {M : ℕ → ℕ → ℝ}

theorem reduce_one (d : ℕ) (a : Bool) (f : ℕ → ℂ) :
    (∑ i : Fin (d+2), ((d+1).choose i.val:ℂ) * (chance (d+1) i.val a:ℂ) * f i.val) =
    ∑ i : Fin (d+1), (d.choose i.val:ℂ) * f (i.val + a.toNat) := by
  have hd : ((d+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  cases a
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,chance,Bool.false_eq_true,ite_false,Nat.sub_self,Nat.cast_zero,zero_div,
      zero_mul,mul_zero,add_zero,Fin.val_castSucc,Bool.toNat_false,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_zero]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [← mul_div_assoc,div_eq_iff hd]
    exact_mod_cast (Nat.choose_mul_succ_eq d i.val).symm
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,chance,ite_true,Nat.cast_zero,zero_div,mul_zero,zero_mul,zero_add,
      Fin.val_succ,Bool.toNat_true,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_zero]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [← mul_div_assoc,div_eq_iff hd, mul_comm _ ((d+1:ℕ):ℂ)]
    exact_mod_cast (Nat.add_one_mul_choose_eq d i.val).symm

def fold (d : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ i : Fin (d+1), ∑ j : Fin (d+1), (d.choose i.val:ℂ) * (d.choose j.val:ℂ) * f i.val j.val

theorem reduce_two (d : ℕ) (a b : Bool) (f : ℕ → ℕ → ℂ) :
    fold (d+1) (fun i j => (branch (d+1) i j (a,b):ℂ) * f i j) =
      fold d (fun i j => f (i+a.toNat) (j+b.toNat)) := by
  let g (i : ℕ) := ∑ j : Fin (d+1), (d.choose j.val:ℂ) * f i (j.val+b.toNat)
  have h (i : ℕ) :
      (∑ j : Fin (d+2), ((d+1).choose i:ℂ) * ((d+1).choose j.val:ℂ) *
        ((branch (d+1) i j.val (a,b):ℂ) * f i j.val)) =
      ((d+1).choose i:ℂ) * (chance (d+1) i a:ℂ) * g i := by
    rw [show g i = _ from (reduce_one d b (f i)).symm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [branch,Complex.ofReal_mul]
    ring
  simp only [fold,h,reduce_one d a g]
  simp [g,mul_sum,mul_assoc]

theorem peel (d : ℕ) (f : ℕ → ℕ → Bool → Bool → ℂ) :
    fold (d+1) (fun i j => ∑ a, ∑ b, (branch (d+1) i j (a,b):ℂ) * f i j a b) =
      ∑ a, ∑ b, fold d (fun i j => f (i+a.toNat) (j+b.toNat) a b) := by
  have h (a b : Bool) := reduce_two d a b (fun i j => f i j a b)
  simp only [← h]
  simp only [Fintype.sum_bool,fold,mul_add,sum_add_distrib]

def gen (d : ℕ) (M : ℕ → ℕ → ℝ) (x y : ℂ) :=
  fold d (fun i j => (M i j:ℂ)*x^i*y^j)

def Full (d : ℕ) (M : ℕ → ℕ → ℝ) :=
  ∀ i j, i ≤ d → j ≤ d → 0 < M i j

def Sound (d : ℕ) (M : ℕ → ℕ → ℝ) :=
  ∀ x y, Up x → Up y → gen d M x y ≠ 0

def polynomial (t : ℝ) (x y : ℂ) :=
  ∑ a : Bool, ∑ b : Bool, (link t a b:ℝ) * x ^ a.toNat * y ^ b.toNat

theorem expand_kernel (d : ℕ) (t : ℝ) (x y : ℂ) :
    gen d (kernel d t) x y = polynomial t x y ^ d := by
  induction d with
  | zero => simp [gen,fold,kernel,act]
  | succ d ih =>
    let f (i j : ℕ) (a b : Bool) := (link t a b:ℝ) *
      ((kernel d t (i-a.toNat) (j-b.toNat):ℝ):ℂ) * x^i * y^j
    have e (i j : ℕ) : ((kernel (d+1) t i j:ℝ):ℂ)*x^i*y^j =
        ∑ a, ∑ b, (branch (d+1) i j (a,b):ℂ) * f i j a b := by
      simp only [kernel,act,f,branch,Complex.ofReal_sum,
        Complex.ofReal_mul,Algebra.algebraMap_self_apply,sum_mul,mul_assoc]
    rw [pow_succ',← ih,gen]
    simp only [e,peel,polynomial,sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [f,Nat.add_sub_cancel,gen,fold,mul_sum,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sound_kernel {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) (d : ℕ) :
    Sound d (kernel d t) := by
  intro x y hx hy
  rw [expand_kernel]
  apply pow_ne_zero
  let a := (1-t)/2
  let b := (1+t)/2
  have ha : 0 < a := by unfold a; linarith
  have hm : 0 ≤ b*b-a*a := by unfold a b; nlinarith
  have hv : Up ((b:ℂ) + a*x) := by simpa [Up] using (real_mul_up hx ha)
  have hne := up_ne hv
  have hp : 0 ≤ (((a:ℂ)+b*x)/((b:ℂ)+a*x)).im := by
    rw [Complex.div_im,← sub_div]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp
    nlinarith only [mul_nonneg hm (show 0 ≤ x.im from (show 0 < x.im from hx).le)]
  intro hz
  have he : ((a:ℂ)+b*x)/((b:ℂ)+a*x) = -y := by
    apply (div_eq_iff hne).mpr
    simp [polynomial,link_eq] at hz
    dsimp [a,b]
    push_cast
    linear_combination hz
  rw [he] at hp
  simp [Up] at hp hy
  grind

end Margin.Channel
