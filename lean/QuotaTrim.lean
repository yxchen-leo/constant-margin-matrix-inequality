module

public import QuotaWords

@[expose] public section

/-! Lowering one cap by releasing a position and scaling its own variable.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Quota
open Finset Sample Polar Filter
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type} [Fintype I] [DecidableEq I] {n r : ℕ} {c : I → ℕ}

open scoped Topology

def multiplier (d x : ℕ) (t : ℝ) := chance d x false + chance d x true * t

theorem release_same (d x : ℕ) (z : ℂ) (t : ℝ) :
    release d x z (t*z) = (multiplier d x t:ℂ) * z^x := by
  cases x with
  | zero => simp [release,multiplier,chance]
  | succ i =>
    simp [release,multiplier,pow_succ]
    ring

theorem squeeze {e : I} (h : 0 < c e)
    (hs : Stable tag (fun a : Row I n => (cost c r a:ℂ))) (t : ℝ) (ht : 0 < t) :
    Stable tag (fun a : Row I n => (cost c r a:ℂ) * multiplier (c e) (a e).val t) := by
  intro z hz
  let w := fun a : Row I n => (cost c r a:ℂ) * ∏ i ∈ univ.erase e, z i ^ tag i a
  have hw (a) (ha : w a ≠ 0) : tag e a ≤ c e :=
    (cost_condition (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul ha))).2 e
  have he (x) (hx : Up x) : (∑ a, w a * x ^ tag e a) ≠ 0 := by
    refine ne_of_eq_of_ne (sum_congr rfl (fun a _ => ?_)) (hs (Function.update z e x)
      (fun i => by by_cases hi : i=e <;> simp [hi,hx,hz]))
    rw [← mul_prod_erase _ _ (mem_univ e), Function.update_self]
    have heq : ∏ i ∈ univ.erase e, (Function.update z e x) i ^ tag i a =
        ∏ i ∈ univ.erase e, z i ^ tag i a := prod_congr rfl fun i hi =>
          by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [heq]
    unfold w
    ring
  have hh := single h w (tag e) hw he (hz e) (real_mul_up (hz e) ht)
  refine ne_of_eq_of_ne (sum_congr rfl fun a _ => ?_) hh
  rw [release_same, ← mul_prod_erase _ _ (mem_univ e)]
  unfold w tag
  ring

theorem smaller (e : I) (h : c e < r) (a : Row I n) :
    cost c r a = cost (Function.update c e (c e+1)) r a * chance (c e+1) (a e).val false := by
  unfold cost
  split
  · rw [← mul_prod_erase _ _ (mem_univ e), ← mul_prod_erase _ (fun i =>
      weight (Function.update c e (c e+1) i) r (a i).val) (mem_univ e),
      Function.update_self,weight_pred h, mul_right_comm]
    congr 2
    apply prod_congr rfl
    exact fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  · simp

theorem trim {b : I → ℕ} (hb : ∑ i, b i = n) (h : r ≤ n) (he : ∀ i, b i ≤ c i)
    (e : I) (hu : c e < r)
    (hs : Stable tag (fun a : Row I n => (cost (Function.update c e (c e+1)) r a:ℂ))) :
    Stable tag (fun a : Row I n => (cost c r a:ℂ)) := by
  let d := Function.update c e (c e+1)
  let p := fun (t : ℝ) (a : Row I n) => (cost d r a:ℂ) * multiplier (d e) (a e).val t
  refine limit (l:=𝓝[>] (0:ℝ)) tag (f:=p)
    (eventually_mem_nhdsWithin.mono fun t ht =>
      squeeze (show 0 < d e by simp [d]) hs t ht) ?_ (by simpa [form] using alive hb h he)
  intro a
  have hc : Continuous (fun t => p t a) := by unfold p multiplier; fun_prop
  have hz : p 0 a = (cost c r a:ℂ) := by
    rw [smaller e hu a]
    simp [p,multiplier,d]
  exact hz ▸ hc.continuousWithinAt

theorem descend [Nonempty I] {c b : I → ℕ} (hb : ∑ i, b i = n) (h : r ≤ n)
    (he : ∀ i, b i ≤ c i) :
    Stable tag (fun a : Row I n => (cost c r a:ℂ)) := by
  by_cases hc : ∀ i, r ≤ c i
  · exact start h hc
  push Not at hc
  obtain ⟨e,hu⟩ := hc
  refine trim hb h he e hu (descend hb h ?_)
  intro i
  by_cases hi : i=e
  · simpa [hi] using (he e).trans (Nat.le_succ _)
  · simpa [hi] using he i
termination_by ∑ i, (r - c i)
decreasing_by
  apply sum_lt_sum
  · intro i _
    by_cases hi : i=e
    · rw [hi, Function.update_self]; omega
    · simp [hi]
  · exact ⟨e,mem_univ e,by rw [Function.update_self]; omega⟩

theorem rotated [Nonempty I] (hc : ∑ i, c i = n) (h : r ≤ n)
    (v : ℂ) (z : I → ℂ) (hz : ∀ i, Up (v * z i)) :
    form tag (fun a : Row I n => (cost c r a:ℂ)) z ≠ 0 := by
  apply left_ne_zero_of_mul (b:=v^r)
  refine ne_of_eq_of_ne ?_ (descend hc h (fun i => le_rfl) (fun i => v * z i) hz)
  rw [form,sum_mul,form]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : cost c r a = 0
  · simp [ha]
  simp only [tag,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,(cost_condition ha).1]
  ring

theorem weighted [Nonempty I] (hc : ∑ i, c i = n) (h : r ≤ n)
    (v : ℂ) (z : I → ℂ) (hz : ∀ i, Up (v * z i)) :
    (∑ a : Row I n, (law n r c a:ℂ) *
      ∏ i, (rate (c i) r (a i).val:ℂ) * z i^(a i).val) ≠ 0 := by
  apply left_ne_zero_of_mul (b:=(n.choose r:ℂ))
  refine ne_of_eq_of_ne ?_ (rotated hc h v z hz)
  rw [sum_mul,form]
  refine sum_congr rfl fun a _ => ?_
  have hm : (n.choose r:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne'
  unfold law ways cost
  split
  · simp only [tag,weight,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_prod,prod_mul_distrib]
    field_simp
  · simp

end Margin.Quota
