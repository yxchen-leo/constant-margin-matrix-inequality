module

public import QuotaRate

@[expose] public section

/-! Multinomial initialization before reducing the individual group sizes.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Quota
open Finset Sample Polar Parts
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type} [Fintype I] [DecidableEq I] {n r : ℕ} {c : I → ℕ}

def content (h : r ≤ n) (f : Fin r → I) : Row I n :=
  fun i => ⟨count f i,Nat.lt_succ_of_le ((count_bound f i).trans ((Fintype.card_fin r).le.trans h))⟩

def cost (c : I → ℕ) (r : ℕ) (a : Row I n) : ℝ :=
  if (∑ i, (a i).val) = r then ∏ i, weight (c i) r (a i).val else 0

def tag (i : I) (a : Row I n) := (a i).val

theorem content_total (h : r ≤ n) (f : Fin r → I) :
    (∑ i, (content h f i).val) = r := (Parts.total f).trans (Fintype.card_fin r)

theorem fiber (h : r ≤ n) (hc : ∀ i, r ≤ c i) (a : Row I n) :
    ((univ.filter fun f => content h f = a).card:ℝ) = r.factorial * cost c r a := by
  by_cases ha : ∑ i, (a i).val = r
  · have he : (univ.filter fun f => content h f = a) =
        univ.filter fun f : Fin r → I => count f = fun i => (a i).val := by
      ext f
      simp only [mem_filter,funext_iff,Fin.ext_iff,content]
    have hm (i) : (a i).val ≤ r :=
      (single_le_sum (f:=fun j => (a j).val) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq ha
    rw [he,cost,ite_eq_left ha]
    simp_rw [fun i => weight_mono (hc i) (hm i), prod_inv_distrib,← div_eq_mul_inv]
    apply (eq_div_iff (prod_pos (fun _ _ => by positivity)).ne').mpr
    exact_mod_cast word_count ha
  · have he : (univ.filter fun f => content h f = a) = ∅ := by
      ext f
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      intro eq
      exact ha (eq ▸ content_total h f)
    simp [he,cost,ha]

theorem multinomial (h : r ≤ n) (hc : ∀ i, r ≤ c i) (z : I → ℂ) :
    (∑ i, z i)^r =
    (r.factorial:ℂ) * form tag (fun a : Row I n => (cost c r a:ℂ)) z := by
  have he : (∑ i, z i)^r = ∏ _ : Fin r, ∑ i, z i := by simp
  rw [he, Fintype.prod_sum (fun (_ : Fin r) (i : I) => z i),
    ← sum_fiberwise univ (content h), form, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc]
  have hu : (r.factorial:ℂ) * cost c r a = ((univ.filter fun f => content h f = a).card:ℂ) := by
    exact_mod_cast (fiber h hc a).symm
  rw [hu, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  rw [← (mem_filter.mp hf).2]
  exact (prod_count f z).symm

theorem start [Nonempty I] (h : r ≤ n) (hc : ∀ i, r ≤ c i) :
    Stable tag (fun a : Row I n => (cost c r a:ℂ)) := by
  intro z hz
  have he : Up (∑ i, z i) := by
    rw [Up, Complex.im_sum]
    exact sum_pos (fun i _ => hz i) univ_nonempty
  exact right_ne_zero_of_mul (show (r.factorial:ℂ) *
    form tag (fun a : Row I n => (cost c r a:ℂ)) z ≠ 0 by
      rw [← multinomial h hc]; exact pow_ne_zero _ (up_ne he))

omit [DecidableEq I] in
theorem cost_condition {a : Row I n} (ha : cost c r a ≠ 0) :
    (∑ i, (a i).val) = r ∧ ∀ i, (a i).val ≤ c i := by
  rw [cost] at ha
  split at ha
  next h =>
    refine ⟨h,fun i => le_of_not_gt fun hi => ?_⟩
    exact (prod_ne_zero_iff.mp ha i (mem_univ i)) (by simp [weight,Nat.choose_eq_zero_of_lt hi])
  next => contradiction

theorem alive {b : I → ℕ} (hb : ∑ i, b i = n) (h : r ≤ n) (he : ∀ i, b i ≤ c i) :
    (∑ a : Row I n, (cost c r a : ℂ)) ≠ 0 := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero
    ((law_total hb h).trans_ne one_ne_zero)
  obtain ⟨ht,hv⟩ := law_spec ha
  rw [← Complex.ofReal_sum]
  apply Complex.ofReal_ne_zero.mpr
  refine (sum_pos' ?_ ⟨a,mem_univ a,?_⟩).ne'
  · intro u _
    unfold cost
    split
    · exact prod_nonneg fun i _ => mul_nonneg (by positivity) (rate_pos ..).le
    · exact le_rfl
  · rw [cost,ite_eq_left ht]
    exact prod_pos fun i _ => mul_pos (Nat.cast_pos.mpr (Nat.choose_pos ((hv i).trans (he i))))
      (rate_pos ..)

end Margin.Quota
