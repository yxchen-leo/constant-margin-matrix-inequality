module

public import QuotaTrim

@[expose] public section

/-! The finite sample space with zero-mass states removed.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Sample.Setup
open Finset Quota
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {n : ℕ} (P : Setup V I n)

abbrev Live := {a // P.base a ≠ 0}

theorem inhabited : Nonempty P.Live := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (P.base_total.trans_ne one_ne_zero)
  exact ⟨⟨a,ha⟩⟩

omit [DecidableEq V] [DecidableEq I] in
theorem ppos (a : P.Live) : 0 < P.base a.val := lt_of_le_of_ne (P.base_nonneg _) (Ne.symm a.property)

theorem on_live {R : Type} [AddCommMonoid R] (f : State V I n → R)
    (hf : ∀ a, P.base a = 0 → f a = 0) :
    ∑ a : P.Live, f a.val = ∑ a, f a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => P.base a ≠ 0)]
  rw [sum_eq_zero (s:=@univ {a // ¬P.base a ≠ 0} _) (fun a _ => hf a.val (not_ne_iff.mp a.property)),
    add_zero]

theorem normalized : ∑ a : P.Live, P.base a.val = 1 :=
  (P.on_live _ (fun _ h => h)).trans P.base_total

theorem raw_law (v : V) (i : I) (x : ℕ) :
    (∑ a : P.Live, if (a.val v i).val = x then P.base a.val else 0) =
      hyper n (P.quota v) (P.sizes v i) x := by
  rw [P.on_live (fun a => if (a v i).val = x then P.base a else 0) (by intros; simp [*]),
    ← marginal (P.total v)]
  simpa only [dist,mul_ite,mul_one,mul_zero] using
    P.base_marginal v (fun y => if (y i).val = x then 1 else 0)

theorem possible (v : V) (i : I) (x : ℕ) (hx : x ≤ P.sizes v i) (hy : x ≤ P.quota v)
    (hz : P.quota v - x ≤ n - P.sizes v i) : ∃ a : P.Live, (a.val v i).val = x := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero
    ((P.raw_law v i x).trans_ne (hyper_pos (P.le _) hx hy hz).ne')
  exact ⟨a, by_contra fun h => ha (ite_eq_right h)⟩

omit [DecidableEq I] in
theorem combine (a b : P.Live) {u v : V} (h : u ≠ v) :
    ∃ t : P.Live, t.val u = a.val u ∧ t.val v = b.val v := by
  have he : P.dist v (b.val v) ≠ 0 := prod_ne_zero_iff.mp b.property v (mem_univ _)
  have hh : P.base (Function.update a.val v (b.val v)) ≠ 0 :=
    left_ne_zero_of_mul ((P.base_free v a.val (b.val v)).symm.trans_ne (mul_ne_zero a.property he))
  exact ⟨⟨_,hh⟩,Function.update_of_ne h _ _,Function.update_self ..⟩

omit [DecidableEq V] [DecidableEq I] in
theorem rational : ∃ k : ℕ, 0 < k ∧ ∀ a : P.Live, ∃ i : ℕ, (i:ℝ) = k * P.base a.val := by
  refine ⟨∏ v, n.choose (P.quota v),prod_pos (fun v _ => Nat.choose_pos (P.le v)),fun a =>
    ⟨∏ v, ∏ i, (P.sizes v i).choose (a.val v i).val,?_⟩⟩
  simp only [base, Nat.cast_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  rw [dist,law,ways,ite_eq_left (P.raw_spec a.property v).1,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos (P.le v)).ne')]

theorem open_all [Nonempty I] (t : ℂ) (z : V → I → ℂ)
    (hz : ∀ v i, Polar.Up (t * z v i)) :
    (∑ a : P.Live, (P.base a.val:ℂ) * ∏ v, ∏ i, (rate (P.sizes v i) (P.quota v)
      (a.val v i).val:ℂ) * z v i^(a.val v i).val) ≠ 0 := by
  let f := fun a : State V I n => (P.base a:ℂ) * ∏ v, ∏ i,
    (rate (P.sizes v i) (P.quota v) (a v i).val:ℂ) * z v i^(a v i).val
  rw [P.on_live f (by intro a ha; simp [f,ha])]
  simp only [f, base, Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (a : Row I n) => (P.dist v a:ℂ) * ∏ i,
    (rate (P.sizes v i) (P.quota v) (a i).val:ℂ) * z v i^(a i).val)]
  exact prod_ne_zero_iff.mpr fun v _ => weighted (P.total v) (P.le v) t (z v) (hz v)

end Margin.Sample.Setup
