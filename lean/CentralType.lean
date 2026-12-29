module

public import PartitionCount

@[expose] public section

/-! The empirical mean is a most likely histogram when it is integral.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Frequencies
open Finset Parts
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {p : A → ℝ} {c : A → ℕ}

def prob (p : A → ℝ) (f : Fin n → A) := ∏ i, p (f i)

omit [DecidableEq A] in
theorem sum_one (h : ∑ a, p a = 1) (n : ℕ) : ∑ f : Fin n → A, prob p f = 1 := by
  simp only [prob,← Fintype.prod_sum,h,prod_const_one]

theorem fact_pos (n : ℕ) : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)

theorem mode (k d : ℕ) :
    (k:ℝ)^d / d.factorial ≤ (k:ℝ)^k / k.factorial := by
  let f := fun i : ℕ => (k:ℝ)^i / i.factorial
  have e (i : ℕ) : f (i+1) = f i * (k/(i+1:ℝ)) := by
    simp only [f,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv]
    ring
  have h (i : ℕ) : 0 ≤ f i := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (fact_pos _).le
  rcases le_total d k with hl|hl
  · have hm : MonotoneOn f (Set.Iic k) := by
      refine monotoneOn_of_le_succ Set.ordConnected_Iic fun a _ _ ha => ?_
      change f a ≤ f (a+1)
      rw [e]
      exact le_mul_of_one_le_right (h _) ((one_le_div (by positivity)).mpr (by
        exact_mod_cast (show a+1 ≤ k from ha)))
    exact hm hl (Set.mem_Iic.mpr le_rfl) hl
  have hm : AntitoneOn f (Set.Ici k) := by
    refine antitoneOn_of_succ_le Set.ordConnected_Ici fun a _ ha _ => ?_
    change f (a+1) ≤ f a
    rw [e]
    exact mul_le_of_le_one_right (h _) ((div_le_one (by positivity)).mpr (by
      exact_mod_cast (show k ≤ a+1 from Nat.le_succ_of_le ha)))
  exact hm (Set.mem_Ici.mpr le_rfl) hl hl


def classes (c : A → ℕ) (n : ℕ) : Finset (Fin n → A) :=
  univ.filter fun f => count f = c

def portion (c : A → ℕ) (p : A → ℝ) (n : ℕ) := ∑ f ∈ classes c n, prob p f

theorem portion_eq (c : A → ℕ) (p : A → ℝ) (h : ∑ a, c a = n) :
    portion c p n = n.factorial * ∏ a, p a^c a / (c a).factorial := by
  have he (f : Fin n → A) (hf : f ∈ classes c n) : prob p f = ∏ a, p a ^ c a := by
    rw [← (mem_filter.mp hf).2, prod_count]
    rfl
  rw [portion,sum_congr rfl he,sum_const,nsmul_eq_mul,prod_div_distrib,← word_count h]
  push_cast
  have hz : 0 < ∏ a, ((c a).factorial:ℝ) := prod_pos fun _ _ => fact_pos _
  unfold classes
  field_simp

theorem upper (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (f : Fin n → A) :
    (n.factorial:ℝ) * (∏ i, p (f i)) ≤ ∏ a, ((count f a).factorial:ℝ) := by
  have h : portion (count f) p n ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (f:=prob p) (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => hp _)).trans_eq (sum_one hs _)
  rw [portion_eq _ _ ((Parts.total _).trans (Fintype.card_fin _)),prod_div_distrib,
    prod_count,← mul_div_assoc,div_le_iff₀ (prod_pos (fun _ _ => fact_pos _)),one_mul] at h
  exact h

omit [DecidableEq A] in
theorem counts_sum (hp : ∑ a, p a = 1) (hc : ∀ a, (c a:ℝ) = n * p a) : ∑ a, c a = n := by
  have he : ((∑ a, c a : ℕ):ℝ) = n := by simp [hc,← mul_sum,hp]
  exact_mod_cast he

theorem best {d : A → ℕ} (hn : 0 < n)
    (hp : ∑ a, p a = 1) (hc : ∀ a, (c a:ℝ) = n * p a) (hd : ∑ a, d a = n) :
    portion d p n ≤ portion c p n := by
  have hs := counts_sum hp hc
  have h (f : A → ℕ) (hf : ∑ a, f a = n) :
      (n:ℝ)^n * portion f p n = n.factorial * ∏ a, (c a:ℝ)^f a / (f a).factorial := by
    rw [portion_eq _ _ hf,mul_left_comm]
    congr 1
    rw [← hf,prod_div_distrib,← prod_pow_eq_pow_sum,← mul_div_assoc,← prod_mul_distrib,
      prod_div_distrib]
    simp only [hf,← mul_pow,hc]
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) n)
  rw [h d hd,h c hs]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (fact_pos _).le)
    (fun _ _ => mode _ _)) (fact_pos n).le

theorem lower (hn : 0 < n) (h : ∀ a, 0 ≤ p a)
    (hp : ∑ a, p a = 1) (hc : ∀ a, (c a:ℝ) = n * p a) :
    1 ≤ ((n:ℝ)+1)^Fintype.card A * portion c p n := by
  let enc (f : Fin n → A) (a : A) : Fin (n+1) :=
    ⟨count f a, Nat.lt_succ_of_le ((count_bound f a).trans_eq (Fintype.card_fin _))⟩
  have he (r : A → Fin (n+1)) :
      ∑ f ∈ univ.filter (fun f => enc f = r), prob p f ≤ portion c p n := by
    by_cases hh : ∃ f, enc f = r
    · obtain ⟨g,rfl⟩ := hh
      have he' : univ.filter (fun f => enc f = enc g) = classes (count g) n := by
        ext
        simp [classes,enc,funext_iff]
      rw [he']
      exact best hn hp hc ((Parts.total g).trans (Fintype.card_fin _))
    simpa [hh,show ∀ f, enc f ≠ r by simpa using hh] using
      (show 0 ≤ portion c p n from sum_nonneg fun _ _ => prod_nonneg fun _ _ => h _)
  have ht := sum_le_sum (s:=univ) fun r _ => he r
  rw [sum_fiberwise,sum_one hp,sum_const,card_univ,nsmul_eq_mul] at ht
  simpa using ht

theorem counted {I : Type} [DecidableEq I] {v : Fin n → A} (f : A → I) (i : I)
    (hc : ∀ a, (count v a:ℝ) = n * p a) :
    (count (f ∘ v) i:ℝ) = n * ∑ x, if f x = i then p x else 0 := by
  have hs : ∑ j, (if f (v j) = i then (1:ℝ) else 0) =
      ∑ a, if f a = i then (count v a:ℝ) else 0 := by
    rw [← sum_fiberwise univ v (fun j => if f (v j) = i then (1:ℝ) else 0)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl (g:=fun _ => if f a = i then (1:ℝ) else 0)
      (fun j hj => by rw [(mem_filter.mp hj).2])]
    simp [count]
  rw [show (count (f ∘ v) i:ℝ) = ∑ j, if f (v j) = i then (1:ℝ) else 0 by
    simp [count,Function.comp],hs]
  simp [hc,mul_sum]

end Margin.Channel.Frequencies
