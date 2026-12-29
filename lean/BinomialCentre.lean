module

public import BetheLower

@[expose] public section

/-! Counting and probability bounds for the upper estimate, without Stirling asymptotics. -/
noncomputable section
namespace Margin.Bethe
open Finset Real Cross Parts Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
variable {a : Couple k n} {i j : Fin k}
variable {p : ℝ} {d r : ℕ}

def mass (n i : ℕ) (p : ℝ) := (n.choose i:ℝ) * p^i * (1-p)^(n-i)

theorem adjacent (hp : 0 ≤ p) (hu : p ≤ 1) (hi : r < n) :
    ∃ w : ℝ, 0 ≤ w ∧ mass n r p = w * ((r+1:ℝ)*(1-p)) ∧
      mass n (r+1) p = w * (((n:ℝ)-r)*p) := by
  have hq := sub_nonneg.mpr hu
  have h : (n.choose (r+1):ℝ) * ((r:ℝ)+1) = (n.choose r:ℝ) * ((n:ℝ)-r) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq n r
  refine ⟨(n.choose r:ℝ) * p^r * (1-p)^(n-(r+1)) / ((r:ℝ)+1),by positivity,?_,?_⟩
  · rw [mass, show n-r = n-(r+1)+1 by omega,pow_succ (1-p)]
    field_simp
  · rw [mass,pow_succ p]
    field_simp
    linear_combination p^r * p * (1-p)^(n-(r+1)) * h

theorem mode (hp : 0 ≤ p) (hu : p ≤ 1) (he : (n:ℝ) * p = d)
    (hd : d ≤ n) (hr : r ≤ n) : mass n r p ≤ mass n d p := by
  rcases le_total r d with h|h
  · clear hr
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      obtain ⟨w,hw,h₀,h₁⟩ := adjacent hp hu (hi.trans_le hd)
      refine le_trans ?_ ih
      rw [h₀,h₁]
      have h' : (i:ℝ)+1 ≤ d := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_left (by linarith) hw
  induction h with
  | refl => exact le_rfl
  | @step i hi ih =>
    obtain ⟨w,hw,h₀,h₁⟩ := adjacent hp hu hr
    refine le_trans ?_ (ih (by omega))
    rw [h₀,h₁]
    have h' : (d:ℝ) ≤ i := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_left (by linarith) hw

theorem centre (hp : 0 ≤ p) (hu : p ≤ 1) (he : (n:ℝ)*p=d) (hd : d ≤ n) :
    1 ≤ (n+1:ℝ) * mass n d p := by
  have hsum : ∑ i ∈ range (n+1), mass n i p = 1 := by
    have h := add_pow p (1-p) n
    rw [add_sub_cancel,one_pow] at h
    exact (sum_congr rfl fun _ _ => by unfold mass; ring).trans h.symm
  have hm := sum_le_sum (s:=range (n+1)) (fun i hi =>
    mode hp hu he hd (Nat.le_of_lt_succ (mem_range.mp hi)))
  simpa only [hsum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using hm

theorem plan_le_one (hy : DS Y) (hb : hasMargins n B) :
    rows n B * monomial Y B ≤ 1 := by
  let s := univ.filter fun a : Plan k n => hist a = B
  have h : ∑ a ∈ s, monomial Y (hist a) ≤ ∑ a : Plan k n, monomial Y (hist a) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hy.nonneg _ _) _
  have e : ∑ a ∈ s, monomial Y (hist a) = ∑ _ ∈ s, monomial Y B :=
    sum_congr rfl fun _ ha => congrArg (monomial Y) (mem_filter.mp ha).2
  rw [e,sum_const, nsmul_eq_mul, total_one hy.rows] at h
  rw [← plan_count hb.1]
  exact h

theorem main_term {x : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hu : p ≤ 1)
    (he : (n:ℝ)*p=d) (hd : d ≤ n) :
    p^d * factor x p ^ n = x^d * (1-p)^(n-d) := by
  have hh : (1-p)*(n:ℝ) = ((n-d:ℕ):ℝ) := by
    rw [Nat.cast_sub hd]
    linarith
  rw [factor,mul_pow,← rpow_mul_natCast (div_nonneg hx hp), mul_comm p (n:ℝ), he,
    ← rpow_mul_natCast (sub_nonneg.mpr hu),hh,rpow_natCast,rpow_natCast,← mul_assoc,
    ← mul_pow]
  rcases hp.eq_or_lt with h|h
  · have hd₀ : d = 0 := by
      apply Nat.cast_injective (R:=ℝ)
      rw [← he,← h,mul_zero,Nat.cast_zero]
    simp [hd₀]
  rw [mul_div_cancel₀ _ h.ne']

theorem local_bound {x : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hu : p ≤ 1)
    (he : (n:ℝ)*p=d) (hd : d ≤ n) :
    (n.choose d:ℝ)⁻¹ * x^d ≤ (n+1:ℝ) * (p^d)^2 * factor x p ^ n := by
  have h := mul_le_mul_of_nonneg_right (centre hp hu he hd) (pow_nonneg hx d)
  rw [one_mul] at h
  have hn : 0 < (n.choose d:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [inv_mul_le_iff₀ hn, sq,mul_assoc _ _ (_^n),mul_assoc _ _ (_^n),main_term hx hp hu he hd]
  unfold mass at h
  exact h.trans_eq (by ring)

def empirical (n : ℕ) (B : Table k) (i j : Fin k) := (B i j:ℝ)/n

theorem emp_DS (hn : 0 < n) (h : hasMargins n B) : DS (empirical n B) :=
  have e : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  ⟨fun i j => by unfold empirical; positivity,
    fun i => by simp only [empirical, ← sum_div, ← Nat.cast_sum, h.1 i,div_self e],
    fun j => by simp only [empirical, ← sum_div, ← Nat.cast_sum, h.2 j,div_self e]⟩

theorem emp_supported (h : monomial X B ≠ 0) (n : ℕ) : Supported X (empirical n B) :=
  fun i j hz => by
    have hh : B i j = 0 := Nat.eq_zero_of_not_pos fun hp => mono_ne.mp h _ _ hp hz
    simp [empirical,hh]

theorem profile_bound (hn : 0 < n) (hx : ∀ i j, 0 ≤ X i j)
    (hb : hasMargins n B) :
    (coeff n B:ℝ) * monomial X B ≤ (n+1:ℝ)^(k*k) * value X (empirical n B) ^ n := by
  let Y := empirical n B
  have hy : DS Y := emp_DS hn hb
  have e (i j : Fin k) : (n:ℝ) * Y i j = B i j :=
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  have hc : prob n B * monomial X B ≤
      (n+1:ℝ)^(k*k) * (monomial Y B)^2 * value X Y ^ n := by
    have h (i j : Fin k) := local_bound (hx i j) (hy.nonneg i j) (hy.le i j)
      (e i j) (bound hb i j)
    have hs := prod_le_prod₀ (s:=univ) (fun i _ => prod_nonneg (s:=univ) (fun j _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (n.choose (B i j)))) (pow_nonneg (hx i j) _)))
      (fun i _ => prod_le_prod₀ (fun j _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg (hx i j) _)) fun j _ => h i j)
    simpa only [prob,monomial,value,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
      prod_pow,pow_mul (n+1:ℝ) k k] using hs
  have hh := plan_le_one hy hb
  have hh' : 0 ≤ rows n B * monomial Y B :=
    mul_nonneg (by unfold rows; positivity) (prod_nonneg fun i _ =>
      prod_nonneg fun j _ => pow_nonneg (hy.nonneg i j) _)
  have hs : (rows n B * monomial Y B) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hh' hh 2
  rw [← factorization hb, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  calc
    _ = (rows n B * monomial Y B) ^ 2 * ((n+1:ℝ)^(k*k) * value X Y ^ n) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by positivity)
      (pow_nonneg (val_nonneg hx hy) n)) hs

theorem size (k n : ℕ) : (matrices k n).card ≤ (n+1)^(k*k) :=
  (card_le_univ _).trans_eq (by simp [pow_mul])

/-- One factor of (n+1) per binomial and one per entry of the
integer table. These bounds do not depend on the positive entries of X. -/
theorem finite_upper {b : ℝ} (hn : 0 < n) (hx : ∀ i j, 0 ≤ X i j)
    (hb : 0 ≤ b) (hv : ∀ Y, DS Y → Supported X Y → value X Y ≤ b) :
    evaluate n X ≤ (n+1:ℝ)^(2*(k*k)) * b^n := by
  have hp : 0 ≤ (n+1:ℝ)^(k*k) * b^n := by positivity
  have h (D : Box k n) (hd : D ∈ matrices k n) :
      (coeff n (entries D):ℝ) * monomial X (entries D) ≤ (n+1:ℝ)^(k*k) * b^n := by
    by_cases he : monomial X (entries D) = 0
    · rw [he,mul_zero]; exact hp
    have hd' := (mem_matrices D).mp hd
    exact (profile_bound hn hx hd').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (val_nonneg hx (emp_DS hn hd'))
        (hv _ (emp_DS hn hd') (emp_supported he _)) n) (by positivity))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,two_mul,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size k n) hp

end Margin.Bethe
