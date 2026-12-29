module

public import OrderThree
public import HighRange
public import CoverLimit

@[expose] public section

/-! Theorem 1.1 in the original variables. No restriction on the larger margin. -/
noncomputable section
namespace Margin.Independent
open Finset Real Cross Board LargeMargin Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n u v L : ℕ} {B : Table k} {X : Fin k → Fin k → ℝ}

/-- The row restriction and all three lower bounds in Theorem 1.1(2).
The second argument is the smaller of the two margins. -/
def Range (k s : ℕ) (d : Fin k → ℕ) : Prop :=
  k ≤ 4 ∨ (4 ≤ k ∧ ∃ D : ℝ, (↑(3:ℕ):ℝ) ≤ D ∧ D ≤ k ∧ (∀ i, (d i : ℝ) ≤ D) ∧
    3 ≤ s ∧ (k:ℝ)/(↑(2:ℕ):ℝ) ≤ s ∧ threshold k D ≤ s)

def width (B : Table k) (i : Fin k) := (univ.filter fun j => 0 < B i j).card

theorem reflect (hm : m ≤ n) (hb : hasMargins n B) :
    Z m n B = Z (min m (n-m)) n B := by
  rcases le_total m (n-m) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h, ratio_total hm, ratio_total (Nat.sub_le n m),
    symmetric hm hb, baseline, baseline, Nat.choose_symm hm]

theorem base_pos (hm : m ≤ n) (k : ℕ) : 0 < baseline k m n :=
  zpow_pos (Nat.cast_pos.mpr (Nat.choose_pos hm)) _

theorem half (h : Input m n B) (hk : 0 < k) (hs : 2*m ≤ n)
    (hr : Range k m (width B)) (hB : ¬ ∃ p, B = scaled p n) : 1 < Z m n B := by
  rcases hr with hd|⟨hd,D,hD,_,hc,hm,ha,ht⟩
  · rcases (show k ≤ 2 ∨ k = 3 ∨ k = 4 by omega) with h2|rfl|rfl
    · have he := sharpSmall hk h2 h.pos h.lt (fun _ _ => 1) B h.marg
        (mono_ne.mpr fun _ _ _ => one_ne_zero)
      rw [ratio_total h.lt.le, lt_div_iff₀ (base_pos h.lt.le _), one_mul]
      exact lt_of_le_of_ne ((comparison h.lt.le h.marg).mpr he.1)
        fun eq => hB (he.2.mp ((coef_equal h.lt.le h.marg).mpr eq.symm))
    · exact Three.three h hs hB
    · exact four h hs hB
  exact large h (by exact_mod_cast hd) hm hs ha (le_trans (by norm_num) hD) hc ht hB

theorem normalized (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hr : Range k (min m (n-m)) (width B)) :
    1 ≤ Z m n B ∧ (Z m n B = 1 ↔ ∃ p, B = scaled p n) := by
  by_cases hp : ∃ p, B = scaled p n
  · obtain ⟨p,rfl⟩ := hp
    rw [Z_perm hn.le]
    exact ⟨le_rfl, iff_of_true rfl ⟨p,rfl⟩⟩
  have hv : 1 < Z m n B :=
    (half ⟨by omega, by omega,hb⟩ hk (by omega) hr hp).trans_eq (reflect hn.le hb).symm
  exact ⟨hv.le, iff_of_false hv.ne' hp⟩

theorem rational (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hr : Range k (min m (n-m)) (width B)) :
    (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ≤ total m n B ∧
    (total m n B = (n.choose m:ℚ)^(2*(k:ℤ)-(k:ℤ)^2) ↔ ∃ p, B = scaled p n) := by
  have hz := normalized hk hm hn hb hr
  rw [ratio_total hn.le, le_div_iff₀ (base_pos hn.le _), one_mul,
    div_eq_one_iff_eq (base_pos hn.le _).ne'] at hz
  exact hz

theorem coefficient (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (hr : Range k (min m (n-m)) (width B)) :
    coeff n B ≤ convolution m n B ∧
    (coeff n B = convolution m n B ↔ ∃ p, B = scaled p n) :=
  have h := rational hk hm hn hb hr
  ⟨(comparison hn.le hb).mp h.1, (coef_equal hn.le hb).trans h.2⟩

def supportWidth (X : Fin k → Fin k → ℝ) (i : Fin k) :=
  (univ.filter fun j => 0 < X i j).card

theorem Range.mono {t : ℕ} {d e : Fin k → ℕ} (h : Range k m d) (ht : m ≤ t)
    (he : ∀ i, e i ≤ d i) : Range k t e := by
  rcases h with h|⟨h,D,hD,hk,hd,hm,ha,hb⟩
  · exact .inl h
  have ht' : (m:ℝ) ≤ t := by exact_mod_cast ht
  exact .inr ⟨h,D,hD,hk,fun i => (Nat.cast_le.mpr (he i)).trans (hd i),
    hm.trans ht, ha.trans ht', hb.trans ht'⟩

theorem supported (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k (min u v) (supportWidth X)) : sharp u (u+v) X := by
  intro B hb h
  apply coefficient hk hu (by omega) hb
  rw [Nat.add_sub_cancel_left]
  refine hr.mono le_rfl (fun i => card_le_card ?_)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(hx i j).lt_of_ne (mono_ne.mp h i j (mem_filter.mp hj).2).symm⟩

theorem numerical (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k (min u v) (supportWidth X)) :
    evaluate (u+v) X ≤ evaluate u X * evaluate v X ∧
      (evaluate (u+v) X = evaluate u X * evaluate v X ↔
        ∀ p q, supports X p → supports X q → p = q) :=
  evaluated_sharp hu hv hx (supported hk hu hv hx hr)

theorem root_power (hx : ∀ i j, 0 ≤ X i j) (hn : 0 < n) :
    degreeRoot X n ^ n = evaluate n X := by
  have he : 0 ≤ evaluate n X :=
    sum_nonneg fun _ _ => mul_nonneg (Rat.cast_nonneg.mpr (coeff_pos _ _).le)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hx _ _) _)
  rw [degreeRoot, ← rpow_mul_natCast he, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', rpow_one]

theorem degrees (hk : 0 < k) (hu : 0 < u) (hv : 0 < v) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k (min u v) (supportWidth X)) :
    degreeRoot X (u+v) ^ (u+v) ≤ degreeRoot X u ^ u * degreeRoot X v ^ v ∧
    (degreeRoot X (u+v) ^ (u+v) = degreeRoot X u ^ u * degreeRoot X v ^ v ↔
      ∀ p q, supports X p → supports X q → p = q) := by
  rw [root_power hx (Nat.add_pos_left hu _), root_power hx hu, root_power hx hv]
  exact numerical hk hu hv hx hr

theorem tail (hk : 0 < k) (hL : 0 < L) (hx : ∀ i j, 0 ≤ X i j)
    (hr : Range k L (supportWidth X)) :
    Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) :=
  from_coefficients hL hx fun _ _ hi hj _ hb he =>
    (comparison (Nat.le_add_right _ _) hb).mpr
      ((supported hk (hL.trans_le hi) (hL.trans_le hj) hx
        (hr.mono (le_min hi hj) fun _ => le_rfl)) _ hb he).1

theorem onset (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ Range k L (fun _ => k) := by
  by_cases hk : k ≤ 4
  · exact ⟨1,one_pos,.inl hk⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (threshold k k)
  have ht : (l:ℝ) ≤ (l+k:ℕ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
  exact ⟨l+k,by omega,.inr ⟨by omega,k,by exact_mod_cast (show 3 ≤ k by omega),
    le_rfl,fun _ => le_rfl,by omega,(half_le_self (Nat.cast_nonneg k)).trans (Nat.cast_le.mpr (Nat.le_add_left k l)),hl.le.trans ht⟩⟩

theorem eventually_sharp (hk : 0 < k) (hx : ∀ i j, 0 ≤ X i j) :
    ∃ L : ℕ, 0 < L ∧ (∀ u v, L ≤ u → L ≤ v → sharp u (u+v) X) ∧
      Tendsto (degreeRoot X) atTop (𝓝 (sInf (degreeRoot X '' Set.Ici L))) := by
  obtain ⟨t,ht,hr⟩ := onset k
  have h : Range k t (supportWidth X) := hr.mono le_rfl fun i =>
    (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _))
  exact ⟨t,ht,fun _ _ hu hv => supported hk (ht.trans_le hu) (ht.trans_le hv) hx
    (h.mono (le_min hu hv) fun _ => le_rfl), tail hk ht hx h⟩

end Margin.Independent
