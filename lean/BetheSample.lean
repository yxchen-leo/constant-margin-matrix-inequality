module

public import CountProfiles
public import SplitGroups

@[expose] public section

/-! Independent draws at both ends, with complementary exponents at the columns. -/
noncomputable section
namespace Margin.Bethe
open Finset Cross Parts Binary Polar MatchingSlot
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
variable {a : Couple k n} {i j : Fin k}


/-- Doubly stochastic, including all boundary points. -/
structure DS (Y : Fin k → Fin k → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ Y i j
  rows : ∀ i, ∑ j, Y i j = 1
  cols : ∀ j, ∑ i, Y i j = 1

theorem DS.le (h : DS Y) (i j : Fin k) : Y i j ≤ 1 :=
  (single_le_sum (f:=Y i) (fun t _ => h.nonneg i t) (mem_univ j)).trans_eq (h.rows i)

theorem DS.flip (h : DS Y) : DS (Parts.flip Y) :=
  ⟨fun i j => h.nonneg j i,h.cols,h.rows⟩

def Supported (X Y : Fin k → Fin k → ℝ) : Prop :=
  ∀ i j, X i j = 0 → Y i j = 0

def factor (x p : ℝ) := (x/p)^p * (1-p)^(1-p)
def value (X Y : Fin k → Fin k → ℝ) := ∏ i, ∏ j, factor (X i j) (Y i j)

abbrev Ports (k : ℕ) := Bool × Cell k

def powers (t : Ports k) (a : Couple k n) :=
  if t.1 then hist a.1 t.2.1 t.2.2 else n - hist a.2 t.2.2 t.2.1

def index (Y : Fin k → Fin k → ℝ) (n : ℕ) (t : Ports k) :=
  (n:ℝ) * (if t.1 then Y t.2.1 t.2.2 else 1 - Y t.2.1 t.2.2)

def raw (Y : Fin k → Fin k → ℝ) (a : Couple k n) :=
  monomial Y (hist a.1) * monomial (Parts.flip Y) (hist a.2)

theorem raw_nn (h : DS Y) (a : Couple k n) : 0 ≤ raw Y a :=
  mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun j _ => pow_nonneg (h.nonneg i j) _)
    (prod_nonneg fun j _ => prod_nonneg fun i _ => pow_nonneg (h.nonneg i j) _)

theorem hist_le (a : Plan k n) (i j : Fin k) : hist a i j ≤ n :=
  (count_bound _ _).trans_eq (Fintype.card_fin _)

theorem sub_pow {K : Type} [Field K] {x : K} (hx : x ≠ 0) {d n : ℕ} (h : d ≤ n) :
    x ^ (n-d) = x ^ n * x⁻¹ ^ d := by rw [inv_pow,pow_sub₀ _ hx h]

theorem row_form {K : Type} [Field K] (φ : ℝ →+* K) (Y : Fin k → Fin k → ℝ)
    (z : Fin k → Fin k → K) (n : ℕ) :
    (∑ b : Plan k n, φ (monomial Y (hist b)) * ∏ i, ∏ j, z i j ^ hist b i j) =
      ∏ i, (∑ j, φ (Y i j) * z i j) ^ n := by
  rw [← plan_sum (fun i j => φ (Y i j) * z i j) n]
  refine sum_congr rfl fun b _ => ?_
  simp only [monomial,map_prod,map_pow, ← prod_mul_distrib, ← mul_pow]
  exact prod_congr rfl fun i _ => prod_count (b i) (fun j => φ (Y i j) * z i j)

theorem joint {K : Type} [Field K] (φ : ℝ →+* K) (Y : Fin k → Fin k → ℝ)
    (z : Ports k → K) (hz : ∀ t, z t ≠ 0) (n : ℕ) :
    (∑ a : Couple k n, φ (raw Y a) * ∏ t, z t ^ powers t a) =
      (∏ i, (∑ j, φ (Y i j) * z (true,i,j)) ^ n) *
        ((∏ j, ∏ i, z (false,i,j) ^ n) *
          ∏ j, (∑ i, φ (Y i j) * (z (false,i,j))⁻¹) ^ n) := by
  rw [← row_form φ Y (fun i j => z (true,i,j)) n,
    ← show _ = ∏ j, (∑ i, φ (Y i j) * (z (false,i,j))⁻¹) ^ n from
      row_form φ (Parts.flip Y) (fun j i => (z (false,i,j))⁻¹) n,
    Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [raw,map_mul,Fintype.prod_prod_type,Fintype.prod_bool,powers,
    Bool.false_eq_true,ite_true,ite_false, sub_pow (hz _) (hist_le _ _ _),prod_mul_distrib]
  rw [prod_comm (f:=fun i j => z (false,i,j) ^ n),
    prod_comm (f:=fun i j => (z (false,i,j))⁻¹ ^ hist c j i)]
  ring

theorem combo {p : Fin k → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (z : Fin k → ℂ) (hz : ∀ j, Up (z j)) : (∑ j, (p j:ℂ) * z j) ≠ 0 := by
  apply up_ne
  simp only [Up,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
  have h : ∃ i, 0 < p i := by
    by_contra! h
    exact not_lt.mpr (sum_nonpos (s:=univ) fun i _ => h i) (hs.symm ▸ one_pos)
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun j _ => mul_nonneg (hp j) (show 0 < (z j).im from hz j).le)
    ⟨i,mem_univ _,mul_pos hi (hz i)⟩

theorem raw_stable (h : DS Y) (n : ℕ) :
    Stable powers (fun a : Couple k n => (raw Y a:ℂ)) := by
  intro z hz
  refine ne_of_eq_of_ne (joint Complex.ofRealHom Y z (fun t => up_ne (hz t)) n) ?_
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (combo (h.nonneg i) (h.rows i) _ fun j => hz (true,i,j)))
    (mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ =>
      pow_ne_zero _ (up_ne (hz _))) (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_))
  have hh (i : Fin k) : Up (-(z (false,i,j))⁻¹) := by
    rw [Up,Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
    exact div_pos (hz _) (Complex.normSq_pos.mpr (up_ne (hz _)))
  have hh' := combo (fun i => h.nonneg i j) (h.cols j) _ hh
  simp only [mul_neg,sum_neg_distrib,neg_ne_zero] at hh'
  exact hh'

theorem amgm {p z : Fin k → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (hz : ∀ j, 0 < z j) (n : ℕ) :
    ∏ j, z j ^ ((n:ℝ)*p j) ≤ (∑ j, p j * z j) ^ n := by
  have e (j) : z j ^ ((n:ℝ)*p j) = (z j ^ p j) ^ n := by
    rw [mul_comm,Real.rpow_mul_natCast (hz _).le]
  simp only [e]
  rw [prod_pow (f:=fun j => z j ^ p j)]
  exact pow_le_pow_left₀ (prod_nonneg fun j _ => Real.rpow_nonneg (hz j).le _)
    (Real.geom_mean_le_arith_mean_weighted _ _ _ (fun i _ => hp i) hs (fun i _ => (hz i).le)) _

theorem raw_good (h : DS Y) (n : ℕ) : Good powers (raw Y) (index Y n) (A:=Couple k n) := by
  refine ⟨raw_nn h,raw_stable h n,fun z hz => ?_⟩
  refine le_trans ?_ (joint (RingHom.id ℝ) Y z (fun t => (hz t).ne') n).symm.le
  have e (i j : Fin k) :
      z (false,i,j) ^ ((n:ℝ)*(1-Y i j)) =
        z (false,i,j) ^ n * (z (false,i,j))⁻¹ ^ ((n:ℝ)*Y i j) := by
    rw [mul_sub,mul_one, Real.rpow_sub (hz _), Real.rpow_natCast,
      Real.inv_rpow (hz _).le,div_eq_mul_inv]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,index,ite_true,Bool.false_eq_true,
    ite_false,e,prod_mul_distrib,RingHom.id_apply]
  rw [prod_comm (f:=fun i j => z (false,i,j)^n),
    prod_comm (f:=fun i j => (z (false,i,j))⁻¹ ^ ((n:ℝ)*Y i j))]
  refine mul_le_mul (prod_le_prod₀ (fun i _ => prod_nonneg fun j _ =>
    Real.rpow_nonneg (hz _).le _) fun i _ => amgm (h.nonneg i) (h.rows i) (fun j => hz (true,i,j)) n)
    (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => prod_nonneg fun i _ =>
      Real.rpow_nonneg (inv_nonneg.mpr (hz _).le) _) (fun j _ =>
        amgm (fun i => h.nonneg i j) (h.cols j) (fun i => inv_pos.mpr (hz (false,i,j))) n)) ?_)
    ?_ ?_
  · exact prod_nonneg fun j _ => prod_nonneg fun i _ => pow_nonneg (hz _).le _
  · exact mul_nonneg (prod_nonneg fun j _ => prod_nonneg fun i _ => pow_nonneg (hz _).le _)
      (prod_nonneg fun j _ => prod_nonneg fun i _ =>
        Real.rpow_nonneg (inv_nonneg.mpr (hz _).le) _)
  · exact prod_nonneg fun i _ => pow_nonneg (sum_nonneg fun j _ =>
      mul_nonneg (h.nonneg i j) (hz _).le) _

end Margin.Bethe
