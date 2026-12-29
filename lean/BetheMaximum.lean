module

public import BinomialCentre
public import CoverLimit
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The ordinary variational Bethe permanent, with the convention at an empty feasible set. -/
noncomputable section
namespace Margin.Bethe
open Finset Cross Parts Real Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
variable {a : Couple k n} {i j : Fin k}


abbrev Square (k : ℕ) := Fin k → Fin k → ℝ

def feasible (X : Square k) := {Y | DS Y ∧ Supported X Y}

/-- Insert zero to cover the case where there are no feasible matrices. -/
def ordinary (X : Square k) := sSup (insert 0 (value X '' feasible X))

theorem closed_all {A : Type} [TopologicalSpace A] {I : Type} (P : I → A → Prop)
    (h : ∀ i, IsClosed {a | P i a}) : IsClosed {a | ∀ i, P i a} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem proj (i j : Fin k) : Continuous fun Y : Square k => Y i j :=
  (continuous_apply j).comp (continuous_apply i)

theorem closed (X : Square k) : IsClosed (feasible X) := by
  have h₁ : IsClosed {Y : Square k | ∀ i j, 0 ≤ Y i j} :=
    closed_all (fun i (Y : Square k) => ∀ j, 0 ≤ Y i j) fun i =>
      closed_all (fun j (Y : Square k) => 0 ≤ Y i j) fun j => isClosed_le continuous_const (proj i j)
  have h₂ : IsClosed {Y : Square k | ∀ i, ∑ j, Y i j = 1} :=
    closed_all (fun i (Y : Square k) => ∑ j, Y i j = 1) fun i =>
      isClosed_eq (continuous_finsetSum _ fun j _ => proj i j) continuous_const
  have h₃ : IsClosed {Y : Square k | ∀ j, ∑ i, Y i j = 1} :=
    closed_all (fun j (Y : Square k) => ∑ i, Y i j = 1) fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => proj i j) continuous_const
  have h₄ : IsClosed {Y : Square k | Supported X Y} :=
    closed_all (fun i (Y : Square k) => ∀ j, X i j = 0 → Y i j = 0) fun i =>
      closed_all (fun j (Y : Square k) => X i j = 0 → Y i j = 0) fun j => by
        by_cases he : X i j = 0
        · simp only [he,forall_const]
          exact isClosed_eq (proj i j) continuous_const
        simp [he]
  convert! h₁.inter (h₂.inter (h₃.inter h₄)) using 1
  exact Set.ext fun Y => ⟨fun ⟨h,s⟩ => ⟨h.nonneg,h.rows,h.cols,s⟩,
    fun ⟨a,b,c,s⟩ => ⟨⟨a,b,c⟩,s⟩⟩

theorem compact (X : Square k) : IsCompact (feasible X) :=
  (isCompact_Icc (a:=(0:Square k)) (b:=1)).of_isClosed_subset (closed X)
    fun _ h => ⟨h.1.nonneg,h.1.le⟩

def continuousFactor (x p : ℝ) :=
  exp (p*log x - p*log p + (1-p)*log (1-p))

theorem extend {p x : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hs : x = 0 → p = 0) : factor x p = continuousFactor x p := by
  rcases hp.eq_or_lt with hp|hp
  · simp [factor, continuousFactor, ← hp]
  have hx' := ypos hx hs hp
  have he : (1-p)^(1-p) = exp ((1-p)*log (1-p)) := by
    rcases hu.eq_or_lt with hu|hu
    · simp [hu]
    rw [rpow_def_of_pos (sub_pos.mpr hu),mul_comm]
  rw [factor,he,rpow_def_of_pos (div_pos hx' hp),log_div hx'.ne' hp.ne',
    ← exp_add,continuousFactor]
  congr 1
  ring

theorem value_continuous (hx : ∀ i j, 0 ≤ X i j) :
    ContinuousOn (value X) (feasible X) := by
  have h : Continuous (fun Y : Square k => ∏ i, ∏ j, continuousFactor (X i j) (Y i j)) := by
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    have hc := proj i j
    exact Continuous.rexp (((hc.mul continuous_const).sub (continuous_mul_log.comp hc)).add
      (continuous_mul_log.comp (continuous_const.sub hc)))
  exact h.continuousOn.congr fun _ hY => prod_congr rfl fun i _ =>
    prod_congr rfl fun j _ => extend (hx i j) (hY.1.nonneg i j) (hY.1.le i j) (hY.2 i j)

theorem maximizer (hx : ∀ i j, 0 ≤ X i j) (he : (feasible X).Nonempty) :
    ∃ Y ∈ feasible X, ordinary X = value X Y ∧ ∀ Z ∈ feasible X, value X Z ≤ value X Y := by
  obtain ⟨Y,hy,hv⟩ := (compact X).exists_isMaxOn he (value_continuous hx)
  have h : IsGreatest (value X '' feasible X) (value X Y) :=
    ⟨⟨Y,hy,rfl⟩, fun _ ⟨_,hz,e⟩ => e ▸ hv hz⟩
  exact ⟨Y,hy,(h.insert 0).csSup_eq.trans (max_eq_right (val_nonneg hx hy.1)),
    fun _ hz => hv hz⟩

theorem empty (he : ¬(feasible X).Nonempty) : ordinary X = 0 := by
  simp [ordinary, Set.not_nonempty_iff_eq_empty.mp he]

theorem bounds (hx : ∀ i j, 0 ≤ X i j) (hn : 0 < n) :
    0 ≤ ordinary X ∧ ordinary X ^ n ≤ evaluate n X ∧
      evaluate n X ≤ (n+1:ℝ)^(2*(k*k)) * ordinary X ^ n := by
  by_cases he : (feasible X).Nonempty
  · obtain ⟨Y,hy,he,hmax⟩ := maximizer hx he
    have hp := val_nonneg hx hy.1
    rw [he]
    exact ⟨hp,finite_lower hx hy.1 hy.2 n,
      finite_upper hn hx hp (fun Z h h' => hmax Z ⟨h,h'⟩)⟩
  rw [empty he]
  have hv : 0 ≤ evaluate n X :=
    sum_nonneg fun _ _ => mul_nonneg (Rat.cast_nonneg.mpr (coeff_pos _ _).le)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hx _ _) _)
  exact ⟨le_rfl, (zero_pow hn.ne').le.trans hv,
    finite_upper hn hx le_rfl (fun Z h h' => (he ⟨Z,h,h'⟩).elim)⟩

theorem no_matching (hx : ∀ i j, 0 ≤ X i j) (he : ¬∃ p, supports X p) :
    ordinary X = 0 ∧ ¬(feasible X).Nonempty := by
  have hh := (bounds hx (n:=1) one_pos).2.1
  rw [pow_one,zero_eval one_pos he] at hh
  refine ⟨le_antisymm hh (bounds hx (n:=1) one_pos).1,?_⟩
  rintro ⟨Y,h,hY⟩
  have hp : 0 < value X Y := by
    refine prod_pos fun i _ => prod_pos fun j _ => ?_
    rw [extend (hx i j) (h.nonneg i j) (h.le i j) (hY i j)]
    exact exp_pos _
  have hh' := finite_lower hx h hY 1
  rw [pow_one,zero_eval one_pos he] at hh'
  exact hp.not_ge hh'

def errorFactor (k n : ℕ) := ((n+1:ℝ)^(2*(k*k))) ^ (n:ℝ)⁻¹

theorem finite_roots (hx : ∀ i j, 0 ≤ X i j) (hn : 0 < n) :
    ordinary X ≤ degreeRoot X n ∧ degreeRoot X n ≤ errorFactor k n * ordinary X := by
  obtain ⟨hp,hl,hu⟩ := bounds hx hn
  have h₀ := pow_nonneg hp n
  have hi : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have h₁ := rpow_le_rpow h₀ hl hi
  have h₂ := rpow_le_rpow (h₀.trans hl) hu hi
  rw [pow_rpow_inv_natCast hp hn.ne'] at h₁
  rw [mul_rpow (by positivity) h₀, pow_rpow_inv_natCast hp hn.ne'] at h₂
  exact ⟨h₁,h₂⟩

theorem error_limit (k : ℕ) : Tendsto (errorFactor k) atTop (𝓝 1) := by
  have h := (tendsto_rpow_div_mul_add ((2*(k*k):ℕ):ℝ) 1 (-1) one_ne_zero.symm).comp
    (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine h.congr fun n => ?_
  rw [Function.comp_apply,one_mul,add_neg_cancel_right,div_eq_mul_inv,
    rpow_natCast_mul (by positivity)]
  rfl

/-- Corollary 1.2, including the initial segment before the high-margin
threshold and the case of empty support. -/
theorem variational_limit (hx : ∀ i j, 0 ≤ X i j) :
    Tendsto (degreeRoot X) atTop (𝓝 (ordinary X)) ∧
      ∀ L : ℕ, 0 < L → sInf (degreeRoot X '' Set.Ici L) = ordinary X := by
  have lim : Tendsto (fun n => errorFactor k n * ordinary X) atTop (𝓝 (ordinary X)) := by
    simpa using (error_limit k).mul_const (ordinary X)
  have h : Tendsto (degreeRoot X) atTop (𝓝 (ordinary X)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      ((eventually_gt_atTop 0).mono fun _ hn => (finite_roots hx hn).1)
      ((eventually_gt_atTop 0).mono fun _ hn => (finite_roots hx hn).2)
  exact ⟨h, fun _ hL => tail_inf h fun _ hn => (finite_roots hx (hL.trans_le hn)).1⟩

theorem limsup_eq (hx : ∀ i j, 0 ≤ X i j) :
    limsup (degreeRoot X) atTop = ordinary X :=
  (variational_limit hx).1.limsup_eq

end Margin.Bethe
