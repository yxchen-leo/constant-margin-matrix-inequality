module

public import SparsePacking

@[expose] public section

/-! A finite sequence of double covers with few short bypasses.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A : Type} [Fintype E] [DecidableEq E] [Fintype A] [Nonempty A]
  (D : Panel E A) {n L : ℕ} {t δ γ : ℝ}

def Attained (L : ℕ) (t δ H : ℝ) :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
    (p : Wiring E S), flaw p L < δ ∧ D.pressure p t ≤ H

theorem descend (hv : D.Valid) (ht : 0 ≤ t) (hu : t < 1)
    (hg : 0 ≤ γ) (hn : L ≤ n) (h : 2 * D.ceiling t * t^n ≤ γ)
    (a : ℕ) {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (p : Wiring E S)
    (ha : burden p L < a * (δ/((words E n).card * sizeBound E L + 1))) :
    D.Attained L t δ (D.pressure p t + γ * burden p L) := by
  induction a generalizing S with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at ha
    exact ((cost0 p L).not_gt ha).elim
  | succ a ih =>
    by_cases hb : flaw p L < δ
    · exact ⟨S,inferInstance,inferInstance,inferInstance,p,hb,
        le_add_of_nonneg_right (mul_nonneg hg (cost0 _ _))⟩
    obtain ⟨U,hs,hU,hc⟩ := maximal_set p L n
    have hm := packing hc
    have hf := drop hs hU hn
    have hx : 0 ≤ U.card/(Fintype.card S:ℝ) := by positivity
    have h₀ := cost_factor E L
    have H : δ/((words E n).card * sizeBound E L + 1) ≤ U.card/(Fintype.card S:ℝ) :=
      (div_le_iff₀ (by positivity)).mpr ((le_of_not_gt hb).trans
        (hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx)))
    rw [Nat.cast_add,Nat.cast_one] at ha
    obtain ⟨T,hT,hT',hT'',q,hq,hq'⟩ := ih (twice p U) (by linarith only [ha,hf,H])
    refine ⟨T,hT,hT',hT'',q,hq,hq'.trans ?_⟩
    linarith only [D.price hv ht hu hs, mul_le_mul_of_nonneg_left hf hg,
      mul_le_mul_of_nonneg_left h hx]

theorem small_power (ht : 0 ≤ t) (hu : t < 1) (a : ℝ) {ε : ℝ} (he : 0 < ε) (L : ℕ) :
    ∃ n ≥ L, a*t^n < ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ht hu).const_mul a
  rw [mul_zero] at h
  exact ((eventually_ge_atTop L).and (h.eventually (gt_mem_nhds he))).exists

theorem sparse_cover (hv : D.Valid) (ht : 0 ≤ t) (hu : t < 1) (hd : 0 < δ)
    (L : ℕ) {ε : ℝ} (he : 0 < ε) :
    D.Attained L t δ (Real.log (D.Z (fun _ => t)) + ε) := by
  have h₀ := cost_factor E L
  let γ := ε / (sizeBound E L + 1)
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨n,hn,h⟩ := small_power ht hu (2 * D.ceiling t) hg L
  let p : Wiring E Unit := fun _ => 1
  have hr : 0 < δ/((words E n).card * sizeBound E L + 1) := by positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (burden p L / (δ/((words E n).card * sizeBound E L + 1)))
  obtain ⟨S,hs,hs',hs'',q,hq,hr'⟩ := D.descend hv ht hu hg.le hn h.le a p ((div_lt_iff₀ hr).mp ha)
  refine ⟨S,hs,hs',hs'',q,hq,hr'.trans ?_⟩
  have hp : D.pressure p t = Real.log (D.Z (fun _ => t)) := by simp [p,pressure,alone]
  rw [hp]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left ((start_cost p L).trans
    (le_add_of_nonneg_right zero_le_one)) hg.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))

end Margin.Channel.Panel
