module

public import SheetSwitch

@[expose] public section

/-! Weighted switching and a comparison with the hard average.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A S : Type} [Fintype E] [DecidableEq E] [Fintype A]
   [Fintype S] [DecidableEq S] (D : Panel E A)
variable {t δ : ℝ} {L : ℕ}

def order := ∑ e, D.q e
def discount (t : ℝ) := ((1-t)/2)^D.order
def total (p : Wiring E S) (t : ℝ) := (D.over p).Z (fun _ => t)

omit [Fintype A] [DecidableEq E] in
theorem discount_pos (hu : t < 1) : 0 < D.discount t :=
  pow_pos (by linarith : 0 < (1-t)/2) _

omit [Fintype A] [DecidableEq E] [Fintype S] [DecidableEq S] in
theorem bond_interval (ht : 0 ≤ t) (hu : t < 1) (p : Wiring E S) (a : S → A) (i : Port E S) :
    D.discount t ≤ D.bond p (fun _ => t) a i ∧ D.bond p (fun _ => t) a i ≤ 1 := by
  have h := bounds ht hu.le (D.row i.1 (a i.2)) (D.col i.1 (a (p i.1 i.2)))
  exact ⟨(pow_le_pow_of_le_one (by linarith : 0 ≤ (1-t)/2) (by linarith)
      (single_le_sum (f:=D.q) (fun _ _ => Nat.zero_le _) (mem_univ i.1))).trans h.1, h.2⟩

def feeAt (i j : Port E S) (d : ℝ) (k : Port E S) :=
  (if i=k then d else 1) * (if j=k then d else 1)

omit [Fintype A] [Fintype S] in
theorem bond_cost (ht : 0 ≤ t) (hu : t < 1) (p : Wiring E S) (a : S → A)
    (e : E) (x y : S) (i : Port E S) :
    0 ≤ feeAt (e,x) (e,y) (D.discount t) i * D.bond p (fun _ => t) a i ∧
    feeAt (e,x) (e,y) (D.discount t) i * D.bond p (fun _ => t) a i ≤
      D.bond (switch p e x y) (fun _ => t) a i := by
  have hl := D.discount_pos hu
  have h₁ := D.bond_interval ht hu p a i
  have h₂ := D.bond_interval ht hu (switch p e x y) a i
  have hh := h₁.1.trans h₁.2
  constructor
  · exact mul_nonneg (by unfold feeAt; split_ifs <;> positivity) (hl.le.trans h₁.1)
  have he : D.discount t * D.bond p (fun _ => t) a i ≤
      D.bond (switch p e x y) (fun _ => t) a i :=
    (mul_le_of_le_one_right hl.le h₁.2).trans h₂.1
  unfold feeAt
  split_ifs with h k k
  · exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.le hh) (hl.le.trans h₁.1)).trans he
  · simpa using he
  · simpa using he
  rw [one_mul,one_mul,bond,bond,switch_eq h k]

theorem toll (ht : 0 ≤ t) (hu : t < 1) (p : Wiring E S) (e : E) (x y : S) :
    D.total p t ≤ (D.discount t ^ 2)⁻¹ * D.total (switch p e x y) t := by
  rw [← inv_mul_le_iff₀ (inv_pos.mpr (pow_pos (D.discount_pos hu) 2)),inv_inv,total,total,
    collect,collect,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := prod_le_prod₀ (s:=univ)
    (fun i _ => (D.bond_cost ht hu p a e x y i).1)
    (fun i _ => (D.bond_cost ht hu p a e x y i).2)
  have he : (∏ i, feeAt (e,x) (e,y) (D.discount t) i) = D.discount t ^ 2 := by
    simp only [feeAt,prod_mul_distrib]
    simp [sq]
  rw [prod_mul_distrib,he] at h
  rw [weight,weight,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h ((D.over p).positive a).le

omit [DecidableEq E] in
theorem hard_comparison (ht : 0 ≤ t) (hu : t ≤ 1) (p : Wiring E S) :
    (((1+t)/2)^D.order)^Fintype.card S * D.total p 1 ≤ D.total p t := by
  have he : (((1+t)/2)^D.order)^Fintype.card S =
      ∏ i : Port E S, ((1+t)/2)^(D.q i.1) := by
    simp [Port,Fintype.prod_prod_type,prod_pow,← prod_pow_eq_pow_sum,order]
  rw [total,total,collect,collect,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [weight,Algebra.algebraMap_self_apply]
  rw [mul_left_comm,he,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ fun i _ => to_hard ht hu (D.q i.1) (D.r _ _) (D.s _ _)) ((D.over p).positive _).le
  intro i _
  exact mul_nonneg (by positivity) ((bounds zero_le_one le_rfl (D.row _ _) (D.col _ _)).1.trans'
    (pow_nonneg (by norm_num) _))

variable [Nonempty A] [Nonempty S]

theorem extract (ht : 0 ≤ t) (hu : t < 1) (hd : 0 < δ)
    (hn : 2*L ≤ Fintype.card S)
    (h : 4*(sizeBound E L * (D.discount t ^ 2)⁻¹) ≤ δ * Fintype.card S) :
    ∃ p : Wiring E S, flaw p L < δ ∧
      (((1+t)/2)^D.order)^Fintype.card S * (∑ q : Wiring E S, D.total q 1) ≤
        2 * Fintype.card (Wiring E S) * D.total p t := by
  have h0 := D.discount_pos hu
  obtain ⟨p,hp,h₁⟩ := abundant (fun q => D.total q t)
    (fun q => (D.over q).Z_pos (fun _ => ht) (fun _ => hu)) (by positivity) hd
    (D.toll ht hu) L hn h
  refine ⟨p,hp,le_trans ?_ h₁⟩
  rw [mul_sum]
  exact sum_le_sum fun q _ => D.hard_comparison ht hu.le q

def RichAt (D : Panel E A) (S : Type) [Fintype S] [DecidableEq S] : Prop :=
  (Fintype.card (Wiring E S):ℝ) ≤
    ((Fintype.card S:ℝ)+1)^Fintype.card A * ∑ q : Wiring E S, D.total q 1

def limitVal (t : ℝ) := Real.log (((1+t)/2)^D.order)

def loss (A : Type) [Fintype A] (n : ℕ) :=
  Real.log (2*((n:ℝ)+1)^Fintype.card A) / n

theorem get_pressure (ht : 0 ≤ t) (hu : t < 1) (hd : 0 < δ)
    (hn : 2*L ≤ Fintype.card S)
    (h : 4*(sizeBound E L * (D.discount t ^ 2)⁻¹) ≤ δ * Fintype.card S)
    (hs : D.RichAt S) :
    ∃ p : Wiring E S, flaw p L < δ ∧
      D.limitVal t - loss A (Fintype.card S) ≤ D.pressure p t := by
  obtain ⟨p,hp,hh⟩ := D.extract ht hu hd hn h
  have h₀ : 0 < (D.over p).Z (fun _ => t) :=
    (D.over p).Z_pos (fun _ => ht) (fun _ => hu)
  have ht' : 0 < ((1+t)/2)^D.order := by positivity
  let c := (Fintype.card S:ℝ)
  let b := (Fintype.card (Wiring E S):ℝ)
  have cb : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have cc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have he : (((1+t)/2)^D.order)^Fintype.card S ≤
      2 * (c+1)^Fintype.card A * (D.over p).Z (fun _ => t) := by
    apply le_of_mul_le_mul_right _ cb
    refine (mul_le_mul_of_nonneg_left hs (pow_nonneg ht'.le _)).trans ?_
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ (c+1)^Fintype.card A by positivity)
    change _ ≤ (c+1)^Fintype.card A * (2*b*(D.over p).Z (fun _ => t)) at hh'
    linarith only [hh']
  refine ⟨p,hp,?_⟩
  have hl := Real.log_le_log (pow_pos ht' _) he
  rw [Real.log_mul (by positivity) h₀.ne',Real.log_pow] at hl
  rw [limitVal,loss,pressure,sub_le_iff_le_add,← add_div,le_div_iff₀ cc]
  linarith

open Filter Topology

theorem loss_zero (A : Type) [Fintype A] : Tendsto (loss A) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right atTop 1 hn)
  have hi := tendsto_const_nhds (x:=Real.log 2) (f:=atTop (α:=ℕ))
  have h₁ := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn).const_add 1
  have he := (hi.div_atTop hn).add ((h.mul h₁).const_mul (Fintype.card A:ℝ))
  simp only [mul_zero,zero_mul,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  rw [loss, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  simp only [Function.comp_apply,id_eq]
  field_simp

def Large := ∀ N : ℕ, ∃ n ≥ N, D.RichAt (Fin n)

omit [DecidableEq E] in
theorem scale {ε C : ℝ} (hd : 0 < δ) (he : 0 < ε) (A : Type) [Fintype A] (L : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 2*L ≤ n ∧ C ≤ δ*n ∧ loss A n < ε := by
  have f := (loss_zero A).eventually (gt_mem_nhds he)
  obtain ⟨k,hk⟩ := exists_nat_gt (C/δ)
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop (2*L),eventually_ge_atTop k,f] with n hn hn' hn''
  refine ⟨hn,?_,hn''⟩
  rw [mul_comm]
  exact (div_le_iff₀ hd).mp (hk.le.trans (Nat.cast_le.mpr hn'))

omit [Nonempty S] in
theorem from_large (h : D.Large) (ht : 0 ≤ t) (hu : t < 1) (hd : 0 < δ)
    (L : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, 0 < n ∧ ∃ p : Wiring E (Fin n), flaw p L < δ ∧
      D.limitVal t - ε ≤ D.pressure p t := by
  obtain ⟨N,hN⟩ := scale (C:=4*(sizeBound E L * (D.discount t ^ 2)⁻¹)) hd he A L
  obtain ⟨n,hn,hp⟩ := h (N+1)
  obtain ⟨hl,hc,hh⟩ := hN n (by omega)
  have hn' : 0 < n := by omega
  let := NeZero.of_pos hn'
  obtain ⟨p,hf,hg⟩ := D.get_pressure ht hu hd (by simpa using hl) (by simpa using hc) hp
  rw [Fintype.card_fin] at hg
  exact ⟨n,hn',p,hf,le_trans (sub_le_sub_left hh.le _) hg⟩

omit [Nonempty S] in
theorem soft_lower (hv : D.Valid) (h : D.Large) (ht : 0 ≤ t) (hu : t < 1) :
    D.limitVal t ≤ Real.log (D.Z (fun _ => t)) := by
  by_contra! hh
  let ε := (D.limitVal t - Real.log (D.Z (fun _ => t)))/6
  have he : 0 < ε := by unfold ε; linarith
  have h₀ := D.ceiling0 hu
  obtain ⟨n,_,hn⟩ := small_power ht hu (D.ceiling t) he 0
  let δ := ε / (D.ceiling t * (words E (2*n+2)).card + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT,hT',hT'',q,hq,hq'⟩ := D.sparse_cover hv ht hu hd (2*n+2) he
  obtain ⟨k,hk,p,hp,hp'⟩ := D.from_large h ht hu hd (2*n+2) he
  let := NeZero.of_pos hk
  have hg := (abs_le.mp (D.pressure_gap hv ht hu n p q)).2
  have e (a : ℝ) (ha : a < δ) :
      a * (D.ceiling t * (words E (2*n+2)).card) ≤ ε := by
    apply (mul_le_mul_of_nonneg_right ha.le (by positivity)).trans
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  linarith only [he,hg,hn,hp',hq',e _ hp,e _ hq,
    show 6*ε = D.limitVal t - Real.log (D.Z (fun _ => t)) by unfold ε;ring]

omit [DecidableEq E] [Nonempty A] [Nonempty S] in
theorem continuousZ : Continuous (fun t : ℝ => D.Z (fun _ => t)) := by
  have h (d i j : ℕ) : Continuous (fun t : ℝ => kernel d t i j) :=
    continuous_iff_continuousAt.mpr (fun x => (real_rate d i j x).continuousAt)
  simp only [Z]
  fun_prop (disch:=apply h)

omit [Nonempty S] in
theorem hard_lower (hv : D.Valid) (h : D.Large) : 1 ≤ D.Z (fun _ => (1:ℝ)) := by
  have hf : Continuous (fun t : ℝ => ((1+t)/2)^D.order) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      eventually_mem_nhdsWithin
  have hh : ((1+(1:ℝ))/2)^D.order ≤ D.Z (fun _ => (1:ℝ)) :=
    le_of_tendsto_of_tendsto hf.continuousWithinAt D.continuousZ.continuousWithinAt
      (he.mono fun t ht => (Real.log_le_log_iff (by have := ht.1; positivity)
        (D.Z_pos (fun _ => ht.1.le) (fun _ => ht.2))).mp (D.soft_lower hv h ht.1.le ht.2))
  norm_num at hh
  exact hh

end Margin.Channel.Panel
