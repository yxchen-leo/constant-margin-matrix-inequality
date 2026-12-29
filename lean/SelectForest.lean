module

public import Reserve
public import FractionalForest
public import LargeMargin
public import RowScore

@[expose] public section

/-! The fractional forest bound and the logarithmic score on a square table. -/
noncomputable section
namespace Margin.Board
open Finset Real Sample Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k} {e : Cell k} {r : Fin k}

def frac (n : ℕ) (B : Table k) (i j : Fin k) := ratio n (B i j)

def X (n : ℕ) (B : Table k) (e : Cell k) := frac n B e.1 e.2

theorem x_nonneg (n : ℕ) (B : Table k) (i j) : 0 ≤ frac n B i j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem x_le (h : Input m n B) (i j) : frac n B i j ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (h.pos.trans h.lt))).mpr (Nat.cast_le.mpr (bound h.marg _ _))

theorem x_rows (h : Input m n B) (i) : ∑ j, frac n B i j = 1 := by
  unfold frac ratio
  rw [← sum_div,← Nat.cast_sum,h.marg.1,div_self (Nat.cast_ne_zero.mpr (h.pos.trans h.lt).ne')]

theorem x_cols (h : Input m n B) (j) : ∑ i, frac n B i j = 1 := by
  unfold frac ratio
  rw [← sum_div,← Nat.cast_sum,h.marg.2,div_self (Nat.cast_ne_zero.mpr (h.pos.trans h.lt).ne')]

theorem nodes_eq (U : Finset (Cell k)) :
    Sparse.nodes ends U = (U.image Prod.fst).disjSum (U.image Prod.snd) := by
  ext v
  cases v <;> simp [Sparse.mem_nodes,ends,side,left,right,eq_comm]

theorem inside_box (U : Finset (Cell k)) :
    U ⊆ U.image Prod.fst ×ˢ U.image Prod.snd :=
  fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩

theorem fractional (h : Input m n B) :
    Sparse.Fractional ends (fun e => 2*X n B e-(X n B e)^2) := by
  intro U hu
  let R := U.image Prod.fst
  let C := U.image Prod.snd
  have hx : ∑ e ∈ U, X n B e ≤ ∑ i ∈ R, ∑ j ∈ C, frac n B i j :=
    (sum_le_sum_of_subset_of_nonneg (inside_box U) (fun _ _ _ => x_nonneg n B _ _)).trans_eq
      (sum_product' R C _)
  rw [nodes_eq,card_disjSum,Nat.cast_add]
  apply ForestCharge.component U (X n B) R.card C.card (card_pos.mpr (hu.image _))
  · exact (card_le_card (inside_box U)).trans_eq (card_product _ _)
  · refine hx.trans ((sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp))
    exact (sum_le_univ_sum_of_nonneg (x_nonneg n B i)).trans_eq (x_rows h i)
  · rw [sum_comm] at hx
    refine hx.trans ((sum_le_sum (g:=fun _ => (1:ℝ)) (fun j _ => ?_)).trans_eq (by simp))
    exact (sum_le_univ_sum_of_nonneg (fun i => x_nonneg n B i j)).trans_eq (x_cols h j)

theorem select (h : Input m n B) (U : Finset (Cell k)) (w : Cell k → ℝ) :
    ∃ L ⊆ U, Forest ends L ∧ ∑ e ∈ U \ L, w e ≤ ∑ e ∈ U, (1-X n B e)^2*w e := by
  have hy (e : Cell k) : 0 ≤ 2*X n B e-(X n B e)^2 := by
    unfold X
    nlinarith [x_nonneg n B e.1 e.2,x_le h e.1 e.2]
  obtain ⟨L,hl,hf,hg⟩ := Sparse.choose (fun e => by simp [ends,side,left,right])
    (fractional h) hy U w
  exact ⟨L,hl,hf,hg.trans_eq (sum_congr rfl fun e _ => by ring)⟩

def Urow (m n : ℕ) (B : Table k) (i : Fin k) := ∑ j, cost m n (B i j)

def Vrow (m n : ℕ) (B : Table k) (i : Fin k) :=
  ∑ j, (1-frac n B i j)^2 * cost m n (B i j)

theorem away_prod (r : Fin k) : away r = univ.erase r ×ˢ univ := by
  ext e
  simp [mem_away]

theorem estimate (h : Input m n B) (r : Fin k) :
    0 < (Z m n B:ℝ) ∧ -log (Z m n B:ℝ) ≤ log (g m n) + Urow m n B r +
      ∑ i ∈ univ.erase r, Vrow m n B i := by
  obtain ⟨L,hl,hf,hg⟩ := select h (away r) (fun e => cost m n (B e.1 e.2))
  have hh := row_product h r hf disjoint_sdiff (minorant h.pos h.lt) (union_sdiff_of_subset hl)
  have hg₀ := g_pos h.pos h.lt
  have h₁ := rowGain_pos (cost m n) B r
  have h₂ := gain_pos (cost m n) B (away r \ L)
  have hp := mul_pos h₁ h₂
  have hz := pos_of_mul_pos_right (hp.trans_le hh) hg₀.le
  refine ⟨hz,?_⟩
  have ht := log_le_log hp hh
  rw [log_mul h₁.ne' h₂.ne',log_mul hg₀.ne' hz.ne',rowGain,gain,← exp_sum,← exp_sum,
    log_exp,log_exp,sum_neg_distrib,sum_neg_distrib] at ht
  rw [away_prod,sum_product] at hg
  rw [away_prod] at ht
  unfold X at hg
  unfold Urow Vrow
  linarith only [ht,hg]

theorem average {B : Table 4} (h : Input m n B) :
    -4*log (Z m n B:ℝ) ≤ ∑ i, S m n (B i) := by
  have hh := ForestCharge.four_rows (-log (Z m n B:ℝ)) (log (g m n))
    (Urow m n B) (Vrow m n B) (fun r => by
      rw [← sum_erase_eq_sub (mem_univ r)]
      exact (estimate h r).2)
  have he (r : Fin 4) : S m n (B r) =
      log (g m n) + Urow m n B r + 3*Vrow m n B r := by
    rw [S,Urow,Vrow,mul_sum,add_assoc,← sum_add_distrib]
    exact congrArg (log (g m n)+·) (sum_congr rfl fun j _ => by unfold rate frac; ring)
  simpa only [he,mul_neg,neg_mul] using hh

theorem strict_S {B : Table 4} (h : Input m n B) (hs : ∑ i, S m n (B i) < 0) :
    1 < Z m n B := by
  have ht := average h
  have hl : 0 < log (Z m n B:ℝ) := by linarith only [ht,hs]
  have hh := (log_pos_iff (estimate h 0).1.le).mp hl
  exact_mod_cast hh

theorem V_le (h : Input m n B) (i j : Fin k) :
    (1-frac n B i j)^2 * cost m n (B i j) ≤ LargeMargin.f (frac n B i j)/2 := by
  rcases (bound h.marg i j).eq_or_lt with he|he
  · simp [frac,ratio,he,LargeMargin.f,div_self (Nat.cast_ne_zero (R:=ℝ) |>.mpr
      (h.pos.trans h.lt).ne')]
  refine (mul_le_mul_of_nonneg_left (cost_le h.pos h.lt he) (sq_nonneg _)).trans_eq ?_
  unfold frac ratio LargeMargin.f
  ring

theorem total_V (h : Input m n B) (r : Fin k) {D : ℝ} (hD : 2 ≤ D)
    (hc : ∀ i, ((univ.filter fun j => 0 < B i j).card:ℝ) ≤ D) :
    2*(∑ i ∈ univ.erase r, Vrow m n B i) ≤ ((k:ℝ)-1) * LargeMargin.charge D := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (h.pos.trans h.lt)
  have he (i j) : 0 < frac n B i j ↔ 0 < B i j := by
    rw [frac,ratio,lt_div_iff₀ hp,zero_mul,Nat.cast_pos]
  refine le_trans ?_ (LargeMargin.total_charge (frac n B) r D hD
    (fun i => by simp only [he]; exact hc i) (x_nonneg n B) (x_rows h))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Vrow,mul_sum]
  exact sum_le_sum fun j _ => by linarith only [V_le h i j]

theorem g_pi (hm : 0 < m) (hn : m < n) (hs : 2*m ≤ n) :
    log (g m n) < -log (π*m)/2 := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (hm.trans hn)
  have ht : (1:ℝ)/2 ≤ q m n := by
    have h' : 2*(m:ℝ) ≤ n := by exact_mod_cast hs
    rw [q,Nat.cast_sub hn.le,le_div_iff₀ hn']
    linarith
  have hu : π*m ≤ 2*π*p m n*q m n*n := by
    rw [show 2*π*p m n*q m n*n = π*m*(2*q m n) by
      linear_combination (2*π*q m n)*p_total hn]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have he := log_le_log (by positivity : 0 < π*m) hu
  linarith only [he,g_lt hm hn]

theorem large_row (h : Input m n B) (hs : 2*m ≤ n) (hk : 1 < (k:ℝ))
    {D : ℝ} (hD : 2 ≤ D) (hc : ∀ i, ((univ.filter fun j => 0 < B i j).card:ℝ) ≤ D)
    (ht : LargeMargin.threshold k D ≤ m)
    (he : 1/(k:ℝ) ≤ min (X n B e) (1-X n B e)) : 1 < Z m n B := by
  let r := e.1
  have hk' : 0 < k := Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans hk)
  have hp := LargeMargin.reserve hk' (frac n B r) (x_nonneg n B r) (x_rows h r) e.2 he
  have hp₀ : 0 < ((k:ℝ)-1)/(k:ℝ)^2 := div_pos (sub_pos.mpr hk) (by positivity)
  have hr (j : Fin k) : B r j < n := by
    refine lt_of_le_of_ne (bound h.marg _ _) ?_
    intro hj
    have ht' := hp₀.trans_le hp
    have h₀ : 1 - frac n B r j = 0 := by
      simp [frac,ratio,hj,div_self (Nat.cast_ne_zero (R:=ℝ) |>.mpr (h.pos.trans h.lt).ne')]
    exact ht'.ne' (prod_eq_zero (mem_univ j) h₀)
  have hh (j : Fin k) : 0 < 1-frac n B r j :=
    sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr (h.pos.trans h.lt))).mpr (Nat.cast_lt.mpr (hr j)))
  have hm' := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  have hT := ((LargeMargin.threshold_iff hk hD).mp ht).trans
    (mul_le_mul_of_nonneg_left hp (mul_pos pi_pos hm').le)
  have h₁ := log_le_log (exp_pos _) hT
  rw [log_exp,log_mul (mul_pos pi_pos hm').ne' (hp₀.trans_le hp).ne',
    log_prod (fun i _ => (hh i).ne')] at h₁
  have h₂ : 2*Urow m n B r ≤ -∑ j, log (1-frac n B r j) := by
    rw [Urow,mul_sum,← sum_neg_distrib]
    exact sum_le_sum fun j _ => by
      rw [frac,ratio]
      linarith only [cost_le h.pos h.lt (hr j)]
  have hh' := estimate h r
  have hv := total_V h r hD hc
  have hz : 0 < log (Z m n B:ℝ) := by
    linarith only [hh'.2,hv,h₁,h₂,g_pi h.pos h.lt hs]
  exact_mod_cast (log_pos_iff hh'.1.le).mp hz

end Margin.Board
