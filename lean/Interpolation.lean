module

public import TiltLaw

@[expose] public section

/-! The exact cost and a supporting tilt on the integer support. -/
noncomputable section
namespace Margin.Board
open Finset Real Sample Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n b i d j : ℕ}

def score (m n d j : ℕ) :=
  log (d.choose j:ℝ) + j * log (p m n) + ((d:ℝ)-j) * log (q m n)

def slope (m n d j : ℕ) := score m n d (j+1) - score m n d j

def part (m n d : ℕ) := ⌊p m n * d⌋₊

def F (m n d : ℕ) := score m n d (part m n d) +
  (p m n * d - part m n d) * slope m n d (part m n d)

def cost (m n b : ℕ) := F m n (n-b) - log (g m n)

def tilt (m n b : ℕ) := slope m n (n-b) (part m n (n-b))

theorem slope_eq (hj : j < d) : slope m n d j =
    log ((d:ℝ)-j) - log (j+1:ℝ) + log (p m n) - log (q m n) := by
  have h : (↑(d.choose (j+1)):ℝ) * (j+1:ℝ) = ↑(d.choose j) * ((d:ℝ)-j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq d j
  have ha : 0 < (d.choose (j+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hb : 0 < (d.choose j:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj.le)
  have hc : 0 < (d:ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr hj)
  have he := congrArg log h
  rw [log_mul ha.ne' (by positivity),log_mul hb.ne' hc.ne'] at he
  unfold slope score
  push_cast
  linarith

theorem slope_anti (hij : i ≤ j) (hj : j < d) :
    slope m n d j ≤ slope m n d i := by
  rw [slope_eq hj,slope_eq (hij.trans_lt hj)]
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hij
  gcongr
  exact sub_pos.mpr (Nat.cast_lt.mpr hj)

theorem p_lt (hn : m < n) : p m n < 1 := by
  linarith [pq hn,q_pos hn]

theorem p_total (hn : m < n) : p m n * n = m := by
  rw [p,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.zero_le m |>.trans_lt hn).ne')]

theorem part_lt (hm : 0 < m) (hn : m < n) (hd : 0 < d) : part m n d < d :=
  (Nat.floor_lt (mul_nonneg (p_pos hm hn).le (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hd) (p_lt hn))

theorem score_support (hj : j < d) (hi : i ≤ d) :
    score m n d i ≤ score m n d j + ((i:ℝ)-j) * slope m n d j := by
  rcases le_total i j with h|h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ u hu ih =>
      have ha := slope_anti (m:=m) (n:=n) hu.le hj
      unfold slope at *
      push_cast at ih
      linarith
  · induction i,h using Nat.le_induction with
    | base => simp
    | succ u hu ih =>
      have ha := slope_anti (m:=m) (n:=n) hu hi
      specialize ih (by omega)
      unfold slope at *
      push_cast
      linarith

theorem supporting (hm : 0 < m) (hn : m < n) (hi : i ≤ d) :
    score m n d i ≤ F m n d + ((i:ℝ)-p m n*d) * slope m n d (part m n d) := by
  by_cases hd : d = 0
  · simp [hd,show i=0 by omega,F,part]
  unfold F
  linarith [score_support (m:=m) (n:=n) (part_lt hm hn (Nat.pos_of_ne_zero hd)) hi]

theorem log_g (hm : 0 < m) (hn : m < n) : log (g m n) = score m n n m := by
  have hp := p_pos hm hn
  have hq := q_pos hn
  have hc : 0 < (n.choose m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn.le)
  rw [g,log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_pow,log_pow,Nat.cast_sub hn.le,score]

theorem log_correction (hm : 0 < m) (hn : m < n) (hb : b ≤ n) (hi : i ≤ b)
    (hr : i ≤ m) (hf : m-i ≤ n-b) :
    log (correction m n b i) = log (g m n) - score m n (n-b) (m-i) := by
  have hp := p_pos hm hn
  have hq := q_pos hn
  have hc : 0 < (n.choose m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn.le)
  have he : 0 < ((n-b).choose (m-i):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hf)
  rw [correction, log_div (by positivity) he.ne', log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity), log_pow,log_pow,log_g hm hn,score,score,
    Nat.cast_sub hb,Nat.cast_sub hi,Nat.cast_sub hr]
  ring

theorem minorant (hm : 0 < m) (hn : m < n) : Minorant m n (cost m n) (tilt m n) := by
  intro b i hb hi hr hf
  rw [change, ← exp_add, ← Real.le_log_iff_exp_le (correction_pos hm hn b i hf),
    log_correction hm hn hb hi hr hf,cost,tilt]
  have he := supporting hm hn hf
  rw [Nat.cast_sub hr,Nat.cast_sub hb,mul_sub,p_total hn] at he
  linarith

theorem F_at (hd : p m n * d = j) :
    F m n d = score m n d j := by
  simp [F,part,hd]

@[simp] theorem F_zero (m n : ℕ) : F m n 0 = 0 := by
  simp [F,part,score]

theorem F_full (hm : 0 < m) (hn : m < n) : F m n n = log (g m n) :=
  (F_at (j:=m) (p_total hn)).trans (log_g hm hn).symm

theorem cost_zero (hm : 0 < m) (hn : m < n) : cost m n 0 = 0 := by
  simp [cost,F_full hm hn]

@[simp] theorem cost_full (m n : ℕ) : cost m n n = -log (g m n) := by
  simp [cost]

theorem one_aux (hm : 0 < m) (hn : m < n) (hi : i ≤ 1) :
    score m n (n-1) (m-i) = log (g m n) := by
  have he := log_correction hm hn (b:=1) (by omega) hi (by omega) (by omega)
  suffices hc : correction m n 1 i = 1 by
    rw [hc,log_one] at he
    linarith
  have hd : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hf : 0 < ((n-1).choose (m-i):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [correction,div_eq_iff hf.ne',one_mul]
  interval_cases i
  · have h := Nat.choose_mul_succ_eq (n-1) m
    rw [Nat.sub_add_cancel (by omega)] at h
    simp only [pow_zero,mul_one,Nat.sub_zero,pow_one,q]
    rw [← mul_div_assoc,div_eq_iff hd.ne']
    exact_mod_cast h.symm
  · have h := Nat.add_one_mul_choose_eq (n-1) (m-1)
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel hm] at h
    simp only [pow_one,Nat.sub_self,pow_zero,mul_one,p]
    rw [← mul_div_assoc,div_eq_iff hd.ne',mul_comm _ (n:ℝ)]
    exact_mod_cast h.symm

theorem cost_one (hm : 0 < m) (hn : m < n) : cost m n 1 = 0 := by
  have he : part m n (n-1) = m-1 := by
    have hh := p_pos hm hn
    rw [part,Nat.floor_eq_iff (by positivity),Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub hm,Nat.cast_one,mul_sub,p_total hn]
    constructor <;> linarith [p_lt hn]
  have hs := one_aux hm hn (show 0 ≤ 1 by omega)
  rw [Nat.sub_zero] at hs
  rw [cost,F,he,slope,Nat.sub_add_cancel hm,one_aux hm hn (le_refl 1),hs]
  ring

end Margin.Board
