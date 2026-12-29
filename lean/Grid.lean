module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A kernel calculation of the grid inequality of Section 6.
Use powers of rational bounds on exp(1) and integer comparisons. -/

namespace OrderFour
set_option autoImplicit false

def lo : ℕ → ℕ
  | 0 => 0
  | 1 => 1000
  | 2 => 1306
  | 3 => 1495
  | 4 => 1632
  | 5 => 1740
  | 6 => 1828
  | 7 => 1903
  | 8 => 1969
  | 9 => 2026
  | 10 => 2078
  | _ => 2125

abbrev certify (j : ℕ) : Prop :=
  let u := 1000*j - lo j
  1 ≤ u ∧ lo j ≤ 1000*j ∧
  (j.factorial)^1000 * 27182819^(u-1) ≤ (j^j)^1000 * 10000000^(u-1) ∧
  (j^j)^1000 * 10000000^u ≤ (j.factorial)^1000 * 27182818^u

set_option maxRecDepth 4000 in
theorem integer_bounds : (List.range 10).all (fun i => decide (certify (i+2))) = true := by
  decide +kernel

def loss (m a : ℕ) : ℕ :=
  (m^2 + 3*(m-a)^2) * (lo m + 1 - lo (m-a))

def rowOK (m a b c d : ℕ) : Bool :=
  decide (7 * (loss m a + loss m b + loss m c + loss m d) + 1000*m^2 < 7*m^2*lo m)

def testRows (m : ℕ) : Bool :=
  (List.range m).all fun a => (List.range m).all fun b => (List.range m).all fun c =>
    let d := m-(a+b+c)
    decide (m < a+b+c ∨ m ≤ d) || rowOK m a b c d

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem rows_checked : (List.range 11).all (fun i => testRows (i+1)) = true := by
  decide +kernel

open Real

noncomputable def L (j : ℕ) := (j:ℝ) - j * log j + log (j.factorial : ℝ)

theorem log_power_bound {a b r s t : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (h : a^1000 * r^t ≤ b^1000 * s^t) :
    1000 * log (a:ℝ) + t * log r ≤ 1000 * log (b:ℝ) + t * log s :=
  have r' : (a:ℝ)^1000 * (r:ℝ)^t ≤ (b:ℝ)^1000 * (s:ℝ)^t := by exact_mod_cast h
  have v := log_le_log (by positivity) r'
  by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, log_pow] at v
    exact_mod_cast v

theorem log_e_bounds :
    log 27182818 - log 10000000 ≤ 1 ∧ 1 ≤ log 27182819 - log 10000000 :=
  have h₁ : (27182818:ℝ) / 10000000 ≤ exp 1 := le_trans (by norm_num) exp_one_gt_d9.le
  have h₂ : exp 1 ≤ (27182819:ℝ) / 10000000 := le_trans exp_one_lt_d9.le (by norm_num)
  have h₃ := log_le_log (by positivity) h₁
  have h₄ := log_le_log (exp_pos 1) h₂
  by simpa only [log_div (by norm_num : (27182818:ℝ) ≠ 0) (by norm_num : (10000000:ℝ) ≠ 0),
    log_div (by norm_num : (27182819:ℝ) ≠ 0) (by norm_num : (10000000:ℝ) ≠ 0), log_exp] using And.intro h₃ h₄

set_option exponentiation.threshold 1000 in
theorem convert_bounds {j : ℕ} (hj : 0 < j) (h : certify j) :
    (lo j : ℝ) ≤ 1000 * L j ∧ 1000 * L j ≤ (lo j : ℝ) + 1 :=
  have ha := Nat.factorial_pos j
  have hb := pow_pos hj j
  let u := 1000*j - lo j
  have hu : (u:ℝ) = 1000*(j:ℝ) - lo j := by
    simp only [u, Nat.cast_sub h.2.1, Nat.cast_mul, Nat.cast_ofNat]
  have ht : ((u-1 : ℕ):ℝ) = (u:ℝ) - 1 := by
    simp only [Nat.cast_sub (show 1 ≤ u from h.1), Nat.cast_one]
  have he := log_power_bound (t := u-1) (r := 27182819) (s := 10000000) ha hb (by decide) (by decide) h.2.2.1
  have hf := log_power_bound (t := u) (r := 10000000) (s := 27182818) hb ha (by decide) (by decide) h.2.2.2
  have hx := mul_le_mul_of_nonneg_left log_e_bounds.1 (Nat.cast_nonneg (α:=ℝ) u)
  have hy := mul_le_mul_of_nonneg_left log_e_bounds.2 (Nat.cast_nonneg (α:=ℝ) (u-1))
  by
    simp only [Nat.cast_pow, log_pow, Nat.cast_ofNat, ht, hu, L] at he hf hx hy ⊢
    exact ⟨by linarith only [hf, hx], by linarith only [he, hy]⟩

theorem L_bounds {j : ℕ} (hj : j ≤ 11) :
    (lo j : ℝ) ≤ 1000 * L j ∧ 1000 * L j ≤ (lo j : ℝ) + 1 :=
  match j with
  | 0 => by norm_num [L, lo]
  | 1 => by norm_num [L, lo]
  | i+2 => convert_bounds (Nat.succ_pos _) (of_decide_eq_true
      (List.all_eq_true.mp integer_bounds i (List.mem_range.mpr (by omega))))

theorem checked_row {m a b c d : ℕ} (hm : 0 < m) (hu : m ≤ 11)
    (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) (hs : a+b+c+d=m) :
    7 * (loss m a + loss m b + loss m c + loss m d) + 1000*m^2 < 7*m^2*lo m :=
  have hm' : testRows m = true :=
    (Nat.sub_add_cancel hm) ▸
      List.all_eq_true.mp rows_checked (m-1) (List.mem_range.mpr (by omega))
  have cut {n x : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) (h' : x < n) :=
    List.all_eq_true.mp h _ (List.mem_range.mpr h')
  have ht := cut (cut (cut hm' ha) hb) hc
  have e : m - (a+b+c) = d := by omega
  have e' : ¬(m < a+b+c ∨ m ≤ d) := by omega
  by simpa [e, e', rowOK] using ht

noncomputable def gridTerm (m a : ℕ) : ℝ :=
  (1+3*(1-(a:ℝ)/m)^2) * (L m - L (m-a))

theorem gridTerm_bound {m a : ℕ} (hu : m ≤ 11) (ha : a < m) :
    1000*(m:ℝ)^2*gridTerm m a ≤ loss m a :=
  have hpos : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_le a |>.trans_lt ha)
  have h₁ := (L_bounds hu).2
  have h₂ := (L_bounds (le_trans (Nat.sub_le m a) hu)).1
  have h₃ : (lo m : ℝ) + 1 ≤ (↑(lo m + 1 - lo (m-a) : ℕ) : ℝ) + lo (m-a) :=
    by exact_mod_cast (show lo m+1 ≤ lo m+1-lo (m-a) + lo (m-a) by omega)
  have hw : 0 ≤ (m:ℝ)^2+3*((m:ℝ)-a)^2 := by positivity
  have he : (m:ℝ)^2*(1+3*(1-(a:ℝ)/m)^2) = (m:ℝ)^2+3*((m:ℝ)-a)^2 := by
    field_simp
  calc
    _ = ((m:ℝ)^2+3*((m:ℝ)-a)^2) * (1000*(L m - L (m-a))) := by
      rw [← he, gridTerm]
      ring
    _ ≤ _ := by
      simp only [loss, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub ha.le]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃]) hw

/-- The strict 1/7 gap on the full grid, including every permutation of each row. -/
theorem grid {m : ℕ} (hm : 0 < m) (hu : m ≤ 11)
    (a : Fin 4 → ℕ) (ha : ∀ i, a i < m) (hs : ∑ i, a i = m) :
    ∑ i, gridTerm m (a i) < L m - 1 / 7 :=
  have hs' : a 0 + a 1 + a 2 + a 3 = m := by simpa only [Fin.sum_univ_four] using hs
  have dec := checked_row hm hu (ha 0) (ha 1) (ha 2) (ha 3) hs'
  have exactRow :
      7 * ((loss m (a 0) : ℝ) + loss m (a 1) + loss m (a 2) + loss m (a 3)) +
        1000*(m:ℝ)^2 < 7*(m:ℝ)^2 * lo m := by exact_mod_cast dec
  have low := mul_le_mul_of_nonneg_left (L_bounds hu).1 (sq_nonneg (m:ℝ))
  have h₀ := gridTerm_bound hu (ha 0)
  have h₁ := gridTerm_bound hu (ha 1)
  have h₂ := gridTerm_bound hu (ha 2)
  have h₃ := gridTerm_bound hu (ha 3)
  lt_of_mul_lt_mul_left (a := (m:ℝ)^2) (by
    rw [Fin.sum_univ_four]
    linarith only [exactRow,low,h₀,h₁,h₂,h₃]) (sq_nonneg _)

end OrderFour
