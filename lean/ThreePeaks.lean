module

public import ThreeChoice

@[expose] public section

/-! Comparison of the reserved mass to the common three-edge charge.
All estimates retain the finite population correction. -/
noncomputable section
namespace Margin.Three
open Finset Cross Sample Board Sparse
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n t : ℕ} {B : Table 3} {e : Edge} {F C G : Finset Edge}
open Real
variable {b i : ℕ}

def cap (n t : ℕ) := 1-(t:ℝ)/n

def limit (n t : ℕ) := cap n t ^ ((3:ℝ)/2)

theorem cap_anti (n : ℕ) : Antitone (cap n) := fun _ _ ht =>
  sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg n)) _

theorem cap_pos (ht : t < n) : 0 < cap n t :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr (Nat.zero_le t |>.trans_lt ht))).mpr
    (Nat.cast_lt.mpr ht))

theorem cap_third (hn : 0 < n) (ht : 3*t ≤ n) : 2/3 ≤ cap n t := by
  have h : (t:ℝ)/n ≤ 1/3 := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    (by linarith only [show 3*(t:ℝ) ≤ n by exact_mod_cast ht])
  rw [cap]
  linarith only [h]

theorem via_sq {z : ℝ} (hp : 0 < cap n t) (hh : z^2 ≤ cap n t^3) :
    z ≤ limit n t := by
  refine le_of_pow_le_pow_left₀ (n:=2) (by decide) (by unfold limit; positivity) ?_
  rw [limit,← rpow_mul_natCast hp.le]
  norm_num
  exact hh

theorem floor (hn : 0 < n) (ht : 3*t ≤ n) : 25/46 ≤ limit n t :=
  have hh := cap_third hn ht
  via_sq (by linarith) (le_trans (b:=((2:ℝ)/3)^3) (by norm_num) (by gcongr))

theorem ratio_cube (hn : 5 ≤ n) (ht : 3*t < n) :
    (n:ℝ)/(2*(n-1:ℝ)) ≤ limit n t := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 0 < (n:ℝ) := by linarith
  have ht' : 3*(t:ℝ)+1 ≤ n := by exact_mod_cast ht
  have hu : (2*n+1:ℝ)/(3*n) ≤ cap n t := by
    rw [cap]
    field_simp
    linarith only [ht']
  have hp : 0 < (n:ℝ)-1 := by linarith
  refine via_sq (cap_pos (by omega : t < n))
    (le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 3))
  field_simp
  have h₀ : 0 < 5*(n:ℝ)^2-16*n-40 := by nlinarith
  linarith only [mul_nonneg (pow_nonneg hv.le 3) h₀.le, sq_nonneg (n:ℝ),hv]

theorem two (hn : 6 ≤ n) (ht : 3*t ≤ n) (hb : 2*b ≤ n)
    (he : 3*t=n → b=t) (hp : 0 < i) : hyper n 2 b i ≤ limit n t := by
  have hh : 1 < n := by omega
  by_cases hi : i ≤ 2
  · interval_cases i
    · rcases ht.eq_or_lt with ht|ht
      · have hb' := he ht
        have h₁ : 3*(b:ℝ) = n := by exact_mod_cast (show 3*b=n by omega)
        have h₂ : 6 ≤ (n:ℝ) := by exact_mod_cast hn
        have hv : 0 < (n:ℝ) := by linarith
        have h₃ : 0 < (n:ℝ)-1 := by linarith
        refine le_trans ?_ (floor (by omega : 0 < n) ht.le)
        rw [Atom.mass_one hh (by omega),show (b:ℝ)=(n:ℝ)/3 by linarith]
        field_simp
        linarith
      exact (Atom.mass_one_le hh (by omega)).trans (ratio_cube (by omega) ht)
    exact (Atom.mass_two_le hh hb).trans (le_trans (by norm_num) (floor (by omega) ht))
  rw [hyper,ite_eq_right hi]
  exact le_trans (by norm_num) (floor (by omega) ht)

theorem atom_bound (hm : 2 ≤ m) (hm' : 2*m ≤ n) (ht : 2 ≤ t) (ht' : 3*t ≤ n)
    (hb : t ≤ b) (hb' : 2*b ≤ n) (he : 3*t=n → b=t) (h6 : n=6 → m≠3)
    (hi : i ≤ m) : hyper n m b i ≤ limit n t := by
  have hn : 6 ≤ n := by omega
  rcases Nat.eq_zero_or_pos i with hp|hp
  · subst i
    have h₀ := Atom.h_zero (show b ≤ n by omega) (show m ≤ n by omega) (by omega)
    have h₁ := cap_pos (show b < n by omega)
    have h₂ : cap n b ≤ 1 := sub_le_self _ (by positivity)
    have h₃ : (3:ℝ)/2 ≤ m := by linarith only [show (2:ℝ) ≤ m by exact_mod_cast hm]
    refine h₀.trans (le_trans ?_ (rpow_le_rpow h₁.le (cap_anti n hb) (by norm_num : 0 ≤ (3:ℝ)/2)))
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge h₁ h₂ h₃
  rcases hm.eq_or_lt with h|h
  · subst m
    exact two hn ht' hb' he hp
  have hn' : 7 ≤ n := by omega
  by_cases hh : b=2
  · subst b
    rw [Atom.transpose (by omega) (by omega)]
    exact two hn ht' hm' (by omega) hp
  exact (Atom.peak hn' h (by omega) hm' hb' hp hi).trans (floor (by omega) ht')

theorem free_edge (hm : 0 < m) (hn : m < n) (hc : b ≤ 1) : cost m n b = 0 := by
  interval_cases b
  · exact cost_zero hm hn
  exact cost_one hm hn

theorem strict_gain (h : Input m n B) (hc : Cut n B F t) (ht : 0 < t) :
    limit n t < gain (cost m n) B F := by
  have hn := hc.third
  have hp := cap_pos (show t < n by omega)
  rw [limit,rpow_def_of_pos hp,gain,← exp_sum,exp_lt_exp]
  have hs (f) (hf : f ∈ F) : log (cap n t)/2 ≤ -cost m n (val B f) := by
    have hl := hc.le f hf
    have hh := log_le_log hp (cap_anti n hl)
    change log (cap n t) ≤ log (1-(val B f:ℝ)/n) at hh
    linarith only [hh,cost_le h.pos h.lt (show val B f < n by omega)]
  obtain ⟨f,hf,he⟩ := hc.max
  have he' : log (cap n t)/2 < -cost m n (val B f) := by
    rw [he,cap]
    linarith only [cost_lt h.pos h.lt ht (show t < n by omega)]
  have hh := sum_lt_sum hs ⟨f,hf,he'⟩
  rw [sum_const,hc.card,nsmul_eq_mul,Nat.cast_ofNat] at hh
  convert hh using 1
  · ring
  rfl

theorem cost_one_row (hn : 1 < n) (hp : 0 < b) (hb : b < n) :
    cost 1 n b = cap n b * log (cap n b) - (b:ℝ)/n * (n-1:ℝ)*log (q 1 n) := by
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : 0 < (n:ℝ)-b := sub_pos.mpr (Nat.cast_lt.mpr hb)
  have hx : p 1 n * (↑(n-b:ℕ):ℝ) = cap n b := by
    rw [p,Nat.cast_one,Nat.cast_sub hb.le,cap]
    field_simp
  have ht : part 1 n (n-b) = 0 := by
    rw [part,hx,Nat.floor_eq_iff (cap_pos hb).le]
    rw [Nat.cast_zero,zero_add]
    exact ⟨(cap_pos hb).le,sub_lt_self _ (by positivity)⟩
  have hs : log (cap n b) = log ((n:ℝ)-b) - log n := by
    rw [cap,← log_div hn'.ne' hv.ne',sub_div,div_self hv.ne']
  rw [cost,F,ht,hx,Board.slope_eq (Nat.sub_pos_of_lt hb),log_g (by decide) hn,score,score]
  simp only [Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,
    Nat.cast_sub hb.le,sub_zero,zero_add,log_one,zero_mul,add_zero,p,one_div,log_inv]
  rw [hs,cap]
  field_simp
  ring

theorem one_cost_lt (hn : 1 < n) (hp : 0 < b) (hb : 3*b ≤ n) :
    log (cap n b)/3 < -cost 1 n b := by
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : (1:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (b:ℝ)/n := by positivity
  have hq := one_sub_inv_le_log_of_pos (q_pos hn)
  have he : ((n:ℝ)-1)*(1-(q 1 n)⁻¹) = -1 := by
    rw [q,Nat.cast_sub hn.le,Nat.cast_one,inv_div]
    have ha := sub_pos.mpr hr
    field_simp
    ring
  have ht : -1 ≤ ((n:ℝ)-1)*log (q 1 n) :=
    he.symm.trans_le (mul_le_mul_of_nonneg_left hq (by linarith))
  have h₀ := cap_third (by omega : 0 < n) hb
  have h₁ : cap n b < 1 := sub_lt_self _ hx
  have h₂ := log_lt_sub_one_of_pos (cap_pos (by omega : b < n)) h₁.ne
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₀) (log_nonpos (cap_pos (by omega)).le h₁.le)
  rw [cost_one_row hn hp (by omega)]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left ht hx.le,show cap n b=1-(b:ℝ)/n from rfl]

theorem one_gain (h : Input 1 n B) (hc : Cut n B F t) (ht : 0 < t) :
    cap n t < gain (cost 1 n) B F := by
  have hn := hc.third
  have hp := cap_pos (show t < n by omega)
  rw [gain,← exp_sum,← log_lt_iff_lt_exp hp]
  have hs (f) (hf : f ∈ F) : log (cap n t)/3 ≤ -cost 1 n (val B f) := by
    have hb := hc.le f hf
    rcases Nat.eq_zero_or_pos (val B f) with he|he
    · rw [he,cost_zero h.pos h.lt,neg_zero]
      exact div_nonpos_of_nonpos_of_nonneg (log_nonpos hp.le (sub_le_self _ (by positivity)))
        (by norm_num)
    exact (div_le_div_of_nonneg_right (log_le_log hp (cap_anti n hb)) (by norm_num)).trans
      (one_cost_lt h.lt he (by omega)).le
  obtain ⟨f,hf,he⟩ := hc.max
  have he' : log (cap n t)/3 < -cost 1 n (val B f) := by
    rw [he]
    exact one_cost_lt h.lt ht hn
  have hh := sum_lt_sum hs ⟨f,hf,he'⟩
  rw [sum_const,hc.card,nsmul_eq_mul,Nat.cast_ofNat] at hh
  convert hh using 1
  · ring
  rfl

theorem tiny (h : Input m n B) (hc : Cut n B F t) (ht : t ≤ 1) :
    gain (cost m n) B F = 1 :=
  prod_eq_one (fun f hf => by erw [free_edge h.pos h.lt ((hc.le f hf).trans ht),neg_zero,exp_zero])

end Margin.Three
