module

public import DyadicLogs
public import Grid
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! Integer enclosures for the gaps in Table 1, in hundred-millionths. -/
noncomputable section
namespace Margin.LogBox
open Finset Real OrderFour
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m j a : ℕ}

def bottom (j : ℕ) :=
  [0,100000000,130685281,149592260,163287638,174030217,182869439,190379030,
    196907055,202680627,207856162,212545982][j]?.getD 0

def narrow (j : ℕ) :=
  decide (bottom j * (100*D) + j*(lg j+2)*6931471808 ≤ j*(10000000000*D) +
    lf j*6931471803 ∧ j*(10000000000*D) + (lf j+2*j)*6931471808 ≤
    (bottom j+5)*(100*D) + j*lg j*6931471803)

theorem small (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ 11) : narrow j = true :=
  have h : (List.range 10).all (fun j => narrow (j+2)) = true := by decide +kernel
  by simpa only [Nat.sub_add_cancel hj] using
    List.all_eq_true.mp h (j-2) (List.mem_range.mpr (by omega))

theorem scales {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*unit ≤ t ∧ t ≤ b*unit) :
    a*6931471803 ≤ t * (10000000000*D) ∧ t * (10000000000*D) ≤ b*6931471808 := by
  have hu := mul_le_mul_of_nonneg_left log_two_lt_d9.le hb
  have hl := mul_le_mul_of_nonneg_left log_two_gt_d9.le ha
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr d_pos
  rw [unit,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hd,le_div_iff₀ hd] at h
  constructor <;> linarith only [hu,hl,h]

theorem refined (hj : j ≤ 11) :
    bottom j ≤ 100000000 * L j ∧ 100000000 * L j ≤ (bottom j:ℝ)+5 := by
  by_cases h : j ≤ 1
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> norm_num [bottom,L]
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true (small j (by omega) hj)
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr h₁
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr h₂
  push_cast at h₃ h₄
  have hr := scales (by positivity) (by positivity) (lf_bound (n:=j) (by omega))
  have hs := scales (by positivity) (by positivity) (lg_bound (n:=j) (by omega) (by omega))
  have hm := mul_le_mul_of_nonneg_left hs.1 (Nat.cast_nonneg j)
  have hn := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg j)
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr d_pos
  unfold L
  constructor <;> apply le_of_mul_le_mul_right _ (show (0:ℝ)<100*D by positivity) <;>
    linarith only [hr,hm,hn,h₃,h₄]

def width (m a : ℕ) := m^2 + 3*(m-a)^2

def gridPositive (m a : ℕ) := width m a * (bottom m + 5)
def gridNegative (m a : ℕ) := width m a * bottom (m-a)
def gridPositive' (m a : ℕ) := width m a * bottom m
def gridNegative' (m a : ℕ) := width m a * (bottom (m-a)+5)

theorem scaled_term (hm : m ≤ 11) (ha : a < m) :
    (gridPositive' m a:ℝ)-gridNegative' m a ≤
      100000000*(m:ℝ)^2*gridTerm m a ∧
    100000000*(m:ℝ)^2*gridTerm m a ≤ (gridPositive m a:ℝ)-gridNegative m a := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (m:ℝ)^2 * (1+3*(1-(a:ℝ)/m)^2) = width m a := by
    simp only [width,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub ha.le]
    field_simp
  have hw : (0:ℝ) ≤ width m a := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (refined hm).1 hw
  have h₂ := mul_le_mul_of_nonneg_left (refined hm).2 hw
  have h₃ := mul_le_mul_of_nonneg_left (refined (j:=m-a) (by omega)).1 hw
  have h₄ := mul_le_mul_of_nonneg_left (refined (j:=m-a) (by omega)).2 hw
  rw [gridTerm,← mul_assoc, mul_assoc (100000000:ℝ),he]
  simp only [gridPositive,gridNegative,gridPositive',gridNegative',Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

abbrev Tuple := ℕ × ℕ × ℕ × ℕ

def sumOn {T : Type} [Add T] (f : ℕ → T) (t : Tuple) :=
  f t.1 + f t.2.1 + f t.2.2.1 + f t.2.2.2

def tuples (m : ℕ) := (List.range m).flatMap fun a =>
  (List.range m).flatMap fun b => (List.range m).flatMap fun c =>
    let d := m-(a+b+c)
    if a+b+c ≤ m ∧ d<m then [(a,b,c,d)] else []

def ordered (m : ℕ) := (tuples m).filter fun t =>
  decide (t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2)

def feasible (m : ℕ) (t : Tuple) :=
  t.1 < m ∧ t.2.1 < m ∧ t.2.2.1 < m ∧ t.2.2.2 < m ∧ sumOn id t = m

def gap (m : ℕ) (t : Tuple) := L m - sumOn (gridTerm m) t

theorem tuple_iff {t : Tuple} : t ∈ tuples m ↔ feasible m t := by
  rcases t with ⟨a,b,c,d⟩
  simp only [tuples,List.mem_flatMap,List.mem_range,feasible,sumOn,id_eq]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,h⟩
    split at h <;> simp at h
    omega
  rintro ⟨ha,hb,hc,hd,he⟩
  exact ⟨a,ha,b,hb,c,hc,by simp [show m-(a+b+c) = d by omega,hd,show a+b+c ≤ m by omega]⟩


def good (m g : ℕ) (t : Tuple) :=
  decide (100000*g*m^2 + sumOn (gridPositive m) t ≤ m^2*bottom m + sumOn (gridNegative m) t)

def close (m g : ℕ) (t : Tuple) :=
  decide (m^2*(bottom m+5) + sumOn (gridNegative' m) t <
    100000*(g+1)*m^2 + sumOn (gridPositive' m) t)

def rowCheck (m c g : ℕ) := decide ((ordered m).Nodup ∧ (ordered m).length = c) &&
  (tuples m).all (good m g) && (ordered m).any (close m g)

def gridData := [(2,1,232),(3,2,172),(4,4,160),(5,5,290),(6,8,369),(7,10,422),
  (8,14,460),(9,17,525),(10,22,575),(11,26,615)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem gridChecked : gridData.all (fun r => rowCheck r.1 r.2.1 r.2.2) = true := by
  decide +kernel

variable {t : Tuple} {g c : ℕ}

theorem gap_bounds (hm : m ≤ 11) (h : feasible m t) :
    (m:ℝ)^2*bottom m + sumOn (gridNegative m) t - sumOn (gridPositive m) t ≤
        100000000*(m:ℝ)^2*gap m t ∧
    100000000*(m:ℝ)^2*gap m t ≤
        (m:ℝ)^2*(bottom m+5:ℝ) + sumOn (gridNegative' m) t - sumOn (gridPositive' m) t := by
  have h₁ := scaled_term hm h.1
  have h₂ := scaled_term hm h.2.1
  have h₃ := scaled_term hm h.2.2.1
  have h₄ := scaled_term hm h.2.2.2.1
  have hl := mul_le_mul_of_nonneg_left (refined hm).1 (sq_nonneg (m:ℝ))
  have hu := mul_le_mul_of_nonneg_left (refined hm).2 (sq_nonneg (m:ℝ))
  simp only [gap,sumOn,Nat.cast_add]
  constructor <;> linarith only [hl,hu,h₁,h₂,h₃,h₄]

theorem tight_grid (h : (m,c,g) ∈ gridData) :
    (ordered m).toFinset.card = c ∧
    (∀ t, feasible m t → (g:ℝ) ≤ 1000*gap m t) ∧
    (∃ t ∈ (ordered m).toFinset, 1000*gap m t < (g:ℝ)+1) := by
  have hm : m ≤ 11 := of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : gridData.all (fun r => decide (r.1 ≤ 11)) = true) _ h)
  have e := List.all_eq_true.mp gridChecked (m,c,g) h
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := e
  obtain ⟨hd,he⟩ := h₁
  refine ⟨(List.toFinset_card_of_nodup hd).trans he,?_,?_⟩
  · intro t ht
    have hh := (gap_bounds hm ht).1
    have hu := Nat.cast_le (α:=ℝ) |>.mpr
      (of_decide_eq_true (List.all_eq_true.mp h₂ t (tuple_iff.mpr ht)))
    push_cast at hu
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt ht.1)
    apply le_of_mul_le_mul_left _ (show 0 < 100000*(m:ℝ)^2 by positivity)
    linarith only [hh,hu]
  obtain ⟨t,ht,hc⟩ := List.any_eq_true.mp h₃
  have hf := tuple_iff.mp (List.mem_filter.mp ht).1
  have hh := (gap_bounds hm hf).2
  have hu := Nat.cast_lt (α:=ℝ) |>.mpr (of_decide_eq_true hc)
  push_cast at hu
  refine ⟨t,List.mem_toFinset.mpr ht,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 100000*(m:ℝ)^2 by positivity)
  linarith only [hh,hu]

theorem ordered_iff : t ∈ (ordered m).toFinset ↔
    feasible m t ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 := by
  simp only [List.mem_toFinset, ordered,List.mem_filter,tuple_iff,decide_eq_true_eq]

theorem grid_count : (gridData.map fun r => (ordered r.1).toFinset.card).sum = 109 := by
  have e : gridData.map (fun r => (ordered r.1).toFinset.card) = gridData.map (fun r => r.2.1) :=
    List.map_congr_left fun _ h => (tight_grid h).1
  rw [e]
  decide +kernel

end Margin.LogBox
