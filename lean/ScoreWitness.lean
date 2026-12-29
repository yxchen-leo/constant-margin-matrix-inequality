module

public import FiniteWeights

@[expose] public section

/-! Sharp rounding of the two exceptional row bounds. The signed difference is formed before bounding log 2. -/
noncomputable section
namespace Margin.LogBox
open Finset Real Board
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n b d u v : ℕ} {w : Fin 4 → ℕ}

def underAdjust (m n b : ℕ) :=
  let d := n-b
  let j := m*d/n
  let r := m*d%n
  (n-r)*lo d j+r*lo d (j+1)

def startP (m n : ℕ) := (lo n m+lowSum m n)*n^3
def startM (n : ℕ) := (n*lg n+2*n)*n^3

def addP (m n b : ℕ) :=
  (n^2+3*(n-b)^2)*(underAdjust m n b + b*(n*lg n))
def addM (m n b : ℕ) :=
  (n^2+3*(n-b)^2)*(n*hi n m + b*(lowSum m n+2*n))

def scoreP (m n : ℕ) (w : Fin 4 → ℕ) := startP m n + ∑ i, addP m n (w i)
def scoreM (m n : ℕ) (w : Fin 4 → ℕ) := startM n + ∑ i, addM m n (w i)

theorem le_blend (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) (hb : b < n) :
    underAdjust m n b * unit ≤ blend m n (n-b) := by
  have hd := Nat.sub_pos_of_lt hb
  have hj := part_lt hm hn hd
  rw [(part_eq hm hn _).1] at hj
  have hv := (Nat.sub_le n b).trans hu
  unfold blend underAdjust
  push_cast
  simp only [add_mul,mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (choose_bound hv hj.le).1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (choose_bound hv hj).1 (Nat.cast_nonneg _))

theorem le_base (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) :
    ((startP m n:ℝ) - startM n)*unit ≤ (n:ℝ)^3 * log (g m n) := by
  rw [startP,startM,g_entropy hm hn]
  push_cast
  have h := (choose_bound hu hn.le).1
  have he := (entropy_bounds hm hn hu).1
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h he) (pow_nonneg (Nat.cast_nonneg n) 3)]

theorem le_rate (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) (hb : b < n) :
    ((addP m n b:ℝ)-addM m n b)*unit ≤ (n:ℝ)^3*rate m n b := by
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (hm.trans hn)
  have h₁ := mul_le_mul_of_nonneg_left (choose_bound hu hn.le).2 (Nat.cast_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_left (entropy_bounds hm hn hu).2 (Nat.cast_nonneg b)
  have h₃ := sub_le_sub (sub_le_sub (le_blend hm hn hu hb) h₁) h₂
  rw [← cost_blend hm hn hb.le] at h₃
  rw [show (n:ℝ)^3*rate m n b =
    ((n:ℝ)^2+3*(↑(n-b:ℕ):ℝ)^2)*(n*cost m n b) by
      rw [rate,Board.ratio,Nat.cast_sub hb.le,Nat.cast_ofNat]
      field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (by positivity))
  rw [addP,addM]
  push_cast
  exact (by ring : _ = _).le

theorem lower_score (hm : 0 < m) (hn : m < n) (hu : n ≤ 87)
    (hh : ∀ i, w i < n) :
    ((scoreP m n w:ℝ) - scoreM m n w)*(log 2*10000000000) ≤
      1000000 * S m n w * (10000*D*(n:ℝ)^3) := by
  have h : ((scoreP m n w:ℝ)-scoreM m n w)*unit ≤ (n:ℝ)^3 * S m n w := by
    have he := sum_le_sum (s:=univ) (fun i _ => le_rate hm hn hu (hh i))
    rw [← mul_sum,← sum_mul,sum_sub_distrib] at he
    rw [S,scoreP,scoreM,Nat.cast_add,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
    linarith only [he,le_base hm hn hu]
  rw [unit,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr d_pos)] at h
  linarith only [h]

def reach (m n u v : ℕ) (w : Fin 4 → ℕ) :=
  ∀ t ∈ [6931471803,6931471808],
    u*(10000*D*n^3) + t*scoreM m n w < v*(10000*D*n^3) + t*scoreP m n w

theorem close_score (hm : 0 < m) (hn : m < n) (hu : n ≤ 87)
    (hh : ∀ i, w i < n) (h : reach m n u v w) :
    (u:ℝ)-v < 1000000*S m n w := by
  have hp := hm.trans hn
  have hd := d_pos
  have hs := lower_score hm hn hu hh
  have hl := Nat.cast_lt (α:=ℝ) |>.mpr (h 6931471803 (by simp))
  have ht := Nat.cast_lt (α:=ℝ) |>.mpr (h 6931471808 (by simp))
  push_cast at hl ht
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 10000*D*(n:ℝ)^3 by positivity)
  rcases le_total (scoreM m n w:ℝ) (scoreP m n w:ℝ) with he|he
  · have h' := mul_le_mul_of_nonneg_left log_two_gt_d9.le (sub_nonneg.mpr he)
    linarith only [hs,hl,h']
  have h' := mul_le_mul_of_nonneg_left log_two_lt_d9.le (sub_nonneg.mpr he)
  linarith only [hs,ht,h']

def witnesses (m n d u v : ℕ) (w z : Fin 4 → ℕ) : Prop :=
  (∑ i, w i = n) ∧ (∀ i, w i < n) ∧ reach m n u 1 w ∧
    (∑ i, z i = n) ∧ (∀ i, z i < n) ∧ (∃ i, ¬ d ∣ z i) ∧ reach m n 0 (v+1) z

theorem examples (h : (n,m,d,u,v) ∈ OrderFour.exceptional) :
    0 < m ∧ m < n ∧ n ≤ 87 ∧ rows m n d u v = true ∧
    ∃ w z, witnesses m n d u v w z := by
  simp [OrderFour.exceptional] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨by decide,by decide,by decide,six.1,![0,0,2,2],![0,1,1,2],
      by unfold witnesses reach; decide +kernel⟩
  · exact ⟨by decide,by decide,by decide,six.2.1,![0,2,2,2],![1,1,2,2],
      by unfold witnesses reach; decide +kernel⟩
  · exact ⟨by decide,by decide,by decide,six.2.2.1,![0,3,3,3],![1,2,3,3],
      by unfold witnesses reach; decide +kernel⟩
  · exact ⟨by decide,by decide,by decide,six.2.2.2.1,![2,2,2,2],![1,2,2,3],
      by unfold witnesses reach; decide +kernel⟩
  · exact ⟨by decide,by decide,by decide,six.2.2.2.2.1,![3,3,3,3],![2,3,3,4],
      by unfold witnesses reach; decide +kernel⟩
  exact ⟨by decide,by decide,by decide,six.2.2.2.2.2,![2,2,2,4],![2,2,3,3],
    by unfold witnesses reach; decide +kernel⟩

theorem rounded_scores (h : (n,m,d,u,v) ∈ OrderFour.exceptional) :
    (∀ w : Fin 4 → ℕ, ∑ i, w i = n → (∀ i, w i < n) →
      1000000*S m n w ≤ (u:ℝ) ∧ (∀ i, ¬d ∣ w i → 1000000*S m n w ≤ -(v:ℝ))) ∧
    (∃ w : Fin 4 → ℕ, (∑ i, w i = n) ∧ (∀ i, w i < n) ∧
      (u:ℝ)-1 < 1000000*S m n w) ∧
    (∃ z : Fin 4 → ℕ, (∑ i, z i = n) ∧ (∀ i, z i < n) ∧
      (∃ i, ¬ d ∣ z i) ∧ -(v:ℝ)-1 < 1000000*S m n z) := by
  obtain ⟨hm,hn,hu,hr,w,z,hw₁,hw₂,hw,hz₁,hz₂,hz₃,hz⟩ := examples h
  refine ⟨fun _ => S_six hm hn hu hr, ⟨w,hw₁,hw₂,?_⟩,⟨z,hz₁,hz₂,hz₃,?_⟩⟩
  · simpa only [Nat.cast_one] using close_score hm hn hu hw₂ hw
  have hh := close_score hm hn hu hz₂ hz
  push_cast at hh
  linarith only [hh]

end Margin.LogBox
