module

public import SimplexRows

@[expose] public section

/-! The full row estimate above the finite range. Pure rows and the
nonpure truncated simplex are handled separately. -/
noncomputable section
namespace Margin.Board
open Finset Real Poisson OrderFour
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n : ℕ} {w : Fin 4 → ℕ}

def ratio (n b : ℕ) := (b:ℝ)/n

def rate (m n b : ℕ) := (1+(↑(3:ℕ):ℝ)*(1-ratio n b)^2)*cost m n b

def S (m n : ℕ) (w : Fin 4 → ℕ) := log (g m n) + ∑ j, rate m n (w j)

theorem S_pure (hm : 0 < m) (hn : m < n) (hw : ∑ i, w i = n) {j : Fin 4} (hj : w j=n) :
    S m n w = 0 := by
  have ho (i : Fin 4) (_ : i ∈ univ) (hi : i ≠ j) : rate m n (w i) = 0 := by
    have ht := (sum_erase_add univ w (mem_univ j)).trans hw
    have hv := single_le_sum (f:=w) (fun t _ => Nat.zero_le _) (mem_erase.mpr ⟨hi,mem_univ _⟩)
    simp [rate,show w i=0 by omega,cost_zero hm hn]
  rw [S,sum_eq_single j ho (by simp),hj]
  simp [rate,ratio,div_self (Nat.cast_ne_zero (R:=ℝ) |>.mpr (hm.trans hn).ne')]

theorem S_large (hm : 0 < m) (hu : m ≤ 11) (h8 : 8*m ≤ n) (hw : ∑ i, w i = n)
    (hh : ∀ i, w i < n) : S m n w < 0 := by
  have hn : m < n := by omega
  have hp := p_pos hm hn
  have hv : 0 < (n:ℝ) := Nat.cast_pos.mpr (hm.trans hn)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht : p m n ≤ 1/8 := (div_le_iff₀ hv).mpr (by
    have : 8*(m:ℝ) ≤ n := by exact_mod_cast h8
    linarith)
  let z (i : Fin 4) := p m n * w i
  have he : ∑ i, z i = m := by
    unfold z
    rw [← mul_sum,← Nat.cast_sum,hw,p_total hn]
  have hz (i : Fin 4) : z i ∈ Set.Icc 0 ((m:ℝ)-p m n) := by
    have h₁ : (w i:ℝ)+1 ≤ n := by exact_mod_cast hh i
    have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
    rw [p_total hn] at h₂
    exact ⟨mul_nonneg hp.le (Nat.cast_nonneg _),by unfold z; linarith⟩
  have h := simplex hm hu hp ht (pq hn) hz he
  have hr (i : Fin 4) : rate m n (w i) ≤ G m (z i) := by
    have hq : z i/m = ratio n (w i) := by
      unfold z p ratio
      field_simp
    rw [G,hq,rate]
    exact mul_le_mul_of_nonneg_left (cost_le_P hm hn (hh i).le) (by positivity)
  rw [S]
  linarith only [sum_le_sum (s:=univ) (fun i _ => hr i),log_g_upper hm hn,h]

end Margin.Board
