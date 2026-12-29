module

public import Independent

@[expose] public section

/-! Dilation and the conditional doubling implication at fixed order. -/
noncomputable section
namespace Margin.Independent
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n u v t : ℕ} {B : Table k}

def dilate (t : ℕ) (B : Table k) (i j : Fin k) := t * B i j

theorem dilated (t : ℕ) (hb : hasMargins n B) : hasMargins (t*n) (dilate t B) := by
  constructor
  · intro i
    simp only [dilate, ← mul_sum, hb.1]
  intro j
  simp only [dilate, ← mul_sum, hb.2]

theorem eventual (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B) :
    ∃ L : ℕ, 0 < L ∧ ∀ t ≥ L, 1 ≤ Z (t*m) (t*n) (dilate t B) := by
  obtain ⟨L,hL,hr⟩ := onset k
  refine ⟨L,hL,fun t ht => ?_⟩
  have hp := hL.trans_le ht
  have h := Nat.mul_lt_mul_of_pos_left hn hp
  refine (normalized hk (Nat.mul_pos hp hm) h (dilated t hb) (hr.mono ?_ fun i =>
    (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin _)))).1
  rw [← Nat.mul_sub]
  exact le_min (ht.trans (Nat.le_mul_of_pos_right _ hm))
    (ht.trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem from_doubling (hk : 0 < k) (hm : 0 < m) (hn : m < n) (hb : hasMargins n B)
    (step : ∀ j : ℕ,
      Z (2^(j+1)*m) (2^(j+1)*n) (dilate (2^(j+1)) B) ≤
        Z (2^j*m) (2^j*n) (dilate (2^j) B) ^ 2) :
    1 ≤ Z m n B := by
  obtain ⟨L,_,hl⟩ := eventual hk hm hn hb
  have lower := hl _ (@Nat.lt_two_pow_self L).le
  by_contra! h
  have bad (j : ℕ) : Z (2^j*m) (2^j*n) (dilate (2^j) B) < 1 := by
    induction j with
    | zero => simpa [show dilate 1 B = B by ext; simp [dilate]] using h
    | succ j ih =>
      have hm' := Nat.mul_le_mul_left (2^j) hn.le
      exact (step j).trans_lt (pow_lt_one₀ (div_nonneg (W_nonneg hm' (dilated _ hb))
        (ref_pos hm' k).le) ih (by decide))
  exact (bad L).not_ge lower

end Margin.Independent
