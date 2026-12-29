module

public import FiniteWeights
public import OrbitSplits
public import UpperSums

@[expose] public section

/-! Completion of the exceptional part of the order-four calculation. -/
noncomputable section
namespace Margin.Orbit
open Finset Cross Board
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n d u v : ℕ} {B : Table 4}

theorem exceptional (h : Input m n B) (hc : (n,m,d,u,v) ∈ OrderFour.exceptional)
    (hd : ∀ i j, d ∣ B i j) (hB : ¬ ∃ p, B = scaled p n) : 1 < Z m n B := by
  have hm := h.lt.le
  have hn := h.pos.trans h.lt
  have hb := h.marg
  refine (target_gt n).trans_le ?_
  simp [OrderFour.exceptional] at hc
  rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact sound cover2 rfl (by decide) sufficient4 hm hn hb hd hB
  · exact sound cover3 rfl (by decide) sufficient6 hm hn hb hd hB
  · exact sound cover3 rfl (by decide) sufficient9 hm hn hb hd hB
  · exact sound cover4 rfl (by decide) sufficient8 hm hn hb hd hB
  · exact sound cover4 rfl (by decide) sufficient12 hm hn hb hd hB
  exact sound cover5 rfl (by decide) sufficient10 hm hn hb hd hB

theorem row_lt {k : ℕ} {D : Table k} {r j : Fin k} (hb : hasMargins n D)
    (hp : 0 < D r j) (hl : D r j < n) : ∀ t, D r t < n := by
  intro t
  by_cases ht : t=j
  · rwa [ht]
  have he := (sum_erase_add univ (D r) (mem_univ j)).trans (hb.1 r)
  have hs := single_le_sum (s:=univ.erase j) (f:=D r)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ht,mem_univ _⟩)
  omega

/-- All order-four inputs in the small-margin range. -/
theorem alternative (h : Input m n B) (h₂ : 2*m ≤ n) (hu : m ≤ 11)
    (hB : ¬ ∃ p, B = scaled p n) : (∑ i, S m n (B i) < 0) ∨ 1 < Z m n B := by
  obtain ⟨e,hp,hl⟩ := mixed (h.pos.trans h.lt) h.marg hB
  rcases LogBox.reduce h ⟨e.1,row_lt h.marg hp hl⟩ h₂ hu with ht|⟨d,u,v,hc,hd⟩
  · exact Or.inl ht
  exact Or.inr (exceptional h hc hd hB)

/-- The six exact minima in Table 2, taken over the divisible
matrices whose normalized sum exceeds one. -/
theorem strict_minima :
    IsLeast (domain 2 4 2) 3 ∧
    IsLeast (domain 3 6 2) 3 ∧
    IsLeast (domain 3 9 3) (1911/500) ∧
    IsLeast (domain 4 8 2) 3 ∧
    IsLeast (domain 4 12 3) 4 ∧
    IsLeast (domain 5 10 2) 3 := by
  have h4 := least_of_list cover2 rfl (by decide) sufficient4
    (by decide) (by decide) witness4
  have h6 := least_of_list cover3 rfl (by decide) sufficient6
    (by decide) (by decide) witness6
  have h9 := least_of_list cover3 rfl (by decide) sufficient9
    (by decide) (by decide) witness9
  have h8 := least_of_list cover4 rfl (by decide) sufficient8
    (by decide) (by decide) witness8
  have h12 := least_of_list cover4 rfl (by decide) sufficient12
    (by decide) (by decide) witness12
  have h10 := least_of_list cover5 rfl (by decide) sufficient10
    (by decide) (by decide) witness10
  norm_num [target] at h4 h6 h9 h8 h12 h10
  exact ⟨h4,h6,h9,h8,h12,h10⟩

end Margin.Orbit
