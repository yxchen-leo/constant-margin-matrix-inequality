module

public import SparseEdges

@[expose] public section

/-! A fractional lower bound for maximum-weight forests, allowing signed
weights and arbitrary subgraphs. -/
noncomputable section
namespace Margin.Sparse
open Finset Sample
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E V : Type} [DecidableEq E] [DecidableEq V] {x : E → Bool → V}
variable {L S T U : Finset E} {e : E}

def Fractional (x : E → Bool → V) (y : E → ℝ) : Prop :=
  ∀ U : Finset E, U.Nonempty → ∑ e ∈ U, y e ≤ ((nodes x U).card:ℝ)-1

variable {y w : E → ℝ}

theorem rank (hf : Fractional x y) (h : Acyclic x S) (hs : Saturated x S U) :
    ∑ e ∈ U, y e ≤ S.card := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · simp
    obtain ⟨e,he⟩ := hu
    obtain ⟨T,ht,hg,_⟩ := hs e he
    obtain ⟨L,hl,hl',hu⟩ := largest h ht hg
    let A := U.filter (inside x L)
    have ha : A ⊆ U := filter_subset _ _
    have h₁ : ∑ e ∈ A, y e ≤ L.card := by
      rcases A.eq_empty_or_nonempty with h₀|h₀
      · simp [h₀]
      have hh : nodes x A ⊆ nodes x L := by
        intro v hv
        obtain ⟨f,hf',b,rfl⟩ := mem_nodes.mp hv
        exact (mem_filter.mp hf').2 b
      have hle := card_le_card hh
      rw [hl'.2] at hle
      have hv := Nat.cast_le (α:=ℝ) |>.mpr hle
      rw [Nat.cast_add,Nat.cast_one] at hv
      exact (hf A h₀).trans (by linarith only [hv])
    have hr : Saturated x (S \ L) (U \ A) := by
      intro f hfm
      obtain ⟨hu',hn⟩ := mem_sdiff.mp hfm
      obtain ⟨D,hd,hg',hi⟩ := hs f hu'
      refine ⟨D,?_,hg',hi⟩
      intro g hg''
      refine mem_sdiff.mpr ⟨hd hg'',?_⟩
      intro hv
      have he' := hu D hd hg' ⟨x g true,mem_inter.mpr ⟨incident hv _,incident hg'' _⟩⟩
      exact hn (mem_filter.mpr ⟨hu',fun b => nodes_mono he' (hi b)⟩)
    have h₂ := ih _ (sdiff_ssubset hl hl'.1) (down h sdiff_subset) hr
    rw [card_sdiff_of_subset hl,Nat.cast_sub (card_le_card hl)] at h₂
    rw [← sum_sdiff ha]
    linarith only [h₁,h₂]

/-- Subtract the least weight, solve the smaller problem, then extend to
a maximal forest. This is the rank argument without a sorted enumeration. -/
theorem greedy (hx : ∀ e, x e true ≠ x e false) (hf : Fractional x y) (hy : ∀ e, 0 ≤ y e)
    (U : Finset E) (w : E → ℝ) :
    ∃ S ⊆ U, Acyclic x S ∧ ∑ e ∈ U, y e*w e ≤ ∑ e ∈ S, w e := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · refine ⟨∅,Subset.refl _,?_,by simp⟩
      intro T ht hne
      exact (hne.ne_empty (subset_empty.mp ht)).elim
    obtain ⟨e,he,hm⟩ := exists_min_image U w hu
    rcases le_total (w e) 0 with he'|he'
    · obtain ⟨S,hs,h₁,h₂⟩ := ih _ (erase_ssubset he) w
      refine ⟨S,hs.trans (erase_subset _ _),h₁,?_⟩
      rw [← sum_erase_add _ _ he]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hy e) he')).trans h₂
    obtain ⟨T,ht,hg,h₀⟩ := ih _ (erase_ssubset he) (fun f => w f - w e)
    obtain ⟨S,hs,hl,h₁,h₂⟩ := extend hx hg (ht.trans (erase_subset _ _))
    refine ⟨S,hs,h₁,?_⟩
    have h₃ := (sum_le_sum_of_subset_of_nonneg (f:=fun f => w f-w e) hl
      (fun f hh _ => sub_nonneg.mpr (hm f (hs hh))))
    have h₄ := h₀.trans h₃
    rw [sum_erase_eq_sub he,sub_self,mul_zero,sub_zero] at h₄
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul] at h₄
    linarith only [h₄,mul_le_mul_of_nonneg_right (rank hf h₁ h₂) he']

theorem choose (hx : ∀ e, x e true ≠ x e false) (hf : Fractional x y) (hy : ∀ e, 0 ≤ y e)
    (U : Finset E) (w : E → ℝ) :
    ∃ S ⊆ U, Forest x S ∧ ∑ e ∈ U \ S, w e ≤ ∑ e ∈ U, (1-y e)*w e := by
  obtain ⟨S,hs,hg,h⟩ := greedy hx hf hy U w
  refine ⟨S,hs,peel hg,?_⟩
  simp only [sub_mul,one_mul,sum_sub_distrib,sum_sdiff_eq_sub hs]
  exact sub_le_sub_left h _

end Margin.Sparse
