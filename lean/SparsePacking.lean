module

public import BreakingLoops

@[expose] public section

/-! A maximal separated set of exchanges covers all the defects.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S : Type} [DecidableEq E] [DecidableEq S]
variable {p : Wiring E S} {n L : ℕ} {i : Port E S} {U V : Finset (Port E S)}
variable {x y : S} {w : Word E}

open scoped Classical

omit [DecidableEq E] [DecidableEq S] in
theorem return_radius (h : rad p n x y ≤ n) : rad p n y x ≤ n := by
  obtain ⟨v,hv,he⟩ := word_min (h.trans (Nat.le_succ _))
  exact (by_word (w:=undo v) (by rw [← he];exact (retreat _ _ _).1)).trans
    ((undo_length _).trans_le (hv.trans_le h))

theorem grow (hs : sparse p n U) (h : ∀ j ∈ U, ¬rad p n j.2 i.2 ≤ n) :
    sparse p n (insert i U) := by
  intro j hj k hk he
  rcases mem_insert.mp hj with rfl|hj₁ <;> rcases mem_insert.mp hk with rfl|hk₁
  · rfl
  · exact (h k hk₁ (return_radius he)).elim
  · exact (h j hj₁ he).elim
  exact hs j hj₁ k hk₁ he

variable [Fintype E] [Fintype S]

def ballSet (p : Wiring E S) (n : ℕ) (i : Port E S) :=
  (words E n).image (follow p i.2)

theorem maximal_set (p : Wiring E S) (L n : ℕ) :
    ∃ U, sparse p n U ∧ (∀ i ∈ U, available p L i) ∧
      ∀ x, Loose p L x → x ∈ U.biUnion (ballSet p n) := by
  let keep (U : Finset (Port E S)) := sparse p n U ∧ ∀ i ∈ U, available p L i
  have h : ∅ ∈ univ.filter keep :=
    mem_filter.mpr ⟨mem_univ _,by simp [keep,sparse]⟩
  obtain ⟨U,hU,hm⟩ := exists_max_image _ card ⟨_,h⟩
  obtain ⟨hs,ha⟩ := (mem_filter.mp hU).2
  refine ⟨U,hs,ha,?_⟩
  intro x hx
  obtain ⟨e,v,hv,he⟩ := hx
  have hi : available p L (e,x) := ⟨v,short.mpr hv,he⟩
  by_contra hn
  have he' (i : Port E S) (h : i ∈ U) : ¬rad p n i.2 x ≤ n := by
    intro ht
    obtain ⟨u,hu,he⟩ := word_min (ht.trans (Nat.le_succ _))
    exact hn (mem_biUnion.mpr ⟨i,h,mem_image.mpr ⟨u,short.mpr (hu.trans_le ht),he⟩⟩)
  have hm' := hm (insert (e,x) U) (mem_filter.mpr ⟨mem_univ _,grow hs he',
    by simp only [forall_mem_insert]; exact ⟨hi,ha⟩⟩)
  have hx' : (e,x) ∉ U := fun hh => he' _ hh (by simp [source])
  rw [card_insert_of_notMem hx'] at hm'
  omega

omit [Fintype S] [DecidableEq S] in
theorem cost_factor (E : Type) [Fintype E] [DecidableEq E] (L : ℕ) : 0 ≤ sizeBound E L := by
  unfold sizeBound; positivity

theorem packing (hU : ∀ x, Loose p L x → x ∈ U.biUnion (ballSet p n)) :
    flaw p L ≤ (U.card/(Fintype.card S:ℝ)) * ((words E n).card * sizeBound E L) := by
  let V := U.biUnion (ballSet p n)
  have hv : V.card ≤ U.card * (words E n).card :=
    card_biUnion_le.trans ((sum_le_sum (fun i _ =>
      show (ballSet p n i).card ≤ (words E n).card from card_image_le)).trans_eq (by simp))
  have he : ∑ x ∈ V, faults p L x = ∑ x, faults p L x := by
    refine sum_subset (subset_univ _) ?_
    intro x _ hx
    exact sum_eq_zero fun e _ => sum_eq_zero fun w hw => ite_eq_right fun h =>
      hx (hU x ⟨e,w,short.mp hw,h⟩)
  have hh : (∑ x, faults p L x) ≤ ((U.card:ℝ)*(words E n).card) * sizeBound E L := by
    rw [← he]
    exact (sum_le_sum fun x _ => small p L x).trans (by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (cost_factor E L)
      exact_mod_cast hv)
  refine (div_le_div_of_nonneg_right hh (Nat.cast_nonneg (Fintype.card S))).trans_eq ?_
  ring

end Margin.Channel.Panel
