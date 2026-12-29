module

public import SparseSwitch

@[expose] public section

/-! Count all returning words. An isolated switch destroys at least one.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S : Type} [DecidableEq E] [DecidableEq S]
variable {p : Wiring E S} {n L : ℕ} {i : Port E S} {U V : Finset (Port E S)}
variable {x y : S} {w : Word E}

def dropBit (i : Port E (S × Bool)) : Port E S := (i.1,i.2.1)
def pull (i : Port E S) (b : Bool) : Port E (S × Bool) := (i.1,i.2,b)

theorem under (p : Wiring E S) (U : Finset (Port E S))
    (x : S × Bool) (w : Word E) :
    (follow (twice p U) x w).1 = follow p x.1 w ∧
      (traceOf (twice p U) x w).map dropBit = traceOf p x.1 w := by
  induction w generalizing x with
  | nil => simp [follow,traceOf]
  | cons a w ih =>
    rw [follow,traceOf,List.map_cons,(ih _).1,(ih _).2]
    obtain ⟨e,b⟩ := a
    cases b <;> exact ⟨rfl,rfl⟩

theorem untouched (p : Wiring E S) (U : Finset (Port E S)) (x : S) (b : Bool)
    (w : Word E) (hs : ∀ i ∈ traceOf p x w, i ∉ U) :
    follow (twice p U) (x,b) w = (follow p x w,b) := by
  induction w generalizing x b with
  | nil => rfl
  | cons a w ih =>
    rw [traceOf] at hs
    have h : port p x a ∉ U := hs _ List.mem_cons_self
    have hm : move (twice p U) a (x,b) = (move p a x,b) := by
      obtain ⟨e,u⟩ := a
      cases u <;> simp [port] at h <;> simp [move,twice,flip,h]
    rw [follow,hm,ih _ _ (fun i hi => hs i (List.mem_cons_of_mem _ hi))]
    rfl

theorem blocks (hs : sparse p n U) (hi : i ∈ U) (he : Bypass p i w)
    (hw : w.length ≤ n) (b : Bool) :
    follow (twice p U) (i.2,b) w ≠ twice p U i.1 (i.2,b) := by
  have ht (j : Port E S) (hj : j ∈ traceOf p i.2 w) : j ∉ U := by
    obtain ⟨v,hv,h⟩ := find_trace hj
    exact fun hy => he.2 ((hs i hi j hy ((by_word h).trans (hv.trans hw))).symm ▸ hj)
  rw [untouched _ _ _ _ _ ht]
  simp [twice,flip,hi]

variable [Fintype E] [Fintype S]

def hits (p : Wiring E S) (i : Port E S) (w : Word E) : ℝ :=
  if follow p i.2 w = p i.1 i.2 then 1 else 0

def massHits (p : Wiring E S) (L : ℕ) (i : Port E S) :=
  ∑ w ∈ words E L, hits p i w

def burden (p : Wiring E S) (L : ℕ) :=
  (∑ i, massHits p L i) / (Fintype.card S:ℝ)

def available (p : Wiring E S) (L : ℕ) (i : Port E S) :=
  ∃ w ∈ words E L, Bypass p i w

omit [Fintype E] [Fintype S] in
theorem no_gain (p : Wiring E S) (U : Finset (Port E S)) (i : Port E S) (w : Word E)
    (b : Bool) : hits (twice p U) (pull i b) w ≤ hits p i w := by
  unfold hits
  split
  next h =>
    have h' := (under p U _ w).1.symm.trans (congrArg Prod.fst h)
    rw [ite_eq_left (show follow p i.2 w = p i.1 i.2 from h')]
  split <;> norm_num

omit [Fintype S] in
theorem lost (hs : sparse p n U) (ht : ∀ j ∈ U, available p L j)
    (hl : L ≤ n) (i : Port E S) (b : Bool) :
    massHits (twice p U) L (pull i b) + (if i ∈ U then 1 else 0) ≤ massHits p L i := by
  rw [add_comm,← le_sub_iff_add_le, massHits,massHits,← sum_sub_distrib]
  have h (w : Word E) (_ : w ∈ words E L) :
      0 ≤ hits p i w - hits (twice p U) (pull i b) w := sub_nonneg.mpr (no_gain _ _ _ _ _)
  split
  next hi =>
    obtain ⟨u,hu,he⟩ := ht i hi
    exact le_trans (by
      simp only [hits,ite_eq_left he.1]
      split
      next h' => exact (blocks hs hi he ((short.mp hu).trans hl) b h').elim
      exact le_of_eq (sub_zero _).symm) (single_le_sum h hu)
  exact sum_nonneg h

theorem drop [Nonempty S] (hs : sparse p n U) (ht : ∀ j ∈ U, available p L j)
    (hl : L ≤ n) :
    burden (twice p U) L + U.card / (Fintype.card S:ℝ) ≤ burden p L := by
  have h (b : Bool) : (∑ i, massHits (twice p U) L (pull i b)) + U.card ≤
      ∑ i, massHits p L i := by
    have he := sum_le_sum (s:=univ) (fun i _ => lost hs ht hl i b)
    simpa [sum_add_distrib] using he
  have he : (∑ i, massHits (twice p U) L i) =
      ∑ b, ∑ i, massHits (twice p U) L (pull i b) := by
    simp [Port,pull,Fintype.sum_prod_type,sum_add_distrib]
  have h₀ : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [burden,burden,he,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith [h true,h false]

def sizeBound (E : Type) [DecidableEq E] [Fintype E] (L : ℕ) : ℝ :=
  (Fintype.card E:ℝ) * (words E L).card

omit [Fintype S] [DecidableEq S] in
theorem small (p : Wiring E S) (L : ℕ) (x : S) : faults p L x ≤ sizeBound E L := by
  have h := sum_le_sum (s:=univ) fun e _ => sum_le_sum (s:=words E L)
    (fun w _ => show mark p x e w ≤ 1 by unfold mark;split <;> norm_num)
  simpa [sizeBound,faults] using h

theorem start_cost (p : Wiring E S) (L : ℕ) : burden p L ≤ sizeBound E L := by
  by_cases h : Nonempty S
  · have hp : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h₁ := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=words E L)
      (fun w _ => show hits p i w ≤ 1 by unfold hits;split <;> norm_num)
    rw [burden,div_le_iff₀ hp]
    exact h₁.trans_eq (by simp [Port,sizeBound,Fintype.card_prod];ring)
  simp [burden, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h),sizeBound]
  positivity

theorem cost0 (p : Wiring E S) (L : ℕ) : 0 ≤ burden p L :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold hits; split <;> norm_num)
    (Nat.cast_nonneg _)

end Margin.Channel.Panel
