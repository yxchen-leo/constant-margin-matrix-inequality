module

public import SheetRadius

@[expose] public section

/-! Counting all short bypasses, including those at a self-edge.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S T : Type} [Fintype E] [Fintype S] [Fintype T] [DecidableEq E]
  [DecidableEq S] [DecidableEq T] {p : Wiring E S} {q : Wiring E T}
  {m n L : ℕ} {x y : S} {w : Word E}

open scoped Classical

def words (E : Type) [Fintype E] [DecidableEq E] : ℕ → Finset (Word E)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion (fun a : E × Bool => (words E n).image (List.cons a)))

theorem short : w ∈ words E n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a u => simp [words,ih]

def mark (p : Wiring E S) (x : S) (e : E) (w : Word E) : ℝ :=
  if Bypass p (e,x) w then 1 else 0

def faults (p : Wiring E S) (L : ℕ) (x : S) :=
  ∑ e, ∑ w ∈ words E L, mark p x e w

def flaw (p : Wiring E S) (L : ℕ) :=
  (∑ x, faults p L x) / (Fintype.card S:ℝ)

def penalty (p : Wiring E S) (L : ℕ) (x : S) :=
  ∑ w ∈ words E L, faults p L (follow p x w)

omit [Fintype S] [DecidableEq S] in
theorem local0 (p : Wiring E S) (L : ℕ) (x : S) : 0 ≤ faults p L x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold mark;split <;> norm_num

omit [DecidableEq S] in
theorem flaw0 (p : Wiring E S) (L : ℕ) : 0 ≤ flaw p L :=
  div_nonneg (sum_nonneg fun _ _ => local0 p _ _) (Nat.cast_nonneg _)

omit [Fintype S] [DecidableEq S] in
theorem at_fault (h : Loose p L x) : 1 ≤ faults p L x := by
  obtain ⟨e,w,hw,he⟩ := h
  have h0 (x : S) (a : E) (u : Word E) : 0 ≤ mark p x a u := by unfold mark; split <;> norm_num
  refine (show (1:ℝ) = mark p x e w by simp [mark,he]).trans_le ?_
  exact (single_le_sum (f:=mark p x e) (fun _ _ => h0 _ _ _) (short.mpr hw)).trans
    (single_le_sum (f:=fun a => ∑ u ∈ words E L, mark p x a u)
      (fun a _ => sum_nonneg fun _ _ => h0 _ a _) (mem_univ e))

omit [Fintype S] [DecidableEq S] in
theorem penalty0 (p : Wiring E S) (L : ℕ) (x : S) : 0 ≤ penalty p L x :=
  sum_nonneg fun _ _ => local0 p _ _

omit [Fintype S] [DecidableEq S] in
theorem penalty1 (h : ¬Clear p L x) : 1 ≤ penalty p L x := by
  unfold Clear at h
  push Not at h
  obtain ⟨w,hw,h⟩ := h
  exact (at_fault h).trans (single_le_sum (f:=fun u => faults p L (follow p x u))
    (fun _ _ => local0 p L _) (short.mpr hw))

omit [DecidableEq S] in
theorem penalty_sum (p : Wiring E S) (L : ℕ) :
    (∑ x, penalty p L x) / (Fintype.card S:ℝ) = (words E L).card * flaw p L := by
  unfold penalty
  rw [sum_comm]
  have e (w : Word E) : ∑ x, faults p L (follow p x w) = ∑ y, faults p L y :=
    Equiv.sum_comp (Equiv.ofBijective (fun x => follow p x w)
      (Finite.injective_iff_bijective.mp (end_injective p w))) (faults p L)
  simp [e,flaw,mul_div_assoc]

omit [DecidableEq S] [Fintype S] [Fintype E] [DecidableEq E] in
theorem find_trace {i : Port E S} (hi : i ∈ traceOf p x w) :
    ∃ u : Word E, u.length ≤ w.length ∧ follow p x u = i.2 := by
  obtain ⟨u,⟨e,b⟩,v,rfl,rfl⟩ := visit hi
  cases b
  · exact ⟨u++[(e,false)],by simp,end_append _ _ _ _⟩
  exact ⟨u,by simp,rfl⟩

variable {A : Type} [Fintype A] (D : Panel E A) {u t : ℝ}

def normAt (t : ℝ) (e : E) := (D.q e:ℝ)/(1-t) + (D.q e:ℝ)/(1-t)
def ceiling (t : ℝ) := ∑ e, D.normAt t e

omit [Fintype A] [Fintype E] [DecidableEq E] in
theorem norm0 (hu : t < 1) (e : E) : 0 ≤ D.normAt t e := by
  have h : 0 < 1-t := by linarith
  unfold normAt
  positivity

omit [Fintype A] [DecidableEq E] in
theorem ceiling0 (hu : t < 1) : 0 ≤ D.ceiling t := sum_nonneg fun _ _ => D.norm0 hu _

def flow (p : Wiring E S) (u : ℝ) (x : S) := ∑ e, (D.over p).slope (fun _ => u) (e,x)

theorem compare_flow (hv : D.Valid) (hl : 0 ≤ u) (hu : u ≤ t) (ht : t < 1)
    (n : ℕ) (p : Wiring E S) (q : Wiring E T) (x : S) (y : T) :
    |D.flow p u x - D.flow q u y| ≤
      D.ceiling t * (t^n + penalty p (2*n+2) x + penalty q (2*n+2) y) := by
  have hm := hl.trans hu
  have hu' := hu.trans_lt ht
  rw [flow,flow,← sum_sub_distrib,ceiling,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  have h0 := penalty0 p (2*n+2) x
  have h1 := penalty0 q (2*n+2) y
  have h₂ : (D.q e:ℝ) / (1-u) ≤ (D.q e:ℝ)/(1-t) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
  by_cases h : Clear p (2*n+2) x ∧ Clear q (2*n+2) y
  · refine (D.near_slope hv h.1 h.2 e hl hu').trans ?_
    exact mul_le_mul (add_le_add h₂ h₂)
      (by linarith [pow_le_pow_left₀ hl hu n]) (pow_nonneg hl n) (D.norm0 ht _)
  have hn : 1 ≤ t^n + penalty p (2*n+2) x + penalty q (2*n+2) y := by
    rcases not_and_or.mp h with h|h
    · linarith [pow_nonneg hm n,penalty1 h]
    linarith [pow_nonneg hm n,penalty1 h]
  have hz : ∀ _ : Port E S, |u| ≤ t := fun _ => (abs_of_nonneg hl).trans_le hu
  have hz' : ∀ _ : Port E T, |u| ≤ t := fun _ => (abs_of_nonneg hl).trans_le hu
  exact (abs_sub _ _).trans ((add_le_add
    ((D.over p).slope_bound (D.over_open p hv.rt) ht hz (e,x))
    ((D.over q).slope_bound (D.over_open q hv.rt) ht hz' (e,y))).trans
    (le_mul_of_one_le_right (D.norm0 ht e) hn))

omit [DecidableEq S] [DecidableEq T] [Fintype E] [DecidableEq E] in
theorem means [Nonempty S] [Nonempty T] (f u : S → ℝ) (g v : T → ℝ) (a b : ℝ)
    (h : ∀ x y, |f x - g y| ≤ a * (b + u x + v y)) :
    |(∑ x, f x)/Fintype.card S - (∑ y, g y)/Fintype.card T| ≤
      a * (b + (∑ x, u x)/Fintype.card S + (∑ y, v y)/Fintype.card T) := by
  have hs : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht : 0 < (Fintype.card T:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have H : |∑ x, ∑ y, (f x - g y)| ≤ ∑ x, ∑ y, a * (b + u x + v y) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => h x y))
  rw [div_sub_div _ _ hs.ne' ht.ne',abs_div,abs_of_pos (mul_pos hs ht),div_le_iff₀ (mul_pos hs ht)]
  simp only [sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at H
  convert H using 1
  · ring_nf
  field_simp

variable [Nonempty A] [Nonempty S] [Nonempty T]

def gradient (p : Wiring E S) (t : ℝ) := (∑ x, D.flow p t x) / Fintype.card S

omit [Nonempty S] in
theorem gradient_derivative (p : Wiring E S) (hl : 0 ≤ u) (hu : u < 1) :
    HasDerivAt (D.pressure p) (D.gradient p u) u := by
  have h := (D.over p).log_change (fun x _ => x) u (fun _ => 1)
    (fun _ => hasDerivAt_id' _) ((D.over p).Z_pos (fun _ => hl) (fun _ => hu)).ne'
  simp only [Port,Fintype.sum_prod_type,mul_one] at h
  rw [sum_comm] at h
  exact h.div_const _

omit [Nonempty A] [DecidableEq E] in
theorem start (p : Wiring E S) : D.pressure p 0 = Real.log (D.Z (fun _ => (0:ℝ))) := by
  rw [pressure,total_zero,Real.log_pow,mul_div_cancel_left₀ _
    (Nat.cast_pos.mpr Fintype.card_pos).ne']

omit [Nonempty A] in
theorem gradient_gap (hv : D.Valid) (hl : 0 ≤ u) (hu : u ≤ t) (ht : t < 1)
    (n : ℕ) (p : Wiring E S) (q : Wiring E T) :
    |D.gradient p u - D.gradient q u| ≤ D.ceiling t * (t^n +
      (words E (2*n+2)).card * flaw p (2*n+2) + (words E (2*n+2)).card * flaw q (2*n+2)) := by
  simpa only [gradient,penalty_sum] using means _ _ _ _ _ _ (D.compare_flow hv hl hu ht n p q)

omit [Fintype E] [DecidableEq E] in
theorem integrate {f f' : ℝ → ℝ} {C : ℝ} (hl : 0 ≤ t) (ht : t < 1)
    (h : ∀ u ∈ Set.Icc 0 t, HasDerivAt f (f' u) u)
    (hb : ∀ u ∈ Set.Icc 0 t, |f' u| ≤ C) : |f t - f 0| ≤ C := by
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (h u hu).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).trans_le (hb u hu))
    (convex_Icc (0:ℝ) t) (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hl] at e
  exact e.trans (mul_le_of_le_one_right ((abs_nonneg _).trans
    (hb 0 (Set.left_mem_Icc.mpr hl))) ht.le)

theorem pressure_gap (hv : D.Valid) (hl : 0 ≤ t) (ht : t < 1) (n : ℕ)
    (p : Wiring E S) (q : Wiring E T) :
    |D.pressure p t - D.pressure q t| ≤ D.ceiling t * (t^n +
      (words E (2*n+2)).card * flaw p (2*n+2) + (words E (2*n+2)).card * flaw q (2*n+2)) := by
  have h (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
      HasDerivAt (fun z => D.pressure p z - D.pressure q z) (D.gradient p u - D.gradient q u) u :=
    (D.gradient_derivative p hu.1 (hu.2.trans_lt ht)).sub
      (D.gradient_derivative q hu.1 (hu.2.trans_lt ht))
  simpa only [D.start,sub_self,sub_zero] using integrate (f':=fun u => D.gradient p u -
    D.gradient q u) hl ht h (fun u hu => D.gradient_gap hv hu.1 hu.2 ht n p q)

end Margin.Channel.Panel
