module

public import UpperCover

@[expose] public section

/-! Switching two images and recovering the old wiring from the new one.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S : Type} [DecidableEq E] [DecidableEq S]
variable {p : Wiring E S} {x s : S} {e : E} {w : Word E}

def switch (p : Wiring E S) (e : E) (x s : S) : Wiring E S :=
  Function.update p e (p e * Equiv.swap x s)

theorem back_switch (p : Wiring E S) (e : E) (x s : S) :
    switch (switch p e x s) e x s = p := by
  funext i
  by_cases hi : i=e
  · simp [hi,switch,mul_assoc]
  simp [hi,switch]

theorem switch_eq {i : Port E S} (hx : (e,x) ≠ i) (hs : (e,s) ≠ i) :
    switch p e x s i.1 i.2 = p i.1 i.2 := by
  obtain ⟨d,y⟩ := i
  by_cases he : d=e
  · subst d
    have hn : y ≠ x := fun h => hx (by rw [h])
    have hn' : y ≠ s := fun h => hs (by rw [h])
    simp [switch,Equiv.swap_apply_of_ne_of_ne hn hn']
  simp [switch,he]

theorem switch_move {a : E × Bool} {y : S} (hx : (e,x) ≠ port p y a)
    (hs : (e,s) ≠ port p y a) : move (switch p e x s) a y = move p a y := by
  obtain ⟨i,b⟩ := a
  cases b
  · apply (switch p e x s i).injective
    change switch p e x s i ((switch p e x s i)⁻¹ y) =
      switch p e x s i ((p i)⁻¹ y)
    exact ((switch p e x s i).apply_symm_apply y).trans
      ((switch_eq hx hs).trans ((p i).apply_symm_apply y)).symm
  exact switch_eq hx hs

theorem unchanged {y : S} (hx : (e,x) ∉ traceOf p y w) (hs : (e,s) ∉ traceOf p y w) :
    follow (switch p e x s) y w = follow p y w := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    simp only [traceOf,List.mem_cons,not_or] at hx hs
    rw [follow,switch_move hx.1 hs.1,ih hx.2 hs.2]
    rfl

theorem locate (h : Bypass p (e,x) w) (hs : (e,s) ∉ traceOf p x w) :
    (switch p e x s e)⁻¹ (follow (switch p e x s) x w) = s := by
  apply (switch p e x s e).injective
  refine ((switch p e x s e).apply_symm_apply _).trans ?_
  rw [unchanged h.2 hs,h.1]
  simp [switch]

variable [Fintype S] [Fintype E]
open scoped Classical

def other (p : Wiring E S) (x : S) (w : Word E) (e : E) :=
  univ.filter (fun s => (e,s) ∉ traceOf p x w)

def goodSwitch (x : S) (w : Word E) (e : E) :=
  (univ : Finset (Wiring E S × S)).filter
    (fun k => Bypass k.1 (e,x) w ∧ (e,k.2) ∉ traceOf k.1 x w)

omit [Fintype E] in
theorem size_other (p : Wiring E S) (x : S) (w : Word E) (e : E) :
    Fintype.card S ≤ (other p x w e).card + w.length := by
  let L := ((traceOf p x w).map Prod.snd).toFinset
  have hh : L.card ≤ w.length := (List.toFinset_card_le _).trans_eq (by simp [trace_length])
  have h : univ \ L ⊆ other p x w e := by
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _,fun he => (mem_sdiff.mp hs).2
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e,s),he,rfl⟩))⟩
  rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ L)]
  exact Nat.add_le_add (card_le_card h) hh

theorem cancellable (x : S) (w : Word E) (e : E) :
    Set.InjOn (fun k : Wiring E S × S => switch k.1 e x k.2) ↑(goodSwitch x w e) := by
  rintro ⟨p,u⟩ hp ⟨q,v⟩ hq h
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hp).2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hq).2
  change switch p e x u = switch q e x v at h
  have hu : u = v := (locate h₁ h₂).symm.trans (by
    change (switch p e x u e)⁻¹ (follow (switch p e x u) x w) = v
    rw [h];exact locate h₃ h₄)
  subst v
  exact Prod.ext ((back_switch p e x u).symm.trans
    ((congrArg (fun p => switch p e x u) h).trans (back_switch q e x u))) rfl

theorem estimate (F : Wiring E S → ℝ) {B : ℝ} (h : ∀ p, 0 ≤ F p) (hb : 0 ≤ B)
    (hs : ∀ p e x y, F p ≤ B * F (switch p e x y))
    (e : E) (x : S) (w : Word E) (hn : 2*w.length ≤ Fintype.card S) :
    (∑ p, mark p x e w * F p) * ((Fintype.card S:ℝ)/2) ≤ B * ∑ p, F p := by
  have hh : (∑ k ∈ goodSwitch x w e, F k.1) ≤ ∑ p, B * F p :=
    sum_le_sum_of_injOn _ (cancellable _ _ _) (subset_univ _) (fun k _ => hs ..)
      (fun _ _ _ => mul_nonneg hb (h _))
  rw [goodSwitch,sum_filter,Fintype.sum_prod_type] at hh
  rw [sum_mul,mul_sum]
  refine le_trans (sum_le_sum fun p _ => ?_) hh
  by_cases hp : Bypass p (e,x) w
  · simp only [mark,hp,ite_true,true_and,one_mul]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have he : Fintype.card S ≤ 2 * (other p x w e).card := by
      have := size_other p x w e
      omega
    exact mul_le_mul_of_nonneg_right (by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      exact_mod_cast he) (h _)
  simp [mark,hp]

theorem expected [Nonempty S] (F : Wiring E S → ℝ) {B : ℝ} (h : ∀ p, 0 ≤ F p)
    (hb : 0 ≤ B) (hs : ∀ p e x y, F p ≤ B * F (switch p e x y))
    (L : ℕ) (hn : 2*L ≤ Fintype.card S) :
    (∑ p, flaw p L * F p) * ((Fintype.card S:ℝ)/2) ≤ (sizeBound E L * B) * ∑ p, F p := by
  have hw (x : S) :
      ∑ p, faults p L x * F p * ((Fintype.card S:ℝ)/2) ≤ (sizeBound E L * B) * ∑ p, F p := by
    simp only [faults,sum_mul]
    rw [sum_comm]
    have he (e : E) :
        ∑ p, ∑ w ∈ words E L, mark p x e w * F p * ((Fintype.card S:ℝ)/2) ≤
          ((words E L).card:ℝ) * (B * ∑ p, F p) := by
      rw [sum_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun w hw => by
        rw [← sum_mul]
        exact estimate F h hb hs e x w
          ((Nat.mul_le_mul_left 2 (short.mp hw)).trans hn)
    exact (sum_le_sum fun e _ => he e).trans_eq (by simp [sizeBound,mul_assoc])
  have hc : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [flaw,sum_mul,div_mul_eq_mul_div,← Finset.sum_div]
  rw [sum_comm,div_le_iff₀ hc,mul_comm]
  exact (sum_le_sum fun x _ => hw x).trans_eq (by simp)

theorem abundant [Nonempty S] (F : Wiring E S → ℝ) {B δ : ℝ} (h : ∀ p, 0 < F p)
    (hb : 0 ≤ B) (hd : 0 < δ) (hs : ∀ p e x y, F p ≤ B * F (switch p e x y))
    (L : ℕ) (hn : 2*L ≤ Fintype.card S)
    (hu : 4 * (sizeBound E L * B) ≤ δ * Fintype.card S) :
    ∃ p, flaw p L < δ ∧ ∑ q, F q ≤ 2 * Fintype.card (Wiring E S) * F p := by
  have he := expected F (fun p => (h p).le) hb hs L hn
  have hp := sum_pos (s:=univ) (fun p _ => h p) univ_nonempty
  have hc : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he' : 2 * ∑ p, flaw p L * F p ≤ δ * ∑ p, F p := by
    apply le_of_mul_le_mul_right _ hc
    linarith only [he, mul_le_mul_of_nonneg_right hu hp.le]
  let W := Fintype.card (Wiring E S)
  have hw : 0 < (W:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hr
  have ht (p : Wiring E S) (_ : p ∈ univ) :
      δ * (2 * W * F p) < δ * (∑ q, F q) + 2*W*(flaw p L*F p) := by
    by_cases hh : flaw p L < δ
    · exact (mul_lt_mul_of_pos_left (hr p hh) hd).trans_le
        (le_add_of_nonneg_right (by have := flaw0 p L;have := h p;positivity))
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hh)
      (mul_pos hw (h p)).le,mul_pos hd hp]
  have h₀ := sum_lt_sum_of_nonempty univ_nonempty ht
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h₀
  change δ * (2 * W * ∑ p, F p) < δ * (W * ∑ p, F p) +
    2 * W * ∑ p, flaw p L * F p at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_left he' hw.le]

end Margin.Channel.Panel
