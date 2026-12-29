module

public import Influence

@[expose] public section

/-! Comparison of local derivatives across successive shells.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Metric
set_option autoImplicit false
set_option maxHeartbeats 750000



def UnitBox (z : ℕ → ℂ) := ∀ i, ‖z i‖ < 1

structure Bounded (f : (ℕ → ℂ) → ℂ) (B : ℝ) (n : ℕ) : Prop where
  bound : ∀ z, UnitBox z → ‖f z‖ ≤ B
  smooth : ∀ z, UnitBox z → ∀ i, DifferentiableOn ℂ
    (fun u => f (Function.update z i u)) (ball 0 1)
  vanish : ∀ z, UnitBox z → ∀ i, 0 < i → i ≤ n → z i = 0 → f z = 0

theorem UnitBox.put {z : ℕ → ℂ} (h : UnitBox z) (j : ℕ) {x : ℂ} (hx : ‖x‖ < 1) :
    UnitBox (Function.update z j x) :=
  fun i => by by_cases hi : i=j <;> simp [hi,hx,h i]

theorem schwarz {f : (ℕ → ℂ) → ℂ} {B : ℝ} {n : ℕ} (h : Bounded f B n)
    {z : ℕ → ℂ} (hz : UnitBox z) {r : ℝ} (hr : ∀ i, ‖z i‖ ≤ r) :
    ‖f z‖ ≤ B * r^n := by
  have hp : 0 ≤ B := (norm_nonneg _).trans (h.bound z hz)
  induction n generalizing f B with
  | zero => simpa only [pow_zero,mul_one] using h.bound z hz
  | succ n ih =>
    let F := fun w : ℕ → ℂ => f (Function.update w (n+1) (z (n+1)))
    have hf : Bounded F (B*r) n := by
      constructor
      · intro w hw
        let g := fun u => f (Function.update w (n+1) u)
        have e : g 0 = 0 :=
          h.vanish _ (hw.put _ (by simp)) (n+1) (Nat.succ_pos _) le_rfl
            (Function.update_self ..)
        have hg : Set.MapsTo g (ball 0 1) (closedBall (g 0) B) := by
          intro x hx
          rw [mem_closedBall,e,dist_zero_right]
          exact h.bound _ (hw.put _ (by simpa using hx))
        have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (h.smooth _ hw (n+1))
          hg (show z (n+1) ∈ ball (0:ℂ) 1 by simpa using hz (n+1))
        rw [show f (Function.update w (n+1) 0) = 0 from e,
          dist_zero_right,div_one,dist_zero_right] at hs
        exact hs.trans (mul_le_mul_of_nonneg_left (hr _) hp)
      · intro w hw i
        by_cases hi : i = n+1
        · subst i
          simpa only [F,Function.update_idem] using
            (differentiableOn_const (c:=F w) (𝕜:=ℂ) (s:=ball (0:ℂ) 1))
        simpa only [F,Function.update_comm hi] using
          h.smooth _ (hw.put (n+1) (hz _)) i
      · intro w hw i hi hi' he
        exact h.vanish _ (hw.put _ (hz (n+1))) i hi (by omega)
          (by rw [Function.update_of_ne (by omega : i ≠ n+1),he])
    have hf' := ih hf (mul_nonneg hp ((norm_nonneg _).trans (hr 0)))
    simpa [F,pow_succ',mul_assoc] using hf'

variable {E A : Type} [Fintype E] [Fintype A] [DecidableEq E]
variable {F B : Type} [Fintype F] [Fintype B] [DecidableEq F]
variable {t : ℝ}

def paint (r : E → ℕ) (a : E → ℝ) (z : ℕ → ℂ) (i : E) :=
  if r i = 0 then (a i:ℂ) else z (r i)

omit [Fintype E] [DecidableEq E] in
theorem painted {z : ℕ → ℂ} (hz : UnitBox z) {a : E → ℝ}
    (ha : ∀ i, |a i| < 1) (r : E → ℕ) :
    Panel.Inside (paint r a z) := by
  intro i
  unfold paint
  split
  · simpa using ha i
  exact hz _

theorem varying (D : Panel E A) (h : D.Opened Complex.I) (e : E) {z : ℕ → ℂ}
    (hz : UnitBox z) {a : E → ℝ} (ha : ∀ i, |a i| < 1) (r : E → ℕ) (j : ℕ) :
    DifferentiableOn ℂ
      (fun u => D.influence (paint r a (Function.update z j u)) e) (ball 0 1) := by
  intro u hu
  have hv := hz.put j (show ‖u‖ < 1 by simpa using hu)
  apply DifferentiableAt.differentiableWithinAt
  refine D.smooth h (fun v => paint r a (Function.update z j v)) e u ?_ (painted hv ha r)
  intro i
  by_cases hi : r i = 0
  · simp [paint,hi]
  by_cases hj : r i = j
  · subst j; simp [paint,hi]
  simp [paint,hi,hj]

theorem shade_bound (D : Panel E A) (h : D.Opened Complex.I) {e : E} {r : E → ℕ}
    {a : E → ℝ} (he : r e = 0) (ha : ∀ i, |a i| ≤ t) (ht : t < 1)
    {z : ℕ → ℂ} (hz : UnitBox z) :
    ‖D.influence (paint r a z) e‖ ≤ (D.q e:ℝ)/(1-t) :=
  D.control h (painted hz (fun i => (ha i).trans_lt ht) r) e ht
    (by simpa [paint,he] using ha e)

omit [Fintype E] [DecidableEq E] in
theorem same_color (r : E → ℕ) {a : E → ℝ} (ha : ∀ i, r i ≠ 0 → a i = t) :
    paint r a (fun _ => (t:ℂ)) = (fun i => (a i:ℂ)) := by
  ext i
  by_cases hi : r i = 0
  · simp [paint,hi]
  simp [paint,hi,ha i hi]

theorem from_cuts (D : Panel E A) (D' : Panel F B)
    (h : D.Opened Complex.I) (h' : D'.Opened Complex.I) {e : E} {e' : F}
    {r : E → ℕ} {r' : F → ℕ} {a : E → ℝ} {a' : F → ℝ} {n : ℕ}
    (he : r e = 0) (ha : ∀ i, |a i| ≤ t) (hs : ∀ i, r i ≠ 0 → a i = t)
    (he' : r' e' = 0) (ha' : ∀ i, |a' i| ≤ t) (hs' : ∀ i, r' i ≠ 0 → a' i = t)
    (h0 : 0 ≤ t) (ht : t < 1)
    (hc : ∀ z, UnitBox z → ∀ i, 0 < i → i ≤ n → z i = 0 →
      D.influence (paint r a z) e = D'.influence (paint r' a' z) e') :
    |D.slope a e - D'.slope a' e'| ≤ ((D.q e:ℝ)/(1-t) + D'.q e'/(1-t)) * t^n := by
  let f := fun z => D.influence (paint r a z) e - D'.influence (paint r' a' z) e'
  have hh : Bounded f ((D.q e:ℝ)/(1-t) + D'.q e'/(1-t)) n := by
    refine ⟨fun z hz => (norm_sub_le _ _).trans (add_le_add (shade_bound D h he ha ht hz)
      (shade_bound D' h' he' ha' ht hz)), fun z hz j => ?_,fun z hz i hi hi' hz' =>
        sub_eq_zero.mpr (hc z hz i hi hi' hz')⟩
    exact (varying D h e hz (fun i => (ha i).trans_lt ht) r j).sub
      (varying D' h' e' hz (fun i => (ha' i).trans_lt ht) r' j)
  have hv := schwarz hh (z:=fun _ => (t:ℂ)) (r:=t)
    (fun _ => by simpa [abs_of_nonneg h0]) (fun _ => by simp [abs_of_nonneg h0])
  simpa only [f,same_color r hs,same_color r' hs',← Panel.ofReal,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using hv

end Margin.Channel
