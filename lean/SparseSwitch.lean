module

public import Defects

@[expose] public section

/-! Several widely separated switches in one double cover.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S : Type} [DecidableEq E] [DecidableEq S]
variable {p : Wiring E S} {n L : ℕ} {i : Port E S} {U V : Finset (Port E S)}

def similar (p : Wiring E S) (n : ℕ) (x : S) (U V : Finset (Port E S)) :=
  ∀ i, rad p n x i.2 ≤ n → (i ∈ U ↔ i ∈ V)

def sparse (p : Wiring E S) (n : ℕ) (U : Finset (Port E S)) :=
  ∀ i ∈ U, ∀ j ∈ U, rad p n i.2 j.2 ≤ n → i = j

def shadow (p : Wiring E S) (n : ℕ) (x : S) (z : S × Bool) := rad p n x z.1

theorem near_twice (p : Wiring E S) (n : ℕ) (x : S) (U : Finset (Port E S)) :
    Near (twice p U) (shadow p n x) := fun y e => neighbor p n x y.1 e

theorem fits_id {x : S} (h : similar p n x U V) :
    Fits (twice p U) (twice p V) (shadow p n x) (shadow p n x) n id id := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  rintro ⟨s,b⟩ hs e
  simp [twice,flip,h (e,s) hs]

def vary (i : Port E S) (t u : ℝ) (j : Port E S) := if j = i then u else t

def tune (i : Port E S) (t u : ℝ) := repeatOn (vary i t u)

def knob (i : Port E S) (b : Bool) : Port E (S × Bool) := (i.1,i.2,b)

variable [Fintype E] [Fintype S] {A : Type} [Fintype A] (D : Panel E A) {t u : ℝ}

omit [Fintype E] [Fintype S] in
theorem tune_bound (i : Port E S) (hu : u ∈ Set.Icc 0 t) (j : Port E (S × Bool)) :
    0 ≤ tune i t u j ∧ tune i t u j ≤ t := by
  simp only [tune,repeatOn,vary]
  split
  · exact hu
  exact ⟨hu.1.trans hu.2,le_rfl⟩

omit [Fintype E] [Fintype S] in
theorem tune_fixed (p : Wiring E S) (n : ℕ) (i : Port E S) (U : Finset (Port E S))
    (t u : ℝ) (j : Port E (S × Bool))
    (h : band (twice p U) (shadow p n i.2) j ≠ 0) : tune i t u j = t := by
  refine ite_eq_right fun he => h ?_
  have h' := congrArg Prod.snd he
  change j.2.1 = i.2 at h'
  have hc := (neighbor p n i.2 j.2.1 j.1).1
  rw [h',source] at hc
  simp only [band,shadow,twice,Equiv.coe_fn_mk,h',source]
  omega

def dial (p : Wiring E S) (i : Port E S) (t : ℝ) (U : Finset (Port E S)) (u : ℝ) :=
  Real.log ((D.over (twice p U)).Z (tune i t u))

def speed (p : Wiring E S) (i : Port E S) (t : ℝ) (U : Finset (Port E S)) (u : ℝ) :=
  ∑ b : Bool, (D.over (twice p U)).slope (tune i t u) (knob i b)

theorem speed_gap (hv : D.Valid) (ht : t < 1) (hu : u ∈ Set.Icc 0 t)
    (h : similar p n i.2 U V) :
    |D.speed p i t U u - D.speed p i t V u| ≤ 2 * (D.ceiling t * t^n) := by
  have he (j : Port E (S × Bool)) : |tune i t u j| ≤ t :=
    (abs_of_nonneg (tune_bound i hu j).1).trans_le (tune_bound i hu j).2
  have h' : similar p n i.2 V U := fun j hj => (h j hj).symm
  have h0 := hu.1.trans hu.2
  rw [speed,speed,← sum_sub_distrib]
  have hh (b : Bool) :
      |(D.over (twice p U)).slope (tune i t u) (knob i b) -
        (D.over (twice p V)).slope (tune i t u) (knob i b)| ≤ D.ceiling t * t^n := by
    have hm : shadow p n i.2 (i.2,b) = 0 := source p n i.2
    refine (D.compare_local hv (near_twice p n i.2 U) (near_twice p n i.2 V)
      (fits_id h) (fits_id h') hm i.1 h0 ht he he
      (tune_fixed _ _ i _ t u) (tune_fixed _ _ i _ t u) (fun _ _ _ => rfl)).trans ?_
    exact mul_le_mul_of_nonneg_right (single_le_sum (f:=D.normAt t)
      (fun e _ => D.norm0 ht e) (mem_univ i.1)) (pow_nonneg h0 n)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [Fintype.sum_bool,two_mul] using sum_le_sum (s:=univ) (fun b _ => hh b)

variable [Nonempty A]

theorem speed_eq (p : Wiring E S) (i : Port E S) (U : Finset (Port E S))
    (ht : t < 1) (hu : u ∈ Set.Icc 0 t) :
    HasDerivAt (D.dial p i t U) (D.speed p i t U u) u := by
  let f (j : Port E (S × Bool)) : ℝ := if (j.1,j.2.1) = i then 1 else 0
  have h (j : Port E (S × Bool)) : HasDerivAt (fun x => tune i t x j) (f j) u := by
    by_cases he : (j.1,j.2.1) = i
    · simpa [tune,repeatOn,vary,f,he] using hasDerivAt_id' u
    simpa [tune,repeatOn,vary,f,he] using hasDerivAt_const u t
  have h' := (D.over (twice p U)).log_change (tune i t) u f h
    ((D.over (twice p U)).Z_pos (fun j => (tune_bound i hu j).1)
      (fun j => (tune_bound i hu j).2.trans_lt ht)).ne'
  unfold dial speed
  convert h' using 1
  obtain ⟨e,x⟩ := i
  simp [f,Port,Fintype.sum_prod_type,knob,sum_add_distrib,ite_and]

omit [Nonempty A] in
theorem off (p : Wiring E S) (i : Port E S) (U : Finset (Port E S)) (t : ℝ) :
    D.dial p i t (insert i U) 0 = D.dial p i t U 0 := by
  simp only [dial,tune,doubleSum]
  refine congrArg _ (sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg _ (prod_congr rfl fun j _ => ?_))
  by_cases hj : j = i
  · subst j
    simp only [bothWays,bond,vary,ite_true,at_zero (D.row _ _) (D.col _ _)]
    simp
  simp [bothWays,hj]

omit [Nonempty A] in
theorem on (p : Wiring E S) (i : Port E S) (U : Finset (Port E S)) (t : ℝ) :
    D.dial p i t U t = Real.log ((D.over (twice p U)).Z (fun _ => t)) := by
  rw [dial,show tune i t t = (fun _ => t) by ext; simp [tune,repeatOn,vary]]

theorem compare_steps (hv : D.Valid) (hl : 0 ≤ t) (ht : t < 1)
    (h : similar p n i.2 U V) :
    |(D.dial p i t U t - D.dial p i t V t) -
      (D.dial p i t U 0 - D.dial p i t V 0)| ≤ 2 * (D.ceiling t * t^n) :=
  integrate (f:=fun u => D.dial p i t U u - D.dial p i t V u)
    (f':=fun u => D.speed p i t U u - D.speed p i t V u) hl ht
    (fun _ hu => (D.speed_eq p i U ht hu).sub (D.speed_eq p i V ht hu))
    (fun _ hu => D.speed_gap hv ht hu h)

theorem one_cost (hv : D.Valid) (hl : 0 ≤ t) (ht : t < 1)
    (hi : i ∉ U) (hs : sparse p n (insert i U)) :
    Real.log ((D.over (twice p (insert i U))).Z (fun _ => t)) ≤
      Real.log ((D.over (twice p U)).Z (fun _ => t)) + 4 * D.ceiling t * t^n := by
  have h {j : Port E S} (hj : rad p n i.2 j.2 ≤ n) : j ∉ U := fun h' =>
    hi ((hs i (mem_insert_self ..) j (mem_insert_of_mem h') hj).symm ▸ h')
  have h₁ := (abs_le.mp (D.compare_steps (i:=i) hv hl ht
    (show similar p n i.2 (insert i U) {i} from fun j hj => by simp [h hj]))).2
  have h₂ := (abs_le.mp (D.compare_steps (i:=i) hv hl ht
    (show similar p n i.2 U ∅ from fun j hj => by simp [h hj]))).1
  have h₃ : D.dial p i t {i} t ≤ D.dial p i t ∅ t := by
    have hs' := D.single p hv (fun _ => t) (fun _ => hl) (fun _ => ht) i
    rw [← D.uncrossed] at hs'
    rw [dial,dial,show tune i t t = (fun _ => t) by ext; simp [tune,repeatOn,vary]]
    exact Real.log_le_log ((D.over _).Z_pos (fun _ => hl) (fun _ => ht)) hs'
  have h₄ : D.dial p i t {i} 0 = D.dial p i t ∅ 0 := D.off p i ∅ t
  rw [D.off] at h₁
  rw [← D.on p i (insert i U),← D.on p i U]
  linarith only [h₁,h₂,h₃,h₄]

theorem sparse_cost (hv : D.Valid) (hl : 0 ≤ t) (ht : t < 1) (hs : sparse p n U) :
    Real.log ((D.over (twice p U)).Z (fun _ => t)) ≤
      2 * Real.log ((D.over p).Z (fun _ => t)) + U.card * (4 * D.ceiling t * t^n) := by
  induction U using Finset.induction_on with
  | empty =>
    have he : (D.over (twice p ∅)).Z (fun _ => t) = (D.over p).Z (fun _ => t)^2 :=
      D.uncrossed p (fun _ => t)
    simp [he,Real.log_pow]
  | @insert i U hi ih =>
    have hs' : sparse p n U := fun a ha b hb =>
      hs _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (D.one_cost hv hl ht hi hs).trans (by linarith only [ih hs'])

theorem price [Nonempty S] (hv : D.Valid) (hl : 0 ≤ t) (ht : t < 1) (hs : sparse p n U) :
    D.pressure (twice p U) t ≤ D.pressure p t +
      (U.card/(Fintype.card S:ℝ)) * (2 * D.ceiling t * t^n) := by
  have hc : 0 < (Fintype.card S:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [pressure,pressure,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  exact (D.sparse_cost hv hl ht hs).trans_eq (by field_simp; ring)

end Margin.Channel.Panel
