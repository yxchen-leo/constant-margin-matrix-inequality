module

public import Tracks

@[expose] public section

/-! Shortest connecting words, truncated beyond the neighborhood of interest.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S T : Type} {p : Wiring E S} {q : Wiring E T}
variable {x y : S} {i : Port E S} {m n L : ℕ}

open scoped Classical
def witness (p : Wiring E S) (n : ℕ) (x y : S) (i : ℕ) :=
  i = n+2 ∨ ∃ w : Word E, w.length = i ∧ follow p x w = y

theorem found (p : Wiring E S) (n : ℕ) (x y : S) : ∃ i, witness p n x y i :=
  ⟨n+2,Or.inl rfl⟩

def rad (p : Wiring E S) (n : ℕ) (x y : S) := Nat.find (found p n x y)

theorem truncated : rad p n x y ≤ n+2 :=
  Nat.find_min' (found p n x y) (Or.inl rfl)

theorem by_word {w : Word E} (h : follow p x w = y) : rad p n x y ≤ w.length :=
  Nat.find_min' (found p n x y) (Or.inr ⟨w,rfl,h⟩)

theorem source (p : Wiring E S) (n : ℕ) (x : S) : rad p n x x = 0 :=
  Nat.eq_zero_of_le_zero (by_word (w:=[]) rfl)

theorem word_min (h : rad p n x y ≤ n+1) :
    ∃ w : Word E, w.length = rad p n x y ∧ follow p x w = y := by
  have e := Nat.find_spec (found p n x y)
  exact e.resolve_left (by change rad p n x y ≠ _; omega)

theorem neighbor (p : Wiring E S) (n : ℕ) (x : S) : Near p (rad p n x) := by
  intro y e
  constructor
  · by_cases h : rad p n x y ≤ n+1
    · obtain ⟨w,hw,he⟩ := word_min h
      have ht : follow p x (w++[(e,true)]) = p e y := by simp [end_append,he,follow,move]
      exact (by_word ht).trans (by simp [hw])
    exact truncated.trans (by omega)
  by_cases h : rad p n x (p e y) ≤ n+1
  · obtain ⟨w,hw,he⟩ := word_min h
    have ht : follow p x (w++[(e,false)]) = y := by simp [end_append,he,follow,move]
    exact (by_word ht).trans (by simp [hw])
  exact truncated.trans (by omega)

def code (p : Wiring E S) (n : ℕ) (x y : S) : Word E :=
  if h : rad p n x y ≤ n+1 then (word_min h).choose else []

theorem shortest (h : rad p n x y ≤ n+1) :
    (code p n x y).length = rad p n x y ∧ follow p x (code p n x y) = y := by
  rw [code,dite_eq_left h]
  exact (word_min h).choose_spec

def across (p : Wiring E S) (q : Wiring E T) (n : ℕ) (x : S) (z : T) (y : S) :=
  follow q z (code p n x y)

theorem transfer_distance (q : Wiring E T) (z : T) (h : rad p n x y ≤ n+1) :
    rad q n z (across p q n x z y) ≤ rad p n x y :=
  (by_word (w:=code p n x y) rfl).trans_eq (shortest h).1

theorem round_trip {z : T} (hz : Clear q (2*n+2) z) (h : rad p n x y ≤ n+1) :
    across q p n z x (across p q n x z y) = y := by
  have hl := (transfer_distance q z h).trans h
  exact (transport hz p x (w:=code q n z (across p q n x z y)) (u:=code p n x y)
    (by rw [(shortest h).1,(shortest hl).1];omega) (shortest hl).2).trans (shortest h).2

theorem models {z : T} (hx : Clear p (2*n+2) x) (hz : Clear q (2*n+2) z) :
    Fits p q (rad p n x) (rad q n z) n (across p q n x z) (across q p n z x) := by
  refine ⟨fun _ => round_trip hz,?_,?_⟩
  · intro y h
    exact le_antisymm (transfer_distance q z h) (by
      have ht := transfer_distance p x ((transfer_distance q z h).trans h)
      rw [round_trip hz h] at ht
      exact ht)
  intro y hy e
  have he := (neighbor p n x y e).1.trans (Nat.add_le_add_right hy 1)
  have hy' := hy.trans (Nat.le_succ n)
  refine (transport hx q z (w:=code p n x (p e y)) (u:=code p n x y ++ [(e,true)])
    (by simp [(shortest he).1,(shortest hy').1]; omega) ?_).trans ?_
  · simp [end_append,(shortest hy').2,(shortest he).2,move,follow]
  simp [end_append,move,follow,across]

theorem across_root (q : Wiring E T) (n : ℕ) (x : S) (z : T) :
    across p q n x z x = z := by
  have h := (shortest (show rad p n x x ≤ n+1 by simp [source])).1
  rw [source] at h
  rw [across,List.length_eq_zero_iff.mp h]
  rfl

variable {A : Type} [Fintype E] [DecidableEq E] [Fintype A] [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T] (D : Panel E A)

theorem near_slope (hv : D.Valid) {z : T} (hx : Clear p (2*n+2) x) (hz : Clear q (2*n+2) z)
    (e : E) {t : ℝ} (hl : 0 ≤ t) (hu : t < 1) :
    |(D.over p).slope (fun _ => t) (e,x) - (D.over q).slope (fun _ => t) (e,z)| ≤
      ((D.q e:ℝ)/(1-t) + D.q e/(1-t))*t^n := by
  have h := D.compare_local hv (neighbor p n x) (neighbor q n z) (models hx hz)
    (models hz hx) (source p n x) e hl hu (a:=fun _ => t) (b:=fun _ => t)
    (fun _ => (abs_of_nonneg hl).le) (fun _ => (abs_of_nonneg hl).le)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  rwa [across_root] at h

end Margin.Channel.Panel
