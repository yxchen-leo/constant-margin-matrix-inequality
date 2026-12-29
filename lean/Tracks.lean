module

public import Patches

@[expose] public section

/-! Words in the sheet permutations. A port is redundant locally if a short path can bypass it.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E S T : Type} {p : Wiring E S} {q : Wiring E T}
variable {x y : S} {i : Port E S} {m n L : ℕ}

abbrev Word (E : Type) := List (E × Bool)

def move (p : Wiring E S) (a : E × Bool) : Perm S :=
  if a.2 then p a.1 else (p a.1)⁻¹

def port (p : Wiring E S) (x : S) (a : E × Bool) :=
  (a.1, if a.2 then x else (p a.1)⁻¹ x)

def follow (p : Wiring E S) (x : S) : Word E → S
  | [] => x
  | a :: u => follow p (move p a x) u

def traceOf (p : Wiring E S) (x : S) : Word E → List (Port E S)
  | [] => []
  | a :: u => port p x a :: traceOf p (move p a x) u

def undo : Word E → Word E
  | [] => []
  | a :: u => undo u ++ [(a.1,!a.2)]

variable (p x) in
theorem end_append (u v : Word E) :
    follow p x (u ++ v) = follow p (follow p x u) v := by
  induction u generalizing x <;> simp [follow, *]

variable (p x) in
theorem trace_append (u v : Word E) :
    traceOf p x (u ++ v) = traceOf p x u ++ traceOf p (follow p x u) v := by
  induction u generalizing x <;> simp [traceOf,follow, *]

theorem undo_length (w : Word E) : (undo w).length = w.length := by
  induction w <;> simp [undo, *]

theorem trace_length (p : Wiring E S) (x : S) (w : Word E) :
    (traceOf p x w).length = w.length := by
  induction w generalizing x <;> simp [traceOf, *]

theorem retreat (p : Wiring E S) (x : S) (w : Word E) :
    follow p (follow p x w) (undo w) = x ∧
    traceOf p (follow p x w) (undo w) = (traceOf p x w).reverse := by
  induction w generalizing x with
  | nil => simp [undo,traceOf,follow]
  | cons a w ih =>
    rw [undo,end_append,trace_append]
    simp only [follow,traceOf]
    rw [(ih _).1,(ih _).2,List.reverse_cons]
    obtain ⟨e,b⟩ := a
    cases b <;> simp [move,port]

theorem end_injective (p : Wiring E S) (w : Word E) :
    Function.Injective (fun x => follow p x w) := by
  intro x y h
  exact (retreat p x w).1.symm.trans
    ((congrArg (fun t => follow p t (undo w)) h).trans (retreat p y w).1)

def Bypass (p : Wiring E S) (i : Port E S) (w : Word E) :=
  follow p i.2 w = p i.1 i.2 ∧ i ∉ traceOf p i.2 w

def Loose (p : Wiring E S) (L : ℕ) (x : S) :=
  ∃ e w, List.length w ≤ L ∧ Bypass p (e,x) w

def Clear (p : Wiring E S) (L : ℕ) (x : S) :=
  ∀ w : Word E, w.length ≤ L → ¬ Loose p L (follow p x w)

theorem visit {w : Word E} (hi : i ∈ traceOf p x w) :
    ∃ u a v, w = u ++ a :: v ∧ port p (follow p x u) a = i := by
  induction w generalizing x with
  | nil => simp [traceOf] at hi
  | cons a w ih =>
    rw [traceOf,List.mem_cons] at hi
    rcases hi with he|he
    · exact ⟨[],a,w,rfl,he.symm⟩
    obtain ⟨u,b,v,rfl,h⟩ := ih he
    exact ⟨a::u,b,v,rfl,h⟩

theorem orient {a b : E × Bool} (hi : port p x a = port p y b) :
    (x=y ∧ a=b) ∨ (move p a x=y ∧ b = (a.1,!a.2)) := by
  obtain ⟨e,c⟩ := a
  obtain ⟨u,d⟩ := b
  have he : e = u := congrArg Prod.fst hi
  subst u
  cases c <;> cases d <;> simp [port,move] at hi ⊢ <;> grind

theorem cancel_step (q : Wiring E T) (a : E × Bool) (t : T) :
    move q (a.1,!a.2) (move q a t) = t := by
  obtain ⟨e,b⟩ := a
  cases b <;> simp [move]

theorem loop_hit {x : S} {a : E × Bool} {w : Word E} (he : follow p x (a::w) = x)
    (hl : w.length ≤ L) (h₁ : ¬Loose p L x) (h₂ : ¬Loose p L (move p a x)) :
    port p x a ∈ traceOf p (move p a x) w := by
  by_contra hn
  obtain ⟨e,b⟩ := a
  cases b
  · refine h₂ ⟨e,w,hl,?_,hn⟩
    simpa [move] using (show follow p (move p (e,false) x) w = x from he)
  refine h₁ ⟨e,undo w,(undo_length w).trans_le hl,?_⟩
  have h := retreat p (move p (e,true) x) w
  rw [follow] at he
  rw [he] at h
  exact ⟨h.1, by rw [h.2,List.mem_reverse];exact hn⟩

theorem transfer (hc : Clear p L x) (q : Wiring E T) (w u : Word E) (t : T)
    (hl : u.length + w.length ≤ L) (he : follow p (follow p x u) w = follow p x u) :
    follow q t w = t := by
  induction w using WellFounded.induction (measure List.length).wf generalizing u t with
  | h w ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      let y := follow p x u
      have ht : ¬Loose p L (move p a y) := by
        simpa [end_append,follow,y] using hc (u++[a]) (by simp at hl ⊢; omega)
      simp only [List.length_cons] at hl
      have hi := loop_hit he (show w.length ≤ L by omega) (hc u (by omega)) ht
      obtain ⟨v,b,k,rfl,hb⟩ := visit hi
      simp only [List.length_append,List.length_cons] at hl
      change follow p y _ = y at he
      rw [follow,end_append,follow] at he
      rcases orient hb.symm with ⟨hj,rfl⟩|⟨hj,rfl⟩
      · rw [← hj] at he
        have h₁ := ih (a::v) (by change List.length _ < List.length _; simp) u t (by simp; omega) hj.symm
        have h₂ := ih (a::k) (by change List.length _ < List.length _; simp) u t (by simp; omega) he
        rw [follow,end_append,show follow q (move q a t) v = t from h₁,h₂]
      · rw [← hj,cancel_step] at he
        have h₁ := ih v (by change List.length _ < List.length _; simp) (u++[a]) (move q a t)
          (by simp; omega) (by simpa [end_append,follow,y] using hj.symm)
        have h₂ := ih k (by change List.length _ < List.length _; simp; omega) u t (by omega) he
        rw [follow,end_append,h₁,follow,cancel_step,h₂]

theorem transport (hc : Clear p L x) (q : Wiring E T) (y : T)
    {w u : Word E} (hl : w.length + u.length ≤ L) (he : follow p x w = follow p x u) :
    follow q y w = follow q y u := by
  have h := transfer hc q (w ++ undo u) [] y (by simpa [undo_length])
    (by simp only [follow,end_append,he,(retreat p x u).1])
  rw [end_append] at h
  exact end_injective q (undo u) (h.trans (retreat q y u).1.symm)

end Margin.Channel.Panel
