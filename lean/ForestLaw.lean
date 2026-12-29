module

public import LeafStep

@[expose] public section

/-! A leaf elimination order suffices for simultaneous stability, normalization
and exact one-vertex marginals of the weighted experiment. -/
noncomputable section
namespace Margin.Sample
open Finset Margin.Polar Setup
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {V I E : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] [DecidableEq E]
  {n : ℕ} {P : Setup V I n}


structure Links (P : Setup V I n) (E : Type) where
  atEnd : E → Bool → Port V I
  apart : ∀ {e f b c}, atEnd e b = atEnd f c → e=f
  linked : ∀ e, P.Adj (atEnd e true) (atEnd e false)

def isolated (x : E → Bool → V) (L : Finset E) (v : V) :=
  ∀ e ∈ L, ∀ b, x e b ≠ v

/-- An elimination witness. Zero-size groups can be retained as edges. -/
inductive Forest (x : E → Bool → V) : Finset E → Prop
  | empty : Forest x ∅
  | add {L : Finset E} {e : E} (b : Bool) (ht : Forest x L) (he : e ∉ L)
      (h : isolated x L (x e b)) : Forest x (insert e L)

namespace Links
variable (G : Links P E)

def ends (e : E) (b : Bool) := (G.atEnd e b).1

def ports (L : Finset E) := L.biUnion fun e => {G.atEnd e true,G.atEnd e false}

def kernel (e : E) := P.K (G.atEnd e true) (G.atEnd e false)

def weight (L : Finset E) (a : State V I n) := P.base a * ∏ e ∈ L, G.kernel e a

omit [DecidableEq E] [Fintype V] in
theorem mem_ports {L : Finset E} {u : Port V I} :
    u ∈ G.ports L ↔ ∃ e ∈ L, ∃ b, u = G.atEnd e b := by
  simp [ports, or_comm]

omit [DecidableEq E] [Fintype V] in
theorem free_port {L : Finset E} {e : E} (he : e ∉ L) (b : Bool) :
    G.atEnd e b ∉ G.ports L :=
  fun h => let ⟨_,hf,_,h'⟩ := G.mem_ports.mp h; he (G.apart h' ▸ hf)

omit [DecidableEq E] [Fintype V] in
theorem isolated_freeAt {L : Finset E} {v : V} (h : isolated G.ends L v) : freeAt (G.ports L) v :=
  fun i hv => let ⟨e,he,b,hb⟩ := G.mem_ports.mp hv
              h e he b (by simpa only [ends] using congrArg Prod.fst hb.symm)

omit [Fintype V] in
theorem ports_insert (L : Finset E) (e : E) (b : Bool) :
    G.ports (insert e L) = insert (G.atEnd e b) (insert (G.atEnd e (!b)) (G.ports L)) := by
  cases b <;> simp [ports,biUnion_insert,insert_comm]

omit [Fintype V] [DecidableEq E] [DecidableEq I] [DecidableEq V] in
theorem swap (e : E) (b : Bool) : P.Adj (G.atEnd e (!b)) (G.atEnd e b) :=
  match b with
  | true => (G.linked e).symm
  | false => G.linked e

omit [DecidableEq V] [DecidableEq I] [DecidableEq E] in
theorem weight_valid (L : Finset E) : P.Valid (G.weight L) :=
  fun _ h => left_ne_zero_of_mul h

omit [DecidableEq V] [DecidableEq I] [DecidableEq E] in
theorem weight_nonneg (L : Finset E) (a : State V I n) : 0 ≤ G.weight L a :=
  mul_nonneg (P.base_nonneg a) (prod_nonneg fun _ _ => P.K_nonneg ..)

omit [Fintype V] [DecidableEq I] [DecidableEq E] in
theorem kernel_update {e : E} {v : V} (h : ∀ b, G.ends e b ≠ v) (a : State V I n)
    (y : Row I n) : G.kernel e (Function.update a v y) = G.kernel e a := by
  simp only [kernel,K,size,Function.update_of_ne (show (G.atEnd e true).1 ≠ v from h true),
    Function.update_of_ne (show (G.atEnd e false).1 ≠ v from h false)]
  rfl

omit [DecidableEq I] [DecidableEq E] in
theorem independent {L : Finset E} {v : V} (h : isolated G.ends L v) :
    P.Free v (G.weight L) :=
  fun a y =>
    have eq : (∏ e ∈ L, G.kernel e (Function.update a v y)) = ∏ e ∈ L, G.kernel e a :=
      prod_congr rfl fun e he => G.kernel_update (h e he) a y
    by rw [weight,weight,eq,mul_right_comm, P.base_free v a y,mul_right_comm]

omit [DecidableEq I] [DecidableEq V] in
theorem weight_insert {L : Finset E} {e : E} (he : e ∉ L) (b : Bool) :
    G.weight (insert e L) = fun a => G.weight L a * P.K (G.atEnd e (!b)) (G.atEnd e b) a :=
  funext fun a =>
    if ha : P.base a=0 then by simp [weight,ha]
    else
      have e' : G.kernel e a = P.K (G.atEnd e (!b)) (G.atEnd e b) a :=
        match b with
        | true => (G.linked e).flip ha
        | false => rfl
      by rw [weight,weight,prod_insert he,e',mul_comm (P.K ..),mul_assoc]

/-- Forest law with no positivity requirements on the group sizes. -/
theorem forest {L : Finset E} (h : Forest G.ends L) :
    (∑ a, G.weight L a) = 1 ∧ P.Marginal (G.weight L) ∧ Poly (G.ports L) (G.weight L) := by
  induction h with
  | empty =>
    have e : G.weight ∅ = P.base := funext fun a => by simp [weight]
    exact by rw [e, show G.ports ∅ = ∅ by simp [ports]]
             exact ⟨P.base_total, P.base_marginal, P.initial⟩
  | @add S e b _ he hi ih =>
    have h₀ := G.weight_valid S
    have h₁ := G.independent hi
    have H := G.swap e b
    have ht := H.integral h₀ h₁ (fun _ => 1) (fun _ _ => rfl)
    rw [G.weight_insert he b, G.ports_insert S e b]
    exact ⟨by simpa only [mul_one] using (ht.trans (by simpa using ih.1 : (∑ a, G.weight S a*1) = 1)),
      H.marginal h₀ h₁ ih.2.1,
      H.stable h₀ h₁ ih.2.2 (G.free_port he _) (G.isolated_freeAt hi)⟩

theorem forest_good {L : Finset E} (h : Forest G.ends L) :
    Binary.Good (expn (G.ports L)) (G.weight L) (P.index (G.ports L)) :=
  let ⟨h₀,h₁,h₂⟩ := G.forest h
  P.qualified (G.weight_nonneg L) h₀ h₁ h₂

end Links

end Margin.Sample
