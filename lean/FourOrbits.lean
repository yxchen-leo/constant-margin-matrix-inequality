module

public import CrossEquality

@[expose] public section

/-! Exhaustive orbit coverage by adding one permutation layer at a time. -/
noncomputable section
namespace Margin.Orbit
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

abbrev Ix := Fin 4
abbrev Perm := Equiv.Perm Ix
variable {s m n d a b u v : ℕ} {B : Table 4}

def all4 (f : Ix → Bool) := f 0 && f 1 && f 2 && f 3

theorem all4_iff {f : Ix → Bool} : all4 f = true ↔ ∀ i, f i = true := by
  simp only [all4,Bool.and_eq_true]
  refine ⟨fun ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ i => ?_,fun h => ⟨⟨⟨h _,h _⟩,h _⟩,h _⟩⟩
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := (by decide : ∀ i : Ix, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i
  rcases hi with rfl|rfl|rfl|rfl <;> assumption

def perm (v : ℕ) (i : Ix) : Ix := ⟨(v >>> (2*i.val))%4,Nat.mod_lt _ (by decide)⟩

def good (v : ℕ) :=
  all4 fun i => all4 fun j => decide (perm v i = perm v j → i=j)

def invertible (v : ℕ) (hv : good v = true) : Perm :=
  Equiv.ofBijective (perm v) (Finite.injective_iff_bijective.mp
    (fun i j => of_decide_eq_true (all4_iff.mp (all4_iff.mp hv i) j)))

def codes : List ℕ :=
  [228, 180, 216, 120, 156, 108, 225, 177, 201, 57, 141, 45, 210, 114, 198, 54, 78, 30, 147, 99, 135, 39, 75, 27]

def lookup (i j k l : Ix) :=
  [i,j,k,l].Nodup → codes.any (fun v => decide
    (perm v 0=i ∧ perm v 1=j ∧ perm v 2=k ∧ perm v 3=l)) = true

theorem covered_codes : ∀ i j k l, lookup i j k l := by
  unfold lookup
  decide +kernel

theorem from_codes (p : Perm) : ∃ v ∈ codes, ∀ i, perm v i = p i := by
  have h := covered_codes (p 0) (p 1) (p 2) (p 3)
    (by simp [p.injective.eq_iff])
  obtain ⟨v,hv,he⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at he
  refine ⟨v,hv,?_⟩
  intro i
  obtain ⟨h₀,h₁,h₂,h₃⟩ := he
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := (by decide : ∀ i : Ix, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i
  rcases hi with rfl|rfl|rfl|rfl <;> assumption

def read (a : ℕ) (i j : Ix) := (a >>> (4*(4*i.val+j.val)))%16

def entry (d a : ℕ) (i j : Ix) := d * read a i j

def checkMove (ts : List ℕ) (a p w : ℕ) :=
  let b := w >>> 16
  let r := (w >>> 8)%256
  let c := w%256
  decide (b ∈ ts) && good r && good c && all4 (fun i => all4 fun j =>
    decide (read a i j + (if j=perm p i then 1 else 0) = read b (perm r i) (perm c j)))

def checkList {α β : Type} (xs : List α) (ys : List β) (g : α → β → Bool) :=
  decide (xs.length = ys.length) && (xs.zip ys).all (fun e => g e.1 e.2)

theorem get {α β : Type} {xs : List α} {ys : List β} {g : α → β → Bool}
    (hc : checkList xs ys g = true) {x : α} (hx : x ∈ xs) :
    ∃ y, g x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons i xs ih =>
    cases ys with
    | nil => simp [checkList] at hc
    | cons j ys =>
      simp [checkList] at hc
      rcases List.mem_cons.mp hx with rfl|ht
      · exact ⟨j,hc.2.1⟩
      exact ih (ys:=ys) (by simp [checkList,hc.1]; exact hc.2.2) ht

def transitions (us vs : List ℕ) (cert : List (List ℕ)) :=
  checkList us cert fun a ws => checkList codes ws (checkMove vs a)

theorem advance {us vs : List ℕ} {cert : List (List ℕ)}
    (hh : transitions us vs cert = true) (ha : a ∈ us) (p : Perm) :
    ∃ b ∈ vs, ∃ r c : Perm, ∀ i j, read a i j + scaled p 1 i j = read b (r i) (c j) := by
  obtain ⟨v,hv,he⟩ := from_codes p
  obtain ⟨ws,hws⟩ := get hh ha
  obtain ⟨w,hw⟩ := get hws hv
  simp only [checkMove,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hb,hr⟩,hc⟩,ht⟩ := hw
  refine ⟨_,hb,invertible _ hr,invertible _ hc,?_⟩
  intro i j
  have h := of_decide_eq_true (all4_iff.mp (all4_iff.mp ht i) j)
  rw [he] at h
  exact h

def Covers (s : ℕ) (us : List ℕ) : Prop :=
  ∀ B : Table 4, hasMargins s B → ∃ a ∈ us, ∃ r c : Perm, ∀ i j, B i j = read a (r i) (c j)

theorem zero : Covers 0 [0] := by
  intro B hb
  refine ⟨0,by simp,Equiv.refl _,Equiv.refl _,fun i j => ?_⟩
  simpa [read] using (Nat.eq_zero_of_le_zero (bound hb i j))

theorem next {us vs : List ℕ} {cert : List (List ℕ)}
    (hs : Covers s us) (hh : transitions us vs cert = true) : Covers (s+1) vs := by
  intro B hb
  obtain ⟨p,_,he⟩ := decompose hb
  let D : Table 4 := fun i j => ∑ t : Fin s, scaled (p t.succ) 1 i j
  have hd : hasMargins s D := by
    constructor
    · intro i
      unfold D
      rw [sum_comm]
      simp [fun t : Fin s => (scaled_mem (p t.succ) 1).1 i]
    · intro j
      unfold D
      rw [sum_comm]
      simp [fun t : Fin s => (scaled_mem (p t.succ) 1).2 j]
  obtain ⟨a,ha,r,c,hr⟩ := hs D hd
  let q := (r.symm.trans (p 0)).trans c
  obtain ⟨b,hb',r',c',ht⟩ := advance hh ha q
  refine ⟨b,hb',r.trans r',c.trans c',fun i j => ?_⟩
  rw [he,Fin.sum_univ_succ,add_comm]
  change D i j + _ = _
  rw [hr]
  simpa [q,scaled] using ht (r i) (c j)

variable {k : ℕ} {X Y : Table k}

theorem reindex {A : Box k m} (r c : Equiv.Perm (Fin k))
    (he : ∀ i j, X i j = Y (r i) (c j)) (ha : A ∈ lowerMatrices m Y) :
    (fun i j => A (r i) (c j)) ∈ lowerMatrices m X := by
  obtain ⟨⟨hr,hc⟩,hl⟩ := (legal_iff A).mp ha
  rw [legal_iff]
  exact ⟨⟨fun i => (Equiv.sum_comp c (fun j => (A (r i) j).val)).trans (hr _),
    fun j => (Equiv.sum_comp r (fun i => (A i (c j)).val)).trans (hc _)⟩,
    fun i j => (hl _ _).trans_eq (he i j).symm⟩

theorem eq_Z (m n : ℕ) (r c : Equiv.Perm (Fin k))
    (he : ∀ i j, X i j = Y (r i) (c j)) : Z m n X = Z m n Y := by
  have he' (i j) : Y i j = X (r.symm i) (c.symm j) := by simp [he]
  suffices h : W m n Y = W m n X by rw [Z,Z,h]
  apply sum_bij' (fun A _ i j => A (r i) (c j)) (fun A _ i j => A (r.symm i) (c.symm j))
    (fun _ => reindex r c he) (fun _ => reindex r.symm c.symm he')
    (fun A _ => by simp) (fun A _ => by simp)
  intro A _
  unfold mass
  simp only [he]
  symm
  exact (prod_congr rfl fun i _ =>
    Equiv.prod_comp c (fun j => localMass m n (Y (r i) j) (A (r i) j).val)).trans
      (Equiv.prod_comp r (fun i => ∏ j, localMass m n (Y i j) (A i j).val))

theorem classify {us : List ℕ} (hc : Covers s us) (hd : 0 < d)
    (hb : hasMargins (d*s) B) (he : ∀ i j, d ∣ B i j) :
    ∃ a ∈ us, ∃ r c : Perm, ∀ i j, B i j = entry d a (r i) (c j) := by
  let D := fun i j => B i j/d
  have ha (i j) : d*D i j = B i j := Nat.mul_div_cancel' (he i j)
  have hh : hasMargins s D := by
    constructor
    · intro i
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [mul_sum,sum_congr rfl (fun j _ => ha i j),hb.1]
    intro j
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [mul_sum,sum_congr rfl (fun i _ => ha i j),hb.2]
  obtain ⟨a,h,r,c,hu⟩ := hc D hh
  exact ⟨a,h,r,c,fun i j => (ha i j).symm.trans (congrArg (d*·) (hu i j))⟩

end Margin.Orbit
