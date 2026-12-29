module

public import CoverDefinitions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The indivisible-entry reduction in Section 7. -/
namespace OrderFour
open Margin Finset
set_option autoImplicit false

def params : List (ℕ × ℕ) :=
  (List.range 11).flatMap fun i =>
    (List.range (6*(i+1))).map fun j => (2*(i+1)+j,i+1)

/-- Entries are N, m, d, 10^6 A, and -10^6 A' in that order. -/
def exceptional : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4,2,2,26059,477385), (6,3,2,113101,312316), (9,3,3,9621,265719),
   (8,4,2,138781,288937), (12,4,3,26255,255764), (10,5,2,17811,266256)]

set_option maxRecDepth 5000 in
theorem table :
    params.length = 396 ∧ exceptional.length = 6 ∧
    (exceptional.map (fun t => (t.1,t.2.1))).Nodup ∧
    exceptional.all (fun ⟨n,m,d,u,v⟩ =>
      decide ((n,m) ∈ params ∧ 0 < d ∧ d ∣ n ∧ n/d ≤ 5 ∧ u < v)) = true := by
  decide +kernel

theorem parameter_iff (n m : ℕ) :
    (n,m) ∈ params ↔ 1 ≤ m ∧ m ≤ 11 ∧ 2*m ≤ n ∧ n < 8*m := by
  simp only [params, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨a,ha,b,hb,h⟩ => by omega, fun h => ⟨m-1, by omega, n-2*m, by omega, by omega⟩⟩

theorem another {n d : ℕ} {B : Fin 4 → Fin 4 → ℕ} (hB : hasMargins n B)
    (hd : d ∣ n) {r j : Fin 4} (hr : ¬d ∣ B r j) :
    ∃ i, i ≠ r ∧ ¬d ∣ B i j :=
  Classical.byContradiction fun h =>
    have divs : d ∣ ∑ i ∈ univ.erase r, B i j :=
      dvd_sum fun i hi => Classical.byContradiction fun bad =>
        h ⟨i, (mem_erase.mp hi).1, bad⟩
    have e := (sum_erase_add univ (fun i => B i j) (mem_univ r)).trans (hB.2 j)
    hr ((Nat.dvd_add_iff_right divs).mpr (e.symm ▸ hd))

/-- Reduction to the divisible matrices, assuming the two stated score
bounds. Scores are in millionths, so the data are natural numbers. -/
theorem indivisible {n m d u v : ℕ} (hc : (n,m,d,u,v) ∈ exceptional)
    {B : Fin 4 → Fin 4 → ℕ} (hB : hasMargins n B) (S : Fin 4 → ℝ)
    (h : ∀ i, S i ≤ u) (h' : ∀ i j, ¬d ∣ B i j → S i ≤ -(v:ℝ))
    (bad : ∃ i j, ¬d ∣ B i j) : ∑ i, S i < 0 :=
  have ht : (n,m) ∈ params ∧ 0 < d ∧ d ∣ n ∧ n/d ≤ 5 ∧ u < v :=
    of_decide_eq_true (List.all_eq_true.mp table.2.2.2 _ hc)
  let ⟨r,j,hr⟩ := bad
  let ⟨t,htr,htj⟩ := another hB ht.2.2.1 hr
  let s := (univ.erase r).erase t
  have hmem : t ∈ univ.erase r := mem_erase.mpr ⟨htr, mem_univ t⟩
  have hcard : s.card = 2 := by
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ r),
      card_univ, Fintype.card_fin]
  have hu : ∑ i ∈ s, S i ≤ ∑ _i ∈ s, (u:ℝ) := sum_le_sum fun i _ => h i
  have huv : (u:ℝ) < v := Nat.cast_lt.mpr ht.2.2.2.2
  have he₁ := sum_erase_add univ S (mem_univ r)
  have he₂ : ∑ i ∈ s, S i + S t = ∑ i ∈ univ.erase r, S i :=
    sum_erase_add _ S hmem
  by
    rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hu
    linarith only [he₁, he₂, huv, hu, h' r j hr, h' t j htj]

end OrderFour
