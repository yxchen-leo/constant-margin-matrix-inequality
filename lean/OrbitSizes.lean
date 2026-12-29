module

public import LowerSums

@[expose] public section

/-! A row invariant and stabilizer counts for independent row and column permutations. -/
noncomputable section
namespace Margin.Orbit
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n d s a : ℕ} {B : Table 4}


abbrev Pair := Perm × Perm

def shift (B : Table 4) (p : Pair) (i j : Ix) := B (p.1 i) (p.2 j)

def orbit (B : Table 4) := univ.image (shift B)

def fixed (B : Table 4) := univ.filter fun p => shift B p = B

theorem shifts (B : Table 4) (p q : Pair) :
    shift (shift B p) q = shift B (p*q) := rfl

theorem identity (B : Table 4) : shift B 1 = B := rfl

theorem here (B : Table 4) : B ∈ orbit B := mem_image.mpr ⟨1,mem_univ _,rfl⟩

theorem back {p : Pair} {A : Table 4} (h : shift B p = A) : shift A p⁻¹ = B := by
  rw [← h,shifts,mul_inv_cancel,identity]

theorem same_orbit {A : Table 4} (h : A ∈ orbit B) : orbit A = orbit B := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  ext D
  constructor
  · intro hd
    obtain ⟨q,_,e⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨p*q,mem_univ _,e⟩
  intro hd
  obtain ⟨q,_,e⟩ := mem_image.mp hd
  exact mem_image.mpr ⟨p⁻¹*q,mem_univ _,by rw [shifts,mul_inv_cancel_left,e]⟩

theorem multiplicity (p : Pair) :
    (univ.filter fun q => shift B q = shift B p).card = (fixed B).card := by
  refine card_bij' (fun q _ => q*p⁻¹) (fun q _ => q*p) ?_ ?_
    (fun q _ => inv_mul_cancel_right q p) (fun q _ => mul_inv_cancel_right q p)
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _, by rw [← shifts,(mem_filter.mp hq).2,shifts,
      mul_inv_cancel,identity]⟩
  intro q hq
  exact mem_filter.mpr ⟨mem_univ _, by rw [← shifts,(mem_filter.mp hq).2]⟩

theorem orbit_card (B : Table 4) : (orbit B).card = 576 / (fixed B).card := by
  have h : Set.MapsTo (shift B) (univ : Finset Pair) (orbit B) := fun _ _ =>
    mem_image_of_mem _ (mem_univ _)
  have e := card_eq_sum_card_fiberwise h
  have hu : (univ : Finset Pair).card = 576 := by
    simp [Pair,Perm,Ix,Fintype.card_perm,Nat.factorial]
  rw [hu, sum_eq_card_nsmul (b:=(fixed B).card) (by
    intro D hd
    obtain ⟨p,_,rfl⟩ := mem_image.mp hd
    exact multiplicity p),smul_eq_mul] at e
  have hp : 0 < (fixed B).card := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [e,Nat.mul_div_cancel _ hp]

def swapOf (v : ℕ) : Perm := if h : good v then invertible v h else 1

theorem swap_eq {v : ℕ} (hv : v ∈ codes) : ⇑(swapOf v) = perm v := by
  have h : good v = true := List.all_eq_true.mp (by decide +kernel : codes.all good = true) _ hv
  rw [swapOf,dite_eq_left h]
  rfl

theorem all_swaps : codes.toFinset.image swapOf = univ :=
  eq_univ_of_forall fun p =>
    let ⟨v,hv,h⟩ := from_codes p
    mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,Equiv.Perm.ext fun i => by rw [swap_eq hv]; exact h i⟩

theorem sum_swaps (f : Perm → ℕ) :
    (∑ p, f p) = (codes.map (fun v => f (swapOf v))).sum := by
  have hd : codes.Nodup := by decide +kernel
  have hi : Set.InjOn swapOf ↑codes.toFinset := by
    rw [← card_image_iff,all_swaps,List.toFinset_card_of_nodup hd]
    simp [codes,Perm,Ix,Fintype.card_perm,Nat.factorial]
  rw [← all_swaps,sum_image hi,List.sum_toFinset _ hd]

/-- One inexpensive row-permutation invariant. Its ability to
distinguish the finitely many orbits is itself tested. -/
def energy (B : Table 4) :=
  sum4 fun i => (512*B i 0 + 64*B i 1 + 8*B i 2 + B i 3)^3

def rotated (B : Table 4) (c : Perm) := energy (shift B (1,c))

def score (a c : ℕ) := energy (fun i j => read a i (perm c j))

theorem invariant (B : Table 4) (r c : Perm) :
    energy (shift B (r,c)) = rotated B c := by
  have he := Equiv.sum_comp r (fun i =>
    (512*B i (c 0) + 64*B i (c 1) + 8*B i (c 2) + B i (c 3))^3)
  simp only [Fin.sum_univ_four] at he
  exact he

theorem rot_score {c : ℕ} (a : ℕ) (hc : c ∈ codes) :
    rotated (read a) (swapOf c) = score a c := by
  unfold rotated energy shift score
  simp only [swap_eq hc]
  rfl

def key (a : ℕ) := (codes.map fun c => (score a c)^3).sum

theorem key_eq (a : ℕ) : key a = ∑ c : Perm, (rotated (read a) c)^3 := by
  rw [sum_swaps]
  exact congrArg List.sum (List.map_congr_left fun c hc =>
    congrArg (·^3) (rot_score a hc).symm)

theorem separated {b : ℕ} (he : orbit (read a) = orbit (read b)) : key a = key b := by
  have hm := here (read a)
  rw [he] at hm
  obtain ⟨⟨r,c⟩,_,e⟩ := mem_image.mp hm
  rw [key_eq,key_eq,← e]
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun t => ?_
  have h : rotated (shift (read b) (r,c)) t = rotated (read b) (c*t) :=
    invariant (read b) r (c*t)
  exact congrArg (·^3) h

def fixes (a r c : ℕ) :=
  all4 fun i => all4 fun j => decide (read a (perm r i) (perm c j) = read a i j)

def sizeByCode (a : ℕ) :=
  576 / (codes.map fun c => if score a c = energy (read a)
    then (codes.map fun r => if fixes a r c then 1 else 0).sum else 0).sum

theorem by_code (a : ℕ) : (orbit (read a)).card = sizeByCode a := by
  rw [orbit_card, sizeByCode]
  refine congrArg (fun t : ℕ => 576 / t) ?_
  have e (B : Table 4) : (fixed B).card =
      ∑ p : Pair, if shift B p = B then 1 else 0 := by rw [sum_boole]; rfl
  rw [e,Fintype.sum_prod_type,sum_comm,sum_swaps]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  split
  · rw [sum_swaps]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    simp only [fixes,all4_iff,decide_eq_true_eq,funext_iff,shift,swap_eq hr,swap_eq hc]
  next h =>
    apply sum_eq_zero
    intro r _
    exact ite_eq_right fun hh =>
      h ((rot_score a hc).symm.trans ((invariant (read a) r (swapOf c)).symm.trans
        (congrArg energy hh)))

end Margin.Orbit
