module

public import FourOrbits

@[expose] public section

/-! Integer lower sums for selected, distinct splits. Neither completeness
of the selected splits nor correctness of the external search is assumed. -/
noncomputable section
namespace Margin.Orbit
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n d a : ℕ} {B : Table 4}

section
variable {k : ℕ} {X : Table k} {A : Box k m}

def num (X : Table k) (A : Box k m) :=
  ∏ i, ∏ j, (X i j).choose (A i j).val

def den (n : ℕ) (X : Table k) (A : Box k m) :=
  ∏ i, ∏ j, (n-X i j).choose (m-(A i j).val)

def rounded (n : ℕ) (X : Table k) (A : Box k m) :=
  (10000 * (n.choose m)^(k*k) * num X A) / ((n.choose m)^(2*k)*den n X A)

theorem weight_frac (n : ℕ) (X : Table k) (A : Box k m) :
    weight m n X A = (num X A:ℚ) / (den n X A:ℚ) := by
  simp only [weight,num,den,Nat.cast_prod,prod_div_distrib]

theorem rounded_le (hm : m ≤ n) (hb : hasMargins n X) (ha : A ∈ lowerMatrices m X) :
    (rounded n X A:ℚ) * reference k m n ≤ 10000 * mass n X A := by
  have hd : 0 < (den n X A:ℚ) := Nat.cast_pos.mpr
    (prod_pos fun i _ => prod_pos fun j _ => positiveDenom hm hb ha i j)
  have he : rounded n X A * ((n.choose m)^(2*k)*den n X A) ≤
      10000 * (n.choose m)^(k*k)*num X A := Nat.div_mul_le_self _ _
  have ht := Nat.cast_le (α:=ℚ) |>.mpr he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow] at ht
  rw [reference,mass_eq,weight_frac]
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc, mul_assoc (10000:ℚ),mul_assoc _ (_ / _),div_mul_cancel₀ _ hd.ne']
  linarith only [ht]

theorem lower_bound {q : ℕ} (hm : m ≤ n) (hb : hasMargins n X) {xs : List (Box k m)}
    (hl : ∀ A ∈ xs, A ∈ lowerMatrices m X) (hd : xs.Nodup)
    (hh : q ≤ (xs.map (rounded n X)).sum) : (q:ℚ)/10000 ≤ Z m n X := by
  have h : xs.toFinset ⊆ lowerMatrices m X := fun _ ha => hl _ (List.mem_toFinset.mp ha)
  have ht := sum_le_sum_of_subset_of_nonneg (f:=mass n X) h (fun _ ha _ =>
    (mass_pos hm hb ha).le)
  rw [List.sum_toFinset _ hd] at ht
  have hr := ref_pos hm k
  have hs := List.sum_le_sum (l:=xs) (f:=fun A => (rounded n X A:ℚ) * reference k m n)
    (g:=fun A => 10000*mass n X A) fun _ ha => rounded_le hm hb (hl _ ha)
  rw [List.sum_map_mul_left,List.sum_map_mul_right] at hs
  have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hh) hr.le
  rw [Nat.cast_list_sum,List.map_map] at hu
  rw [Z,le_div_iff₀ hr,W,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℚ)<10000)]
  change (q:ℚ) * reference k m n ≤ (xs.map fun A => (rounded n X A:ℚ)).sum * _ at hu
  linarith only [ht,hs,hu]

theorem lower_sum (hm : m ≤ n) (hb : hasMargins n X) {xs : List (Box k m)}
    (hl : ∀ A ∈ xs, A ∈ lowerMatrices m X) (hd : xs.Nodup)
    (hh : 10000 < (xs.map (rounded n X)).sum) : 1 < Z m n X :=
  lt_of_lt_of_le (by norm_num : (1:ℚ) < (↑(10001:ℕ):ℚ)/10000)
    (lower_bound hm hb hl hd hh)

end

def target (n : ℕ) := if n = 9 then 38220 else if n = 12 then 40000 else 30000

theorem target_gt (n : ℕ) : 1 < (target n:ℚ)/10000 := by
  unfold target
  split_ifs <;> norm_num

def prod4 (f : Ix → ℕ) := f 0 * f 1 * f 2 * f 3

def sum4 (f : Ix → ℕ) := f 0 + f 1 + f 2 + f 3

def idBox (A : Box 4 m) :=
  sum4 fun i => sum4 fun j => (A i j).val * 2^(4*(4*i.val+j.val))

def decode (m a : ℕ) : Box 4 m :=
  fun i j => ⟨read a i j % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def valid (B : Table 4) (A : Box 4 m) :=
  all4 fun i => decide (sum4 (fun j => (A i j).val) = m ∧ sum4 (fun j => (A j i).val) = m) &&
    all4 fun j => decide ((A i j).val ≤ B i j)

def term (n : ℕ) (B : Table 4) (A : Box 4 m) :=
  let top := prod4 fun i => prod4 fun j => (B i j).choose (A i j).val
  let bottom := prod4 fun i => prod4 fun j => (n-B i j).choose (m-(A i j).val)
  10000 * (n.choose m)^16 * top / ((n.choose m)^8 * bottom)

theorem valid_iff {A : Box 4 m} : valid B A = true ↔ A ∈ lowerMatrices m B := by
  simp only [valid,all4_iff,Bool.and_eq_true,decide_eq_true_eq,legal_iff,hasMargins,
    entries,sum4,Fin.sum_univ_four]
  exact ⟨fun h => ⟨⟨fun i => (of_decide_eq_true (h i).1).1,
    fun j => (of_decide_eq_true (h j).1).2⟩,fun i => (h i).2⟩,
    fun h i => ⟨decide_eq_true ⟨h.1.1 i,h.1.2 i⟩,h.2 i⟩⟩

theorem term_eq (n : ℕ) (B : Table 4) : (term (m:=m) n B) = rounded n B := by
  funext A
  simp only [term,prod4,rounded,num,den,Fin.prod_univ_four]

def pure (n : ℕ) (B : Table 4) :=
  all4 fun i => all4 fun j => decide (B i j = 0 ∨ B i j=n)

def sufficient (m n : ℕ) (B : Table 4) (ws : List ℕ) :=
  let xs := ws.map (decode m)
  xs.all (valid B) && decide ((xs.map idBox).IsChain (· < ·)) &&
    decide (target n ≤ (xs.map (term n B)).sum)

def check (m n d a : ℕ) (ws : List ℕ) :=
  pure n (entry d a) || sufficient m n (entry d a) ws

theorem sufficient_bound {ws : List ℕ} (hm : m ≤ n) (hb : hasMargins n B)
    (hx : sufficient m n B ws = true) : (target n:ℚ)/10000 ≤ Z m n B := by
  simp only [sufficient,Bool.and_eq_true,decide_eq_true_eq,term_eq] at hx
  exact lower_bound hm hb (xs:=ws.map (decode m))
    (fun _ h => valid_iff.mp (List.all_eq_true.mp hx.1.1 _ h))
    (List.Nodup.of_map idBox (List.nodup_iff_pairwise_ne.mpr
      (hx.1.2.pairwise.imp (fun h => ne_of_lt h)))) hx.2

theorem sound {us : List ℕ} {cert : List (List ℕ)} {s : ℕ}
    (hs : Covers s us) (hen : n=d*s) (hd : 0 < d)
    (hx : checkList us cert (check m n d) = true)
    (hm : m ≤ n) (hn : 0 < n) (hb : hasMargins n B) (hdv : ∀ i j, d ∣ B i j)
    (hB : ¬ ∃ p, B = scaled p n) : (target n:ℚ)/10000 ≤ Z m n B := by
  obtain ⟨a,ha,r,c,he⟩ := classify hs hd (B:=B) (hen ▸ hb) hdv
  obtain ⟨ws,hw⟩ := get hx ha
  rcases Bool.or_eq_true _ _ |>.mp hw with hw|hw
  · obtain ⟨e,hp,ht⟩ := mixed hn hb hB
    have h := of_decide_eq_true (all4_iff.mp (all4_iff.mp hw (r e.1)) (c e.2))
    rw [← he] at h
    exact (h.elim hp.ne' ht.ne).elim
  have hc : hasMargins n (entry d a) := by
    constructor
    · intro i
      have h := hb.1 (r.symm i)
      simp only [he,Equiv.apply_symm_apply] at h
      exact (Equiv.sum_comp c _).symm.trans h
    intro j
    have h := hb.2 (c.symm j)
    simp only [he,Equiv.apply_symm_apply] at h
    exact (Equiv.sum_comp r _).symm.trans h
  rw [eq_Z m n r c he]
  exact sufficient_bound hm hc hw

end Margin.Orbit
