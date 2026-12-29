module

public import LowerSums

@[expose] public section

/-! Sharpness witnesses. Exhaust all supported permutation layers only for a minimizer. -/
noncomputable section
namespace Margin.Orbit
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n d s a : ℕ} {B : Table 4}


def allowed (B : Table 4) := codes.filter fun v => all4 fun i => decide (0 < B i (perm v i))

def layers (B : Table 4) : ℕ → List (Table 4)
  | 0 => [fun _ _ => 0]
  | m+1 => (allowed B).flatMap fun v => (layers B m).map fun A i j =>
      (if j = perm v i then 1 else 0) + A i j

theorem from_layers (P : Fin m → Perm) (hp : ∀ t i, 0 < B i (P t i)) :
    (fun i j => ∑ t, scaled (P t) 1 i j) ∈ layers B m := by
  induction m with
  | zero => simp [layers]
  | succ m ih =>
    obtain ⟨v,hv,e⟩ := from_codes (P 0)
    have ht : v ∈ allowed B :=
      List.mem_filter.mpr ⟨hv, all4_iff.mpr fun i => decide_eq_true (by rw [e]; exact hp _ i)⟩
    rw [layers]
    refine List.mem_flatMap.mpr ⟨v,ht,List.mem_map.mpr ⟨_,
      ih (fun t => P t.succ) (fun _ _ => hp _ _),?_⟩⟩
    funext i j
    rw [Fin.sum_univ_succ]
    simp only [scaled,e]

theorem covers_layers {A : Box 4 m} (ha : A ∈ lowerMatrices m B) :
    entries A ∈ layers B m := by
  obtain ⟨h,h'⟩ := (legal_iff _).mp ha
  obtain ⟨P,hp,e⟩ := decompose h
  exact (show entries A = _ from funext fun i => funext fun j => e i j).symm ▸
    from_layers (B:=B) P (fun t i => (hp t i).trans_le (h' i _))

def exactTest (n : ℕ) (B : Table 4) (A : Box 4 m) :=
  decide (term n B A * ((n.choose m)^8 * prod4 (fun i => prod4 fun j =>
    (n-B i j).choose (m-(A i j).val))) =
      10000 * (n.choose m)^16 * prod4 (fun i => prod4 fun j => (B i j).choose (A i j).val))

theorem exact_term {A : Box 4 m} (hm : m ≤ n) (hb : hasMargins n B)
    (ha : A ∈ lowerMatrices m B) (ht : exactTest n B A = true) :
    (term n B A:ℚ) * reference 4 m n = 10000 * mass n B A := by
  have hd : 0 < (den n B A:ℚ) := Nat.cast_pos.mpr
    (prod_pos fun i _ => prod_pos fun j _ => positiveDenom hm hb ha i j)
  have he : term n B A * ((n.choose m)^8 * den n B A) =
      10000 * (n.choose m)^16 * num B A := by
    unfold exactTest at ht
    simpa only [num,den,Fin.prod_univ_four,prod4] using of_decide_eq_true ht
  have hv := congrArg (Nat.cast : ℕ → ℚ) he
  push_cast at hv
  rw [reference,mass_eq,weight_frac]
  apply mul_right_cancel₀ hd.ne'
  rw [mul_assoc, mul_assoc (10000:ℚ), mul_assoc _ (_ / _),div_mul_cancel₀ _ hd.ne']
  rwa [mul_assoc (10000:ℚ)] at hv

def below (B A : Table 4) := all4 fun i => all4 fun j => decide (A i j ≤ B i j)

def complete (m : ℕ) (B : Table 4) (xs : List (Box 4 m)) :=
  ((layers B m).filter (below B)).all fun C =>
    xs.any fun A => all4 fun i => all4 fun j => decide ((A i j).val = C i j)

theorem all_splits {xs : List (Box 4 m)} (h : complete m B xs = true)
    (hx : ∀ A ∈ xs, A ∈ lowerMatrices m B) : lowerMatrices m B = xs.toFinset := by
  apply Subset.antisymm
  · intro A ha
    have e : below B (entries A) = true := all4_iff.mpr fun i => all4_iff.mpr fun j =>
      decide_eq_true (((legal_iff A).mp ha).2 i j)
    obtain ⟨D,hd,he⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp h (entries A) (List.mem_filter.mpr ⟨covers_layers ha,e⟩))
    have hh : D = A := funext fun i => funext fun j =>
      Fin.ext (of_decide_eq_true (all4_iff.mp (all4_iff.mp he i) j))
    exact List.mem_toFinset.mpr (hh ▸ hd)
  exact fun _ ha => hx _ (List.mem_toFinset.mp ha)

def attains (m n : ℕ) (B : Table 4) (ws : List ℕ) :=
  let xs := ws.map (decode m)
  sufficient m n B ws && complete m B xs && xs.all (exactTest n B) &&
    decide ((xs.map (term n B)).sum = target n)

theorem exact_sum {ws : List ℕ} (hm : m ≤ n) (hb : hasMargins n B)
    (h : attains m n B ws = true) : Z m n B = (target n:ℚ)/10000 := by
  let xs := ws.map (decode m)
  simp only [attains,sufficient,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv,hn⟩,_⟩,hc⟩,he⟩,ht⟩ := h
  have hd : xs.Nodup := List.Nodup.of_map idBox
    (List.nodup_iff_pairwise_ne.mpr (hn.pairwise.imp (fun h => ne_of_lt h)))
  have hx : ∀ A ∈ xs, A ∈ lowerMatrices m B := fun _ ha => valid_iff.mp (List.all_eq_true.mp hv _ ha)
  have hs : (xs.map fun A => (term n B A:ℚ) * reference 4 m n).sum =
      (xs.map fun A => 10000 * mass n B A).sum :=
    congrArg List.sum (List.map_congr_left fun A ha =>
      exact_term hm hb (hx A ha) (List.all_eq_true.mp he _ ha))
  rw [List.sum_map_mul_right,List.sum_map_mul_left] at hs
  have ht' : (xs.map fun A => (term n B A:ℚ)).sum = (target n:ℚ) :=
    by simp only [xs,← ht,Nat.cast_list_sum,List.map_map,Function.comp_def]
  rw [ht'] at hs
  rw [Z,div_eq_div_iff (ref_pos hm _).ne' (by norm_num : (10000:ℚ) ≠ 0),
    W,all_splits hc hx,List.sum_toFinset _ hd,mul_comm _ (10000:ℚ)]
  exact hs.symm

def domain (m n d : ℕ) := {q : ℚ | ∃ B : Table 4, hasMargins n B ∧
  (∀ i j, d ∣ B i j) ∧ 1 < Z m n B ∧ q = Z m n B}

theorem attained {ws : List ℕ} (hm : m ≤ n) (hb : hasMargins n (entry d a))
    (ha : attains m n (entry d a) ws = true) :
    (target n:ℚ)/10000 ∈ domain m n d :=
  have he := exact_sum hm hb ha
  ⟨entry d a,hb,fun _ _ => dvd_mul_right _ _,
    (target_gt n).trans_eq he.symm,he.symm⟩

theorem least_of_list {us : List ℕ} {cert : List (List ℕ)}
    (hs : Covers s us) (hen : n=d*s) (hd : 0 < d)
    (hx : checkList us cert (check m n d) = true) (hm : m ≤ n) (hn : 0 < n)
    (ha : (target n:ℚ)/10000 ∈ domain m n d) :
    IsLeast (domain m n d) ((target n:ℚ)/10000) := by
  refine ⟨ha,?_⟩
  rintro _ ⟨B,hb,hv,hl,rfl⟩
  apply sound hs hen hd hx hm hn hb hv
  rintro ⟨p,rfl⟩
  exact hl.ne' (Z_perm hm p)

theorem witness4 : (target 4:ℚ)/10000 ∈ domain 2 4 2 :=
  attained (a:=0x11001102002000) (ws:=[
    0x2002002002000, 0x11001102002000, 0x20000202002000]) (by decide)
    (by unfold hasMargins; decide +kernel) (by decide +kernel)

theorem witness6 : (target 6:ℚ)/10000 ∈ domain 3 6 2 :=
  attained (a:=0x12002103003000) (ws:=[
    0x3003003003000, 0x12002103003000, 0x21001203003000]) (by decide)
    (by unfold hasMargins; decide +kernel) (by decide +kernel)

theorem witness9 : (target 9:ℚ)/10000 ∈ domain 3 9 3 :=
  attained (a:=0x12011102103000) (ws:=[
    0x3003003003000, 0x3012002103000, 0x3021001203000,
    0x3030000303000, 0x12002103003000, 0x12011102103000,
    0x12020101203000, 0x21001203003000, 0x21010202103000,
    0x30000303003000]) (by decide)
    (by unfold hasMargins; decide +kernel) (by decide +kernel)

theorem witness8 : (target 8:ℚ)/10000 ∈ domain 4 8 2 :=
  attained (a:=0x13003104004000) (ws:=[
    0x4004004004000, 0x13003104004000, 0x22002204004000]) (by decide)
    (by unfold hasMargins; decide +kernel) (by decide +kernel)

theorem witness12 : (target 12:ℚ)/10000 ∈ domain 4 12 3 :=
  attained (a:=0x13003104004000) (ws:=[
    0x4004004004000, 0x13003104004000, 0x22002204004000,
    0x31001304004000]) (by decide)
    (by unfold hasMargins; decide +kernel) (by decide +kernel)

theorem witness10 : (target 10:ℚ)/10000 ∈ domain 5 10 2 :=
  attained (a:=0x14004105005000) (ws:=[
    0x5005005005000, 0x14004105005000, 0x23003205005000]) (by decide)
    (by unfold hasMargins; decide +kernel) (by decide +kernel)

end Margin.Orbit
