module

public import OrbitSizes

@[expose] public section

/-! Verify orbit representatives and convert orbit lists to labelled counts. -/
noncomputable section
namespace Margin.Orbit
open Finset Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n d s a : ℕ} {B : Table 4}
variable {xs : List ℕ} {b : ℕ}

def balanced (s a : ℕ) :=
  all4 fun i => decide (sum4 (read a i) = s ∧ sum4 (fun j => read a j i) = s)

def census (s : ℕ) (xs : List ℕ) (lab orbs : ℕ) (values : List ℕ) :=
  (xs.map key == values) && decide values.Nodup && xs.all (balanced s) &&
    decide ((xs.map sizeByCode).sum = lab ∧ xs.length = orbs)

theorem no_repeats (hn : (xs.map key).Nodup) :
    xs.Nodup ∧ Set.InjOn key ↑xs.toFinset := by
  have h' := List.Nodup.of_map key hn
  have he : xs.toFinset.image key = (xs.map key).toFinset := by ext; simp
  exact ⟨h',card_image_iff.mp (by
    rw [he, List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup h', List.length_map])⟩

def tables (s : ℕ) : Finset (Table 4) := (matrices 4 s).image entries

theorem belongs : B ∈ tables s ↔ hasMargins s B := by
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    exact (mem_matrices _).mp ha
  intro hb
  let A : Box 4 s := fun i j => ⟨B i j,Nat.lt_succ_of_le (bound hb i j)⟩
  exact mem_image.mpr ⟨A,(mem_matrices A).mpr hb,rfl⟩

theorem family (h : Covers s xs) (hb : xs.all (balanced s) = true) :
    tables s = xs.toFinset.biUnion (fun a => orbit (read a)) := by
  ext B
  rw [belongs,mem_biUnion]
  constructor
  · intro hm
    obtain ⟨a,ha,r,c,e⟩ := h B hm
    exact ⟨a,List.mem_toFinset.mpr ha,mem_image.mpr
      ⟨(r,c),mem_univ _,(funext fun i => funext fun j => e i j).symm⟩⟩
  rintro ⟨a,ha,hu⟩
  obtain ⟨⟨r,c⟩,_,rfl⟩ := mem_image.mp hu
  have he (i : Ix) : (∑ j, read a i j) = s ∧ (∑ j, read a j i) = s := by
    simp only [Fin.sum_univ_four]
    exact of_decide_eq_true (all4_iff.mp
      (List.all_eq_true.mp hb _ (List.mem_toFinset.mp ha)) i)
  exact ⟨fun i => (Equiv.sum_comp c (read a (r i))).trans (he _).1,
    fun j => (Equiv.sum_comp r (fun i => read a i (c j))).trans (he _).2⟩

theorem count_tables {u v : ℕ} {keys : List ℕ} (h : Covers s xs) (ht : census s xs u v keys = true) :
    (tables s).card = u ∧ ((tables s).image orbit).card = v := by
  simp only [census,Bool.and_eq_true,decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨heq,hd⟩,hb⟩,hu,hv⟩ := ht
  obtain ⟨hn,hi⟩ := no_repeats (heq.symm ▸ hd : (xs.map key).Nodup)
  let f := fun a => orbit (read a)
  have hin : Set.InjOn f ↑xs.toFinset := fun _ ha _ hb h =>
    hi ha hb (separated h)
  have dis : (↑xs.toFinset : Set ℕ).PairwiseDisjoint f := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun C ha' hb' => ne (hin ha hb
      ((same_orbit ha').symm.trans (same_orbit hb')))
  have he : tables s = xs.toFinset.biUnion f := family h hb
  have he' : (tables s).image orbit = xs.toFinset.image f := by
    rw [he]
    ext S
    constructor
    · intro hS
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hS
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hB
      exact mem_image.mpr ⟨a,ha,(same_orbit ha').symm⟩
    intro hS
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    exact mem_image.mpr ⟨read a,mem_biUnion.mpr ⟨a,ha,here _⟩,rfl⟩
  rw [he',card_image_iff.mpr hin,List.toFinset_card_of_nodup hn,he,
    card_biUnion dis,List.sum_toFinset _ hn]
  exact ⟨(congrArg List.sum (List.map_congr_left fun _ _ => by_code _)).trans hu,hv⟩

def divisible (n d : ℕ) := (tables n).filter fun B => ∀ i j, d ∣ B i j

def counts (n d : ℕ) := ((divisible n d).card,((divisible n d).image orbit).card)

def dilate (d : ℕ) (B : Table 4) (i j : Ix) := d * B i j

theorem scale_census {u v : ℕ} {keys : List ℕ} (h : Covers s xs) (ht : census s xs u v keys = true)
    (hd : 0 < d) :
    counts (d*s) d = (u,v) := by
  have inj : Function.Injective (dilate d) := fun A B e => funext fun i => funext fun j =>
    Nat.eq_of_mul_eq_mul_left hd (congrFun (congrFun e i) j)
  have he : divisible (d*s) d = (tables s).image (dilate d) := by
    ext B
    rw [divisible,mem_filter,belongs,mem_image]
    constructor
    · rintro ⟨hb,hdv⟩
      obtain ⟨a,ha,r,c,e⟩ := classify h hd hb hdv
      let C := shift (read a) (r,c)
      have ec : dilate d C = B := (funext fun i => funext fun j => e i j).symm
      have hh (i j) : d * C i j = B i j := congrFun (congrFun ec i) j
      exact ⟨C,belongs.mpr ⟨fun i => Nat.eq_of_mul_eq_mul_left hd
        (by rw [mul_sum,sum_congr rfl (fun j _ => hh i j),hb.1]),
        fun j => Nat.eq_of_mul_eq_mul_left hd
          (by rw [mul_sum,sum_congr rfl (fun i _ => hh i j),hb.2])⟩, ec⟩
    rintro ⟨C,hC,rfl⟩
    have hb := belongs.mp hC
    refine ⟨⟨fun i => ?_,fun j => ?_⟩,fun _ _ => dvd_mul_right _ _⟩
    · simp only [dilate,← mul_sum,hb.1]
    · simp only [dilate,← mul_sum,hb.2]
  have he' : ((tables s).image (dilate d)).image orbit =
      ((tables s).image orbit).image (image (dilate d)) := by
    rw [image_image,image_image]
    refine image_congr fun B _ => ?_
    simp only [Function.comp_apply,orbit,image_image]
    rfl
  obtain ⟨h₁,h₂⟩ := count_tables h ht
  rw [counts,he,he',card_image_of_injective _ inj,card_image_of_injective _
    (image_injective inj),h₁,h₂]

end Margin.Orbit
