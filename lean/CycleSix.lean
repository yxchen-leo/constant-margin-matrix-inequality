module

public import SelectForest

@[expose] public section

/-! A six-edge subgraph on the six vertices has at least four possible
reserved edges when every vertex occurs. We reason by minimal dependence. -/
noncomputable section
namespace Margin.Three
open Finset Cross Sample Board Sparse
set_option autoImplicit false
set_option maxHeartbeats 750000

abbrev I := Fin 3
abbrev Edge := Cell 3
variable {m n t : ℕ} {B : Table 3} {e : Edge} {F C G : Finset Edge}

theorem box_le (T : Finset Edge) : 4*T.card ≤ (nodes ends T).card^2 := by
  have h := (card_le_card (inside_box T)).trans_eq (card_product _ _)
  rw [nodes_eq,card_disjSum]
  have hh (a b z : ℕ) (ht : z ≤ a*b) : 4*z ≤ (a+b)^2 := by
    have h₁ : (z:ℤ) ≤ (a:ℤ)*b := by exact_mod_cast ht
    exact_mod_cast (show 4*(z:ℤ) ≤ ((a:ℤ)+b)^2 by nlinarith [sq_nonneg ((a:ℤ)-b)])
  exact hh _ _ _ h

theorem four_le (hc : C.Nonempty) (h : (nodes ends C).card ≤ C.card) : 4 ≤ C.card := by
  have hp := card_pos.mpr hc
  have ht := (box_le C).trans (Nat.pow_le_pow_left h 2)
  by_contra! he
  nlinarith

theorem weak (h : G.card = 6) (hv : (nodes ends G).card = 6) :
    ∀ T ⊆ G, T.card ≤ (nodes ends T).card := by
  intro T ht
  have hh := card_le_card ht
  rcases hh.eq_or_lt with he|he
  · rw [eq_of_subset_of_card_le ht he.ge,h,hv]
  by_contra! hx
  have h₁ := box_le T
  have h₂ : (nodes ends T).card ≤ 4 := by omega
  nlinarith

def Circuit (C : Finset Edge) : Prop :=
  C.Nonempty ∧ (nodes ends C).card = C.card ∧
    ∀ T ⊂ C, T.Nonempty → T.card < (nodes ends T).card

theorem cycle (h : G.card = 6) (hv : (nodes ends G).card = 6) :
    ∃ C ⊆ G, Circuit C := by
  classical
  let box := G.powerset.filter (fun T => T.Nonempty ∧ (nodes ends T).card = T.card)
  have ht : G ∈ box := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    card_pos.mp (by omega),hv.trans h.symm⟩
  obtain ⟨C,hc,hm⟩ := exists_min_image box card ⟨G,ht⟩
  obtain ⟨hh,he,hd⟩ := mem_filter.mp hc
  have hs := mem_powerset.mp hh
  refine ⟨C,hs,he,hd,?_⟩
  intro T ht' hne
  have hs' := ht'.1.trans hs
  refine lt_of_le_of_ne (weak h hv _ hs') ?_
  intro hx
  exact (card_lt_card ht').not_ge (hm T (mem_filter.mpr
    ⟨mem_powerset.mpr hs',hne,hx.symm⟩))

theorem reserve (h : G.card = 6) (hv : (nodes ends G).card = 6)
    (hs : C ⊆ G) (hc : Circuit C) (he : e ∈ C) : Forest ends (G.erase e) := by
  apply peel
  intro D hd hne
  by_contra! hbad
  have hd' := hd.trans (erase_subset e G)
  have hu := weak h hv _ (union_subset hs hd')
  have ht := (card_le_card (union_subset hs hd')).trans_eq h
  have h₁ := four_le hc.1 hc.2.1.le
  have h₂ := four_le hne hbad
  have h₃ := card_union_add_card_inter C D
  have h₄ := card_union_add_card_inter (nodes ends C) (nodes ends D)
  have h₅ : C ∩ D ⊂ C :=
    (ssubset_iff_of_subset inter_subset_left).mpr ⟨e,he,fun hv' =>
      (mem_erase.mp (hd (mem_inter.mp hv').2)).1 rfl⟩
  have h₆ := hc.2.2 _ h₅ (card_pos.mp (by omega))
  have h₇ : nodes ends (C ∩ D) ⊆ nodes ends C ∩ nodes ends D :=
    subset_inter (nodes_mono inter_subset_left) (nodes_mono inter_subset_right)
  have h₈ := h₆.trans_le (card_le_card h₇)
  rw [nodes_union] at hu
  have h₉ := hc.2.1
  omega

theorem neighbor (hc : Circuit C) (he : e ∈ C) :
    ∃ f ∈ C, f.1=e.1 ∧ f.2 ≠ e.2 := by
  have ht := four_le hc.1 hc.2.1.le
  have hh := card_erase_of_mem he
  have hv := hc.2.2 _ (erase_ssubset he) (card_pos.mp (by omega))
  have he' := hc.2.1
  have hm : nodes ends (C.erase e) = nodes ends C :=
    eq_of_subset_of_card_le (nodes_mono (erase_subset _ _)) (by omega)
  obtain ⟨f,hf,b,hb⟩ := mem_nodes.mp (hm.symm ▸ incident (x:=ends) he true :
    ends e true ∈ nodes ends (C.erase e))
  cases b
  · simp [ends,side,left,right] at hb
  have hx : e.1=f.1 := Sum.inl.inj hb
  exact ⟨f,(mem_erase.mp hf).2,hx.symm,fun h => (mem_erase.mp hf).1 (Prod.ext hx.symm h)⟩

def val (B : Table 3) (e : Edge) := B e.1 e.2

def diag : Finset Edge := univ.image (fun i : I => (i,i))

theorem diag_card : diag.card = 3 := by
  rw [diag,card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).1)]
  exact Fintype.card_fin _

theorem diag_nodes : (nodes ends diagᶜ).card = 6 := by
  have h (i : I) : ∃ j : I, i ≠ j :=
    (by decide : ∀ i : I, ∃ j : I, i ≠ j) i
  have h₁ : diagᶜ.image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,hj⟩ := h i
    exact mem_image.mpr ⟨(i,j),by simp [diag,hj],rfl⟩
  have h₂ : diagᶜ.image Prod.snd = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨j,hj⟩ := h i
    exact mem_image.mpr ⟨(j,i),by simp [diag,hj.symm],rfl⟩
  rw [nodes_eq,h₁,h₂,card_disjSum]
  simp

theorem sum_nodes (h : hasMargins n B) (hs : ∑ e ∈ F, val B e < n) :
    (nodes ends Fᶜ).card = 6 := by
  have h₁ : Fᶜ.image Prod.fst = univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hx
    have hh : univ.image (fun j : I => (i,j)) ⊆ F := by
      intro e he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact by_contra fun hj => hx (mem_image.mpr ⟨(i,j),mem_compl.mpr hj,rfl⟩)
    have hh' := (sum_le_sum_of_subset (f:=val B) hh).trans_lt hs
    rw [sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).2)] at hh'
    exact (h.1 i).not_lt hh'
  have h₂ : Fᶜ.image Prod.snd = univ := by
    apply eq_univ_of_forall
    intro j
    by_contra hx
    have hh : univ.image (fun i : I => (i,j)) ⊆ F := by
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact by_contra fun hi => hx (mem_image.mpr ⟨(i,j),mem_compl.mpr hi,rfl⟩)
    have hh' := (sum_le_sum_of_subset (f:=val B) hh).trans_lt hs
    rw [sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).1)] at hh'
    exact (h.2 j).not_lt hh'
  rw [nodes_eq,h₁,h₂,card_disjSum]
  simp

theorem least_three (B : Table 3) :
    ∃ F : Finset Edge, F.card = 3 ∧ ∀ e ∈ F, ∀ f ∈ Fᶜ, val B e ≤ val B f := by
  let opts := univ.powersetCard 3 (α:=Edge)
  obtain ⟨F,hf,hmax⟩ := exists_min_image opts (fun S => ∑ e ∈ S, val B e)
    ⟨diag,mem_powersetCard.mpr ⟨subset_univ _,diag_card⟩⟩
  have hc := (mem_powersetCard.mp hf).2
  refine ⟨F,hc,?_⟩
  intro e he f hf'
  have hv : f ∉ F.erase e := fun hh => mem_compl.mp hf' (mem_erase.mp hh).2
  have hh := hmax (insert f (F.erase e)) (mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_insert_of_notMem hv,card_erase_of_mem he,hc]⟩)
  rw [sum_insert hv,← sum_erase_add F _ he] at hh
  omega

structure Cut (n : ℕ) (B : Table 3) (F : Finset Edge) (t : ℕ) : Prop where
  card : F.card = 3
  max : ∃ e ∈ F, val B e=t
  le : ∀ e ∈ F, val B e ≤ t
  ge : ∀ e ∈ Fᶜ, t ≤ val B e
  third : 3*t ≤ n
  span : (nodes ends Fᶜ).card = 6

theorem third (h : hasMargins n B) (hc : F.card = 3) (he : e ∈ F)
    (hg : ∀ f ∈ Fᶜ, val B e ≤ val B f) : 3*val B e ≤ n := by
  have ht : ((F.erase e).image Prod.fst).card < (univ : Finset I).card := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_erase_of_mem he,hc]
    decide
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card ht
  have hh (j : I) : val B e ≤ B i j := by
    by_cases h' : (i,j)=e
    · exact le_of_eq (congrArg (val B) h'.symm)
    exact hg _ (mem_compl.mpr (fun hx => hi (mem_image.mpr
      ⟨(i,j),mem_erase.mpr ⟨h',hx⟩,rfl⟩)))
  have hs := sum_le_sum (s:=univ) (fun j _ => hh j)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h.1] using hs

theorem cut (h : hasMargins n B) : ∃ F t, Cut n B F t := by
  obtain ⟨F,hc,hl⟩ := least_three B
  obtain ⟨e,he,hg⟩ := exists_max_image F (val B) (card_pos.mp (by omega))
  have ht := third h hc he (hl e he)
  have hs : ∑ f ∈ F, val B f ≤ 3*val B e := by
    simpa [hc] using (sum_le_sum (s:=F) hg)
  rcases (hs.trans ht).eq_or_lt with hv|hv
  · have hx (f : Edge) : val B f = val B e := by
      have hh (u) : val B e ≤ val B u := by
        by_cases h' : u ∈ F
        · by_contra! hu
          have hu' := sum_lt_sum hg ⟨u,h',hu⟩
          simp [hc] at hu'
          omega
        exact hl e he _ (mem_compl.mpr h')
      have hy := hh f
      by_contra! hbad
      have hz := sum_lt_sum (s:=univ) (f:=fun _ : I => val B e) (g:=B f.1)
        (fun j _ => hh (f.1,j)) ⟨f.2,mem_univ _,lt_of_le_of_ne hy (Ne.symm hbad)⟩
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h.1] at hz
      omega
    exact ⟨diag,val B e,diag_card,⟨(0,0),by simp [diag],hx _⟩,fun f _ => (hx f).le,
      fun f _ => (hx f).ge,ht,diag_nodes⟩
  exact ⟨F,val B e,hc,⟨e,he,rfl⟩,hg,hl e he,ht,sum_nodes h hv⟩

end Margin.Three
