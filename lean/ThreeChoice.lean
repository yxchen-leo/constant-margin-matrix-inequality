module

public import CycleSix
public import CrossEquality
public import AdjacentPeak

@[expose] public section

/-! Choice of a reserved edge in order three, including the tied and
zero-minimum cases. -/
noncomputable section
namespace Margin.Three
open Finset Cross Sample Board Sparse
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n t : ℕ} {B : Table 3} {e : Edge} {F C G : Finset Edge}


theorem card_other (hc : Cut n B F t) : Fᶜ.card = 6 := by
  rw [card_compl,hc.card]
  decide

theorem upper (h : hasMargins n B) (hc : Cut n B F t) (hs : C ⊆ Fᶜ) (hg : Circuit C)
    (he : e ∈ C) : val B e+t ≤ n := by
  obtain ⟨f,hf,hr,hj⟩ := neighbor hg he
  have hv := hc.ge f (hs hf)
  have h' := single_le_sum (f:=B e.1) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have ht := (sum_erase_add univ (B e.1) (mem_univ e.2)).trans (h.1 e.1)
  unfold val at hv ⊢
  rw [hr] at hv
  omega

theorem other {w : I → ℕ} (hw : ∑ i, w i = n) {j : I} (hp : 0 < w j) (hl : w j < n) :
    ∃ l, l ≠ j ∧ 0 < w l ∧ w l < n := by
  have he := (sum_erase_add univ w (mem_univ j)).trans hw
  obtain ⟨l,hl',hne⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ l ∈ univ.erase j, w l ≠ 0 by omega)
  have hh := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hl'
  exact ⟨l,(mem_erase.mp hl').1,by omega,by omega⟩

theorem zero_choice (hn : 0 < n) (h : hasMargins n B) (hc : Cut n B F 0)
    (hs : C ⊆ Fᶜ) (hg : Circuit C) (hB : ¬∃ p, B = scaled p n) :
    ∃ e ∈ C, 0 < val B e ∧ val B e < n := by
  by_contra! hno
  have ha (i j) (hi : 0 < B i j) (hj : B i j < n) : (i,j) ∈ Fᶜ \ C := by
    refine mem_sdiff.mpr ⟨mem_compl.mpr (fun hv => hi.not_ge (hc.le _ hv)),?_⟩
    exact fun hv => hj.not_ge (hno _ hv hi)
  obtain ⟨⟨i,j⟩,hi,hj⟩ := mixed hn h hB
  obtain ⟨l,hl,hp,hu⟩ := other (h.1 i) hi hj
  obtain ⟨r,hr,hq,hv⟩ := other (h.2 j) hi hj
  have ht : {(i,j),(i,l),(r,j)} ⊆ Fᶜ \ C := by
    exact insert_subset (ha _ _ hi hj) (insert_subset (ha _ _ hp hu)
      (singleton_subset_iff.mpr (ha _ _ hq hv)))
  have he := card_le_card ht
  rw [card_sdiff_of_subset hs,card_other hc,card_insert_of_notMem (by simp [hl.symm,hr.symm]),
    card_pair (by simp [hr.symm])] at he
  have := four_le hg.1 hg.2.1.le
  omega

theorem below {w : I → ℕ} (hw : ∑ i, w i = n) (ht : 3*t=n) {i : I} (hi : t < w i) :
    ∃ j, w j < t := by
  by_contra! hno
  have hv := sum_lt_sum (s:=univ) (fun j _ => hno j) ⟨i,mem_univ _,hi⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hw] at hv
  omega

theorem tied (h : hasMargins n B) (hc : Cut n B F t) (hs : C ⊆ Fᶜ) (hg : Circuit C)
    (ht : 3*t=n) : ∃ e ∈ C, val B e=t := by
  by_contra! hno
  obtain ⟨g,hg',he⟩ := hc.max
  let U := F.erase g
  have hu : U.card = 2 := by rw [show U=F.erase g from rfl,card_erase_of_mem hg',hc.card]
  have hh (i j) (hx : B i j < t) : (i,j) ∈ U := by
    refine mem_erase.mpr ⟨fun hv => hx.ne ((congrArg (val B) hv).trans he),?_⟩
    by_contra hbad
    exact hx.not_ge (hc.ge (i,j) (mem_compl.mpr hbad))
  have hbox : C ∪ U ⊆ U.image Prod.fst ×ˢ U.image Prod.snd := by
    intro f hf
    rcases mem_union.mp hf with hf|hf
    · have hx := lt_of_le_of_ne (hc.ge f (hs hf)) (Ne.symm (hno f hf))
      obtain ⟨j,hj⟩ := below (h.1 f.1) ht hx
      obtain ⟨i,hi⟩ := below (h.2 f.2) ht hx
      exact mem_product.mpr ⟨mem_image.mpr ⟨(f.1,j),hh _ _ hj,rfl⟩,
        mem_image.mpr ⟨(i,f.2),hh _ _ hi,rfl⟩⟩
    exact inside_box U hf
  have hd : Disjoint C U := disjoint_left.mpr fun _ he' hv =>
    mem_compl.mp (hs he') (mem_erase.mp hv).2
  have h₁ := card_le_card hbox
  rw [card_union_of_disjoint hd,card_product] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul card_image_le card_image_le)
  rw [hu] at h₂
  have := four_le hg.1 hg.2.1.le
  omega

structure Choice (n : ℕ) (B : Table 3) (F : Finset Edge) (t : ℕ) (e : Edge) : Prop where
  cut : Cut n B F t
  out : e ∈ Fᶜ
  pos : 0 < val B e
  lt : val B e < n
  upper : val B e+t ≤ n
  tie : 3*t=n → val B e=t
  forest : Forest ends (Fᶜ.erase e)

theorem select (hn : 0 < n) (h : hasMargins n B) (hB : ¬∃ p, B = scaled p n) :
    ∃ F t e, Choice n B F t e := by
  obtain ⟨F,t,hc⟩ := cut h
  obtain ⟨C,hs,hg⟩ := cycle (card_other hc) hc.span
  have hr (e) (he : e ∈ C) := reserve (card_other hc) hc.span hs hg he
  rcases Nat.eq_zero_or_pos t with ht|ht
  · subst t
    obtain ⟨e,he,hp,hl⟩ := zero_choice hn h hc hs hg hB
    exact ⟨F,0,e,hc,hs he,hp,hl,upper h hc hs hg he,by omega,hr e he⟩
  obtain ⟨e,he,hg'⟩ : ∃ e ∈ C, 3*t=n → val B e=t := by
    by_cases hx : 3*t=n
    · obtain ⟨e,he,h'⟩ := tied h hc hs hg hx
      exact ⟨e,he,fun _ => h'⟩
    obtain ⟨e,he⟩ := hg.1
    exact ⟨e,he,fun h' => (hx h').elim⟩
  have hu := upper h hc hs hg he
  exact ⟨F,t,e,hc,hs he,ht.trans_le (hc.ge e (hs he)),by omega,hu,hg',hr e he⟩

theorem Choice.strict (hc : Choice n B F t e) (h : Input m n B)
    (hh : ∀ i ≤ m, hyper n m (min (val B e) (n-val B e)) i < gain (cost m n) B F) :
    1 < Z m n B := by
  have he := mem_compl.mp hc.out
  have hd : Disjoint (Fᶜ.erase e) F :=
    disjoint_left.mpr fun _ hv => mem_compl.mp (mem_erase.mp hv).2
  have hu : Fᶜ.erase e ∪ F = univ.erase e := by
    ext f
    simp only [mem_union,mem_compl,mem_erase,mem_univ,and_true]
    by_cases hx : f=e <;> simp [hx,he]
    exact (Classical.em _).symm
  have ht : 1 < (Z m n B:ℝ) := by
    apply edge_strict h e hc.forest hd (minorant h.pos h.lt) hu
    intro i hi
    obtain ⟨j,hj,h₁⟩ := Atom.by_min (bound h.marg e.1 e.2) hi
    exact h₁.trans_lt (hh j hj)
  exact_mod_cast ht

end Margin.Three
