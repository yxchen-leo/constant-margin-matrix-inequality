module

public import ForestLaw

@[expose] public section

/-! Acyclicity and tight subsets, using just the two endpoints of each edge. -/
noncomputable section
namespace Margin.Sparse
open Finset Sample
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E V : Type} [DecidableEq V] {x : E → Bool → V}
variable {L S T U : Finset E} {e : E}

def nodes (x : E → Bool → V) (U : Finset E) :=
  U.biUnion fun e => {x e true,x e false}

def Acyclic (x : E → Bool → V) (S : Finset E) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T.card < (nodes x T).card

def Tight (x : E → Bool → V) (S : Finset E) : Prop :=
  S.Nonempty ∧ (nodes x S).card = S.card+1

def inside (x : E → Bool → V) (S : Finset E) (e : E) : Prop :=
  ∀ b, x e b ∈ nodes x S

theorem mem_nodes {v : V} : v ∈ nodes x S ↔ ∃ e ∈ S, ∃ b, v=x e b := by
  simp [nodes,or_comm]

theorem incident (he : e ∈ S) (b : Bool) : x e b ∈ nodes x S :=
  mem_nodes.mpr ⟨e,he,b,rfl⟩

theorem nodes_mono (h : T ⊆ S) : nodes x T ⊆ nodes x S := by
  intro v hv
  obtain ⟨e,he,b,hb⟩ := mem_nodes.mp hv
  exact mem_nodes.mpr ⟨e,h he,b,hb⟩

theorem nodes_union [DecidableEq E] (x : E → Bool → V) (S T : Finset E) :
    nodes x (S ∪ T) = nodes x S ∪ nodes x T := by simp [nodes,union_biUnion]

theorem down (h : Acyclic x S) (ht : T ⊆ S) : Acyclic x T :=
  fun _ hu => h _ (hu.trans ht)

theorem degree_le (x : E → Bool → V) (S : Finset E) :
    ∑ v ∈ nodes x S, (S.filter (fun e => v=x e true ∨ v=x e false)).card ≤ 2*S.card := by
  simp only [card_filter]
  rw [sum_comm]
  have hv (e : E) : ∑ v ∈ nodes x S, (if v=x e true ∨ v=x e false then 1 else 0) ≤ 2 := by
    rw [← card_filter]
    have ht : (nodes x S).filter (fun v => v=x e true ∨ v=x e false) ⊆
        {x e true,x e false} := fun v h => by simpa using (mem_filter.mp h).2
    exact (card_le_card ht).trans (by
      rcases eq_or_ne (x e true) (x e false) with h|h
      · simp [h]
      exact (card_pair h).le)
  exact (sum_le_sum (s:=S) fun e _ => hv e).trans_eq (by simp [mul_comm])

variable [DecidableEq E]

theorem leaf (h : Acyclic x S) (hs : S.Nonempty) :
    ∃ e ∈ S, ∃ b, isolated x (S.erase e) (x e b) := by
  by_contra! hbad
  have h₂ (v) (hv : v ∈ nodes x S) :
      2 ≤ (S.filter fun e => v=x e true ∨ v=x e false).card := by
    obtain ⟨e,he,b,rfl⟩ := mem_nodes.mp hv
    have hh := hbad e he b
    unfold isolated at hh
    push Not at hh
    obtain ⟨f,hf,t,ht⟩ := hh
    apply one_lt_card.mpr
    refine ⟨f,mem_filter.mpr ⟨(mem_erase.mp hf).2,?_⟩,e,mem_filter.mpr ⟨he,?_⟩,(mem_erase.mp hf).1⟩
    · cases t <;> simp [ht]
    cases b <;> simp
  have ht := (sum_le_sum h₂).trans (degree_le x S)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at ht
  have := h S (Subset.refl _) hs
  omega

theorem peel (h : Acyclic x S) : Forest x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact .empty
    obtain ⟨e,he,b,hb⟩ := leaf h hs
    have ht := ih (S.erase e) (erase_ssubset he) (down h (erase_subset _ _))
    exact (insert_erase he) ▸ Forest.add b ht (notMem_erase e S) hb

theorem merge (h : Acyclic x S) (ht : T ⊆ S) (hu : U ⊆ S)
    (h₁ : Tight x T) (h₂ : Tight x U) (hv : (nodes x T ∩ nodes x U).Nonempty) :
    Tight x (T ∪ U) := by
  have hne := h₁.1.mono (subset_union_left (s₂:=U))
  have hl := h (T ∪ U) (union_subset ht hu) hne
  rw [nodes_union] at hl
  have hr : (T ∩ U).card < (nodes x T ∩ nodes x U).card := by
    rcases (T ∩ U).eq_empty_or_nonempty with he|he
    · rw [he,card_empty]
      exact card_pos.mpr hv
    have hs : nodes x (T ∩ U) ⊆ nodes x T ∩ nodes x U :=
      subset_inter (nodes_mono inter_subset_left) (nodes_mono inter_subset_right)
    exact (h _ (inter_subset_left.trans ht) he).trans_le (card_le_card hs)
  have hp := card_union_add_card_inter (nodes x T) (nodes x U)
  have hq := card_union_add_card_inter T U
  refine ⟨hne,?_⟩
  rw [nodes_union]
  have hh := h₁.2
  have hh' := h₂.2
  omega

def Saturated (x : E → Bool → V) (S U : Finset E) : Prop :=
  ∀ e ∈ U, ∃ T ⊆ S, Tight x T ∧ inside x T e

theorem blocked (hx : ∀ e, x e true ≠ x e false) (h : Acyclic x S)
    (hs : ¬Acyclic x (insert e S)) : ∃ T ⊆ S, Tight x T ∧ inside x T e := by
  unfold Acyclic at hs
  push Not at hs
  obtain ⟨T,ht,hne,hc⟩ := hs
  have he : e ∈ T := by
    by_contra he
    apply (h T ?_ hne).not_ge hc
    intro u hu
    exact (mem_insert.mp (ht hu)).resolve_left (by rintro rfl; contradiction)
  have hu : T.erase e ⊆ S := by
    intro u hv
    obtain ⟨hne',h'⟩ := mem_erase.mp hv
    exact (mem_insert.mp (ht h')).resolve_left hne'
  have hv : (T.erase e).Nonempty := by
    have hs' : {x e true,x e false} ⊆ nodes x T :=
      insert_subset (incident he _) (singleton_subset_iff.mpr (incident he _))
    have hh := card_le_card hs'
    rw [card_pair (hx e)] at hh
    rw [← card_pos,card_erase_of_mem he]
    omega
  have ht' := h _ hu hv
  have hm : nodes x (T.erase e) ⊆ nodes x T := nodes_mono (erase_subset _ _)
  have hk := card_le_card hm
  have hr := card_erase_of_mem he
  have hh := eq_of_subset_of_card_le hm (by omega)
  exact ⟨T.erase e,hu,⟨hv,by omega⟩,fun b => hh.symm ▸ incident he b⟩

theorem extend (hx : ∀ e, x e true ≠ x e false) (hl : Acyclic x L) (hu : L ⊆ U) :
    ∃ S ⊆ U, L ⊆ S ∧ Acyclic x S ∧ Saturated x S U := by
  classical
  let family := U.powerset.filter fun T => L ⊆ T ∧ Acyclic x T
  have ha : L ∈ family := mem_filter.mpr ⟨mem_powerset.mpr hu,Subset.refl _,hl⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image family card ⟨L,ha⟩
  obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hS
  have h₃ := mem_powerset.mp hs
  refine ⟨S,h₃,h₁,h₂,?_⟩
  intro e he
  by_cases hv : e ∈ S
  · have h : Tight x {e} := by
      refine ⟨singleton_nonempty _,?_⟩
      simp [nodes,card_pair (hx e)]
    exact ⟨{e},singleton_subset_iff.mpr hv,h,fun b => incident (mem_singleton_self _) b⟩
  apply blocked hx h₂
  intro hi
  have h := hmax (insert e S) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he h₃),
    h₁.trans (subset_insert _ _),hi⟩)
  rw [card_insert_of_notMem hv] at h
  omega

theorem largest (h : Acyclic x S) (ht : T ⊆ S) (hg : Tight x T) :
    ∃ L ⊆ S, Tight x L ∧ ∀ U ⊆ S, Tight x U → (nodes x L ∩ nodes x U).Nonempty → U ⊆ L := by
  classical
  let family := S.powerset.filter (Tight x)
  obtain ⟨L,hl,hmax⟩ := exists_max_image family card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,hg⟩⟩
  obtain ⟨hs,hh⟩ := mem_filter.mp hl
  have h₀ := mem_powerset.mp hs
  refine ⟨L,h₀,hh,?_⟩
  intro U hu ht' hv
  have he := hmax (L ∪ U) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset h₀ hu),
    merge h h₀ hu hh ht' hv⟩)
  rw [eq_of_subset_of_card_le subset_union_left he]
  exact subset_union_right

end Margin.Sparse
