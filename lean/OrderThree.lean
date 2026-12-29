module

public import ThreePeaks
public import LowerSums
public import SmallSide

@[expose] public section

/-! Order three, including the balanced margin-six exception. -/
noncomputable section
namespace Margin.Three
open Finset Cross Sample Board Sparse
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n t : ℕ} {B : Table 3} {e : Edge} {F C G : Finset Edge}
open Real

def corner (w : ℕ) (i j : I) : Fin (3+1) :=
  let a := w/6
  let b := (w/2)%3
  if i.val=a ∨ j.val=b then 1 else
    if ((i.val+3-a)%3 + (j.val+3-b)%3 + w)%2 = 0 then 0 else 2

def corners : List (Box 3 3) := (fun _ _ => 1) :: (List.range 18).map corner

def stamp (A : Box 3 3) := ∑ i, ∑ j, (A i j).val * 4^(3*i.val+j.val)

def valid3 (A : Box 3 3) := decide (
  (∀ i : I, (A i 0).val + (A i 1).val + (A i 2).val = 3) ∧
  (∀ j : I, (A 0 j).val + (A 1 j).val + (A 2 j).val = 3) ∧
  (∀ i j : I, (A i j).val ≤ 2))

theorem corners_valid : corners.all valid3 = true := by decide +kernel

theorem constant_case (h : Input 3 6 B) (he : ∀ e, val B e=2) : 1 < Z 3 6 B := by
  have hb : B = fun _ _ => 2 := funext (fun i => funext fun j => he (i,j))
  subst B
  apply Orbit.lower_sum (xs:=corners) (by decide) h.marg
  · intro A hA
    have hh := of_decide_eq_true (List.all_eq_true.mp corners_valid A hA)
    rw [legal_iff]
    simp only [hasMargins,entries,Fin.sum_univ_three]
    exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩
  · apply List.Nodup.of_map stamp
    unfold stamp
    simp only [Fin.sum_univ_three]
    decide +kernel
  · unfold Orbit.rounded Orbit.num Orbit.den
    simp only [Fin.prod_univ_three]
    decide +kernel

theorem sixth (h : Input 3 6 B) (hc : Choice 6 B F 2 e) : 1 < Z 3 6 B := by
  by_cases hh : ∃ f ∈ F, val B f < 2
  · obtain ⟨f,hf,hl⟩ := hh
    have hu := hc.tie rfl
    have h₁ : (2:ℝ)/3 ≤ gain (cost 3 6) B F := by
      have hx : ∀ g ∈ F.erase f, X 6 B g < 1 := by
        intro g hg
        have hb := hc.cut.le g (mem_erase.mp hg).2
        change (val B g:ℝ)/(6:ℕ) < 1
        rw [div_lt_one (by norm_num)]
        exact_mod_cast (show val B g < 6 by omega)
      have hy := gain_log h hx
      have hcost : cost 3 6 (B f.1 f.2) = 0 := free_edge (b:=val B f) h.pos h.lt (by omega)
      have he : gain (cost 3 6) B F = gain (cost 3 6) B (F.erase f) := by
        rw [gain,gain,← prod_erase_mul _ _ hf,hcost,neg_zero,exp_zero,mul_one]
      rw [he]
      refine le_trans ?_ hy
      rw [← log_le_iff_le_exp (by norm_num),le_div_iff₀ (by norm_num)]
      have h₂ := sum_le_sum (s:=F.erase f) (f:=fun _ => log ((2:ℝ)/3))
        (g:=fun g => log (1-X 6 B g)) (fun g hg => by
          apply log_le_log (by norm_num)
          have hh' : (val B g:ℝ) ≤ 2 := by exact_mod_cast hc.cut.le g (mem_erase.mp hg).2
          change (2:ℝ)/3 ≤ 1-(val B g:ℝ)/(6:ℕ)
          push_cast
          linarith only [hh'])
      rw [sum_const,card_erase_of_mem hf,hc.cut.card] at h₂
      norm_num [nsmul_eq_mul] at h₂
      linarith only [h₂]
    apply hc.strict h
    intro i hi
    refine lt_of_lt_of_le ?_ h₁
    rw [hu]
    interval_cases i <;> norm_num [hyper,Nat.choose]
  apply constant_case h
  intro f
  have low (g) : 2 ≤ val B g := by
    by_cases hg : g ∈ F
    · exact le_of_not_gt fun he => hh ⟨g,hg,he⟩
    exact hc.cut.ge _ (mem_compl.mpr hg)
  refine le_antisymm (le_of_not_gt fun ht => ?_) (low f)
  have hv := sum_lt_sum (s:=univ) (f:=fun _ : I => 2) (g:=B f.1)
    (fun j _ => low (f.1,j)) ⟨f.2,mem_univ _,ht⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,h.marg.1] at hv
  omega

theorem three (h : Input m n B) (hs : 2*m ≤ n)
    (hB : ¬∃ p, B = scaled p n) : 1 < Z m n B := by
  obtain ⟨F,t,e,hc⟩ := select (h.pos.trans h.lt) h.marg hB
  let b := min (val B e) (n-val B e)
  have hh := hc.cut.ge e hc.out
  have h₁ := hc.upper
  have h₂ := hc.lt
  have h₃ := hc.pos
  have ht' := hc.cut.third
  have hp : 0 < b := by unfold b; omega
  have hb : t ≤ b := by unfold b; omega
  have hb' : 2*b ≤ n := by unfold b; omega
  have he (hv : 3*t=n) : b=t := by unfold b; rw [hc.tie hv]; omega
  rcases le_or_gt t 1 with ht|ht
  · apply hc.strict h
    intro i hi
    rw [tiny h hc.cut ht]
    exact Atom.mixed_lt h.pos hp (by omega) hi
  have ht₀ : 0 < t := by omega
  rcases (show 1 ≤ m from h.pos).eq_or_lt with hm|hm
  · subst m
    apply hc.strict h
    intro i hi
    exact (Atom.one_le (h.pos.trans h.lt) hb' hi).trans_lt
      ((cap_anti n hb).trans_lt (one_gain h hc.cut ht₀))
  by_cases h₆ : n=6 ∧ m=3
  · obtain ⟨rfl,rfl⟩ := h₆
    have : t=2 := by omega
    subst t
    exact sixth h hc
  apply hc.strict h
  intro i hi
  exact (atom_bound hm hs ht ht' hb hb' he (by omega) hi).trans_lt (strict_gain h hc.cut ht₀)

end Margin.Three
