module

public import RowCurve

@[expose] public section

/-! A two-coordinate reduction on the truncated simplex. Nonintegral
coordinates are counted before and after a move to an endpoint. -/
noncomputable section
namespace Margin.Poisson
open Finset Real Set Rem Board OrderFour
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n j d b : ℕ} {x y a c t : ℝ}
variable {u v : ℝ}

def TopOrGrid (u x : ℝ) := x=u ∨ (⌊x⌋₊:ℝ)=x

theorem grid_point (j : ℕ) (u : ℝ) : TopOrGrid u j :=
  Or.inr (by rw [Nat.floor_natCast])

theorem upper_point (j : ℕ) (u : ℝ) : TopOrGrid u (min ((j:ℝ)+1) u) := by
  rcases min_choice ((j:ℝ)+1) u with hh|hh
  · rw [hh,← Nat.cast_succ]
    exact grid_point _ _
  exact Or.inl hh

theorem vertices (hu : u < m) (hx : x ∈ Icc 0 u) (hy : y ∈ Icc 0 u) :
    ∃ r s, r ∈ Icc 0 u ∧ s ∈ Icc 0 u ∧ r+s=x+y ∧
      (TopOrGrid u r ∨ TopOrGrid u s) ∧ G m x + G m y ≤ G m r + G m s := by
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  let X := min ((i:ℝ)+1) u
  let Y := min ((j:ℝ)+1) u
  let A := max (i:ℝ) (x+y-Y)
  let B := min X (x+y-j)
  have hx₁ : (i:ℝ) ≤ x := Nat.floor_le hx.1
  have hy₁ : (j:ℝ) ≤ y := Nat.floor_le hy.1
  have hx₂ : x ≤ X := le_min (Nat.lt_floor_add_one _).le hx.2
  have hy₂ : y ≤ Y := le_min (Nat.lt_floor_add_one _).le hy.2
  have hxl := Nat.cast_lt (α:=ℝ) |>.mp (hx₁.trans_lt (hx.2.trans_lt hu))
  have hyl := Nat.cast_lt (α:=ℝ) |>.mp (hy₁.trans_lt (hy.2.trans_lt hu))
  have ha : A ≤ x := max_le hx₁ (by linarith)
  have hb : x ≤ B := le_min hx₂ (by linarith)
  have cut (r : ℝ) (hr : r ∈ Icc A B) :
      (r ∈ Icc (i:ℝ) (i+1) ∧ r ≤ u) ∧ (x+y-r ∈ Icc (j:ℝ) (j+1) ∧ x+y-r ≤ u) := by
    simp only [Set.mem_Icc,A,B,X,Y,max_le_iff,le_min_iff] at hr
    have hr' := le_min_iff.mp (sub_le_comm.mp hr.1.2)
    simp only [Set.mem_Icc]
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,⟨⟨by linarith,by linarith⟩,by linarith⟩⟩
  have hc : ConvexOn ℝ (Icc A B) (fun r => G m r + G m (x+y-r)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro r hr s hs a b h₁ h₂ h₃
    have h := (G_convex hxl).2 (cut _ hr).1.1 (cut _ hs).1.1 h₁ h₂ h₃
    have h' := (G_convex hyl).2 (cut _ hr).2.1 (cut _ hs).2.1 h₁ h₂ h₃
    simp only [smul_eq_mul] at h h' ⊢
    rw [show a*(x+y-r)+b*(x+y-s)=x+y-(a*r+b*s) by linear_combination (x+y)*h₃] at h'
    linarith only [h,h']
  have hab := ha.trans hb
  have he := hc.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (show x ∈ Icc A B from ⟨ha,hb⟩)
  rw [add_sub_cancel_left] at he
  obtain ⟨r,hr,hg⟩ : ∃ r, (r=A ∨ r=B) ∧ G m x + G m y ≤ G m r + G m (x+y-r) :=
    (le_max_iff.mp he).elim (fun h => ⟨A,Or.inl rfl,h⟩) (fun h => ⟨B,Or.inr rfl,h⟩)
  have hh := cut r (hr.elim (fun h => h.symm ▸ left_mem_Icc.mpr hab)
    (fun h => h.symm ▸ right_mem_Icc.mpr hab))
  refine ⟨r,x+y-r,⟨(Nat.cast_nonneg _).trans hh.1.1.1,hh.1.2⟩,
    ⟨(Nat.cast_nonneg _).trans hh.2.1.1,hh.2.2⟩,by ring,?_,hg⟩
  rcases hr with hr|hr
  · rcases max_choice (i:ℝ) (x+y-Y) with h|h
    · rw [hr,show A=i from h]
      exact Or.inl (grid_point _ _)
    rw [show x+y-r=Y by rw [hr,show A=x+y-Y from h]; ring]
    exact Or.inr (upper_point _ _)
  rcases min_choice X (x+y-j) with h|h
  · rw [hr,show B=X from h]
    exact Or.inl (upper_point _ _)
  rw [show x+y-r=j by rw [hr,show B=x+y-j from h]; ring]
  exact Or.inr (grid_point _ _)

variable {i l : Fin 4} {w : Fin 4 → ℝ}

theorem truncated (hm : 0 < m) (ha : 0 < a) (hu : a ≤ 1/8) (hs : a+c=1)
    (hw : ∀ t, 0 ≤ w t) (ht : ∑ t, w t = m) (hi : w i = (m:ℝ)-a) :
    ∑ t, G m (w t) < L m - a/(2*c) := by
  have he : ∑ t ∈ univ.erase i, w t = a := by
    linarith only [hi,(sum_erase_add univ w (mem_univ i)).trans ht]
  have hh (t) (h : t ∈ univ.erase i) : G m (w t) ≤ w t * (G m a/a) := by
    have ht' := hw t
    have hx : w t ≤ a := (single_le_sum (fun j _ => hw j) h).trans_eq he
    have hc := (G_convex hm).2 (x:=a) (y:=0)
      (by simp; exact ⟨ha.le, by linarith⟩) (by simp)
      (div_nonneg ht' ha.le) (sub_nonneg.mpr ((div_le_one ha).mpr hx))
      (show w t/a+(1-w t/a)=1 by ring)
    simpa only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ ha.ne',G_zero,
      mul_div_assoc,div_mul_eq_mul_div] using hc
  rw [← sum_erase_add _ _ (mem_univ i),hi]
  have hsum := sum_le_sum hh
  rw [← sum_mul,he,mul_div_cancel₀ _ ha.ne'] at hsum
  linarith only [hsum,G_corner hm ha hu hs]

noncomputable def free (u : ℝ) (w : Fin 4 → ℝ) : Finset (Fin 4) := by
  classical
  exact univ.filter (fun i => ¬ TopOrGrid u (w i))

theorem mem_free : i ∈ free u w ↔ ¬ TopOrGrid u (w i) := by
  classical
  simp [free]

theorem all_grid (hw : ∀ i, w i ∈ Icc 0 u) (ht : ∑ i, w i = m)
    (hh : (free u w).card ≤ 1) (hu : ∀ i, w i ≠ u) (i : Fin 4) :
    (⌊w i⌋₊:ℝ) = w i := by
  by_cases hi : i ∈ free u w
  · let s := univ.erase i
    have hj (j) (hj : j ∈ s) : (⌊w j⌋₊:ℝ) = w j := by
      have hc : j ∉ free u w := fun h => (mem_erase.mp hj).1
        (Finset.card_le_one.mp hh j h i hi)
      exact (not_not.mp (mt mem_free.mpr hc)).resolve_left (hu j)
    let z := ∑ j ∈ s, ⌊w j⌋₊
    have he : (z:ℝ) + w i = m := by
      unfold z
      rw [Nat.cast_sum,sum_congr rfl hj]
      exact (sum_erase_add univ w (mem_univ i)).trans ht
    have hz : z ≤ m := Nat.cast_le (α:=ℝ) |>.mp (by linarith [(hw i).1])
    have hc : w i = (↑(m-z:ℕ):ℝ) := by rw [Nat.cast_sub hz]; linarith
    rw [hc,Nat.floor_natCast]
  exact (not_not.mp (mt mem_free.mpr hi)).resolve_left (hu i)

theorem move (hu : u < m) (hw : ∀ i, w i ∈ Icc 0 u) (ht : ∑ i, w i = m)
    (hh : 1 < (free u w).card) : ∃ z : Fin 4 → ℝ, (∀ i, z i ∈ Icc 0 u) ∧
      ∑ i, z i = m ∧ (free u z).card < (free u w).card ∧
      ∑ i, G m (w i) ≤ ∑ i, G m (z i) := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hh
  obtain ⟨r,s,hr,hs,he,hg,hv⟩ := vertices hu (hw i) (hw j)
  let z := fun t => if t=i then r else if t=j then s else w t
  have hzi : z i = r := by simp [z]
  have hzj : z j = s := by simp [z,hij.symm]
  have ho (t) (hi : t ≠ i) (hj : t ≠ j) : z t = w t := by simp [z,hi,hj]
  have hz (t) : z t ∈ Icc 0 u := by
    by_cases h : t = i
    · rwa [h,hzi]
    by_cases h' : t = j
    · rwa [h',hzj]
    rw [ho t h h']
    exact hw t
  have hmj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have sum (f : ℝ → ℝ) :
      ∑ t, f (z t) = (∑ t, f (w t)) + (f r+f s)-(f (w i)+f (w j)) := by
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun t => f (w t)) (mem_univ i),
      ← sum_erase_add _ _ hmj,← sum_erase_add _ (fun t => f (w t)) hmj,hzi,hzj]
    have h : ∑ t ∈ (univ.erase i).erase j, f (z t) =
        ∑ t ∈ (univ.erase i).erase j, f (w t) :=
      sum_congr rfl fun t ht => congrArg f
        (ho t (mem_erase.mp (mem_erase.mp ht).2).1 (mem_erase.mp ht).1)
    rw [h]
    ring
  refine ⟨z,hz,?_,card_lt_card ?_,?_⟩
  · simpa [he,ht] using sum (fun t => t)
  · have hi' : free u z ⊆ free u w := by
      intro t ht
      by_cases h : t = i
      · rwa [h]
      by_cases h' : t = j
      · rwa [h']
      rw [mem_free] at ht ⊢
      rwa [ho t h h'] at ht
    apply (Finset.ssubset_iff_of_subset hi').mpr
    rcases hg with h|h
    · exact ⟨i,hi,by simpa [mem_free,hzi] using h⟩
    exact ⟨j,hj,by simpa [mem_free,hzj] using h⟩
  · linarith only [sum (G m),hv]

theorem simplex (hm : 0 < m) (hm' : m ≤ 11) (ha : 0 < a) (hu : a ≤ 1/8)
    (hs : a+c=1) (hw : ∀ i, w i ∈ Icc 0 ((m:ℝ)-a)) (ht : ∑ i, w i = m) :
    ∑ i, G m (w i) < L m - a/(2*c) := by
  suffices h : ∀ r, ∀ z : Fin 4 → ℝ, (free (m-a) z).card ≤ r →
      (∀ i, z i ∈ Icc 0 ((m:ℝ)-a)) → ∑ i, z i = m →
      ∑ i, G m (z i) < L m - a/(2*c) from h _ w le_rfl hw ht
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro z hz hw' ht'
    by_cases h : ∃ i, z i = m-a
    · obtain ⟨i,hi⟩ := h
      exact truncated hm ha hu hs (fun t => (hw' t).1) ht' hi
    have hh := not_exists.mp h
    have hma : (m:ℝ)-a < m := sub_lt_self _ ha
    rcases le_or_gt (free (m-a) z).card 1 with he|he
    · have hc := all_grid hw' ht' he hh
      have hb (i) : ⌊z i⌋₊ < m := Nat.cast_lt (α:=ℝ) |>.mp
        (by rw [hc]; exact (hw' i).2.trans_lt hma)
      have hg := grid hm hm' (fun i => ⌊z i⌋₊) hb (Nat.cast_injective (R:=ℝ)
        (by simpa only [Nat.cast_sum,hc] using ht'))
      have hsum : ∑ i, G m (z i) = ∑ i, gridTerm m ⌊z i⌋₊ :=
        sum_congr rfl fun i _ => by rw [← G_grid (hb i).le,hc]
      have hp : a/(2*c) ≤ 1/7 := (div_le_iff₀ (by linarith : 0 < 2*c)).mpr (by linarith)
      exact hsum.trans_lt (hg.trans_le (sub_le_sub_left hp _))
    obtain ⟨z',hu',ht'',hz',hg⟩ := move hma hw' ht' he
    exact hg.trans_lt (ih _ (hz'.trans_le hz) z' le_rfl hu' ht'')

end Margin.Poisson
