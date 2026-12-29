module

public import SelectForest
public import AdjacentPeak

@[expose] public section

/-! Reserve a single edge when every row is close to a vertex. -/
noncomputable section
namespace Margin.Board
open Finset Real Sample Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k} {e : Cell k} {r : Fin k}
variable {t : ℝ} {L F : Finset (Cell k)}

def dist (n : ℕ) (B : Table k) (e : Cell k) := min (X n B e) (1-X n B e)

theorem dist_eq (h : Input m n B) (e : Cell k) :
    dist n B e = (↑(min (B e.1 e.2) (n-B e.1 e.2)):ℝ)/n := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (h.pos.trans h.lt)
  rw [dist,X,frac,ratio,Nat.cast_min,Nat.cast_sub (bound h.marg _ _),← min_div_div_right hp.le,
      sub_div,div_self hp.ne']

theorem one_per_row (p : Fin k → Fin k)
    (hp : ∀ e ∈ L, e.2 = p e.1) : Forest ends L := by
  induction L using Finset.induction_on with
  | empty => exact .empty
  | @insert e S he ih =>
    refine .add true (ih fun f hf => hp _ (mem_insert_of_mem hf)) he ?_
    intro f hf b
    cases b
    · simp [ends,side,left,right]
    intro h
    have ht : f.1=e.1 := Sum.inl.inj h
    have h₂ : f.2=e.2 := (hp f (mem_insert_of_mem hf)).trans
      ((congrArg p ht).trans (hp _ (mem_insert_self _ _)).symm)
    exact he (Prod.ext ht h₂ ▸ hf)

theorem row_pick (h : Input m n B) (ht : t < 1/(k:ℝ))
    (he : ∀ e, dist n B e ≤ t) (i : Fin k) :
    ∃ j, ∑ l ∈ univ.erase j, frac n B i l ≤ t := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (frac n B i) ⟨i,mem_univ _⟩
  have hs := sum_le_sum (s:=univ) hj
  rw [x_rows h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hm := (div_le_iff₀ hk).mpr (by rwa [mul_comm] : 1 ≤ frac n B i j*k)
  have hv := he (i,j)
  change min (frac n B i j) (1-frac n B i j) ≤ t at hv
  rw [min_le_iff] at hv
  refine ⟨j,?_⟩
  rw [sum_erase_eq_sub (mem_univ j),x_rows h]
  exact hv.resolve_left (ht.trans_le hm).not_ge

theorem split_small (h : Input m n B) (ht : t < 1/(k:ℝ))
    (he : ∀ e, dist n B e ≤ t) (e : Cell k) :
    ∃ L F : Finset (Cell k), Forest ends L ∧ Disjoint L F ∧ L ∪ F = univ.erase e ∧
      (∀ f ∈ F, X n B f ≤ t) ∧ ∑ f ∈ F, X n B f ≤ k*t := by
  choose p hp using row_pick h ht he
  let R : Finset (Cell k) := univ.filter (fun f => f.2 ≠ p f.1)
  have hx : ∑ f ∈ R, X n B f ≤ k*t := by
    unfold R
    rw [sum_filter,Fintype.sum_prod_type]
    have ht' (i) : ∑ j, (if j ≠ p i then frac n B i j else 0) ≤ t := by
      rw [← sum_filter,show univ.filter (fun j => j ≠ p i) = univ.erase (p i) by ext; simp]
      exact hp i
    exact (sum_le_sum (s:=univ) (fun i _ => ht' i)).trans_eq (by simp)
  let L := (univ.erase e).filter fun f => f.2 = p f.1
  have hl : L ⊆ univ.erase e := filter_subset _ _
  have hf : univ.erase e \ L ⊆ R := fun f h => mem_filter.mpr
    ⟨mem_univ _,fun hc => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hc⟩)⟩
  refine ⟨L,_,one_per_row p (fun _ hv => (mem_filter.mp hv).2),disjoint_sdiff,
    union_sdiff_of_subset hl,?_,(sum_le_sum_of_subset_of_nonneg hf
      (fun _ _ _ => x_nonneg _ _ _ _)).trans hx⟩
  intro f hv
  have h' := (mem_filter.mp (hf hv)).2
  exact (single_le_sum (f:=frac n B f.1) (fun j _ => x_nonneg _ _ _ _)
    (mem_erase.mpr ⟨h',mem_univ _⟩)).trans (hp f.1)

theorem gain_log (h : Input m n B) (hh : ∀ f ∈ F, X n B f < 1) :
    exp ((∑ f ∈ F, log (1-X n B f))/2) ≤ gain (cost m n) B F := by
  rw [gain,← exp_sum,exp_le_exp,sum_div]
  refine sum_le_sum fun f hf => ?_
  have ht := (div_lt_one (Nat.cast_pos (α:=ℝ) |>.mpr (h.pos.trans h.lt))).mp (hh f hf)
  unfold X frac ratio
  linarith only [cost_le h.pos h.lt (Nat.cast_lt.mp ht)]

theorem small_gain (h : Input m n B) (ht : 0 < t) (hu : t < 1)
    (he : ∀ f ∈ F, X n B f ≤ t) (hs : ∑ f ∈ F, X n B f ≤ k*t) :
    (1-t)^((k:ℝ)/2) ≤ gain (cost m n) B F := by
  have hc := LargeMargin.small_charge F (X n B) k t ht hu (fun _ _ => x_nonneg _ _ _ _) he hs
  refine le_trans ?_ (gain_log h fun f hf => (he f hf).trans_lt hu)
  rw [rpow_def_of_pos (sub_pos.mpr hu),exp_le_exp]
  linarith only [hc]

theorem small_row (h : Input m n B) (hk : 4 ≤ (k:ℝ)) (hm : 3 ≤ m)
    (hs : 2*m ≤ n) (ha : (k:ℝ)/2 ≤ m) (hpos : 0 < dist n B e)
    (ht : dist n B e < 1/(k:ℝ)) (he : ∀ f, dist n B f ≤ dist n B e) : 1 < Z m n B := by
  let b := min (B e.1 e.2) (n-B e.1 e.2)
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (h.pos.trans h.lt)
  have heq : dist n B e = (b:ℝ)/n := dist_eq h e
  have hu : dist n B e < 1/4 :=
    ht.trans_le (one_div_le_one_div_of_le (by norm_num) hk)
  have hu' : dist n B e < 1 := by linarith
  have hb : 0 < b := by
    rw [heq,lt_div_iff₀ hn,zero_mul] at hpos
    exact Nat.cast_pos.mp hpos
  have hb' : 4*b < n := by
    rw [heq,div_lt_div_iff₀ hn (by norm_num)] at hu
    exact_mod_cast (show 4*(b:ℝ) < n by linarith only [hu])
  obtain ⟨L,F,hf,hd,hL,hF,hSum⟩ := split_small h ht he e
  have hz : 1 < (Z m n B:ℝ) := by
    apply edge_strict h e hf hd (minorant h.pos h.lt) hL
    intro i hi
    obtain ⟨j,hj,hj'⟩ := Atom.by_min (bound h.marg e.1 e.2) hi
    rw [hj']
    refine lt_of_lt_of_le ?_ (small_gain h hpos hu' hF hSum)
    rcases Nat.eq_zero_or_pos j with hv|hv
    · subst j
      have ht' := Atom.h_zero_lt hb (by omega) (show 2 ≤ m by omega) h.lt.le
      rw [← heq] at ht'
      refine ht'.trans_le ?_
      rw [← Real.rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (sub_pos.mpr hu') (sub_le_self _ hpos.le) ha
    exact (Atom.small_peak hm hs hb hb' hv hj).trans_lt (LargeMargin.small_floor k _ hk ht)
  exact_mod_cast hz

end Margin.Board
