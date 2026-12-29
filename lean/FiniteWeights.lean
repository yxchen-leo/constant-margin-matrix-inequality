module

public import AffineRows
public import RowScore
public import ExceptionRows

@[expose] public section

/-! Soundness of the natural-number entry costs and the scaled row test. -/
noncomputable section
namespace Margin.LogBox
open Finset Real Board
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {m n b d j : ℕ}

def entropy (m n : ℕ) := m*log (p m n)+((n:ℝ)-m)*log (q m n)

theorem entropy_eq (hm : 0 < m) (hn : m < n) :
    entropy m n = m*log m + (↑(n-m:ℕ):ℝ)*log (↑(n-m:ℕ):ℝ) - n*log n := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hv := hm.trans hn
  have hc : 0 < (↑(n-m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  rw [entropy,p,q,log_div hp.ne' (by positivity),log_div hc.ne' (by positivity),
    Nat.cast_sub hn.le]
  ring

theorem part_eq (hm : 0 < m) (hn : m < n) (d : ℕ) :
    part m n d = m*d/n ∧
      (n:ℝ)*(p m n*d - (↑(m*d/n:ℕ):ℝ)) = (↑(m*d%n:ℕ):ℝ) := by
  have hv := hm.trans hn
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hv
  have he : (↑(m*d%n:ℕ):ℝ) + n*(↑(m*d/n:ℕ):ℝ) = (m:ℝ)*d :=
    by exact_mod_cast Nat.mod_add_div (m*d) n
  have ht : (n:ℝ)*(p m n*d - (↑(m*d/n:ℕ):ℝ)) = (↑(m*d%n:ℕ):ℝ) := by
    rw [mul_sub,← mul_assoc,mul_comm (n:ℝ) (p m n),p_total hn]
    linarith only [he]
  have hx := p_pos hm hn
  refine ⟨(Nat.floor_eq_iff (by positivity : 0 ≤ p m n*d)).mpr ⟨?_,?_⟩,ht⟩
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (ht.trans_ge (Nat.cast_nonneg _)) hp)
  · have hu := Nat.cast_lt (α:=ℝ) |>.mpr (Nat.mod_lt (m*d) hv)
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hu,ht]

def blend (m n d : ℕ) :=
  let u := m*d/n
  let r := m*d%n
  (↑(n-r:ℕ):ℝ)*log (d.choose u:ℝ)+(r:ℝ)*log (d.choose (u+1):ℝ)

theorem F_blend (hm : 0 < m) (hn : m < n) (d : ℕ) :
    (n:ℝ)*F m n d = blend m n d + d*entropy m n := by
  have he := part_eq hm hn d
  rw [F,he.1,mul_add,← mul_assoc,he.2,Board.slope,score,score,entropy]
  dsimp only [blend]
  rw [show (↑(n-m*d%n:ℕ):ℝ)=(n:ℝ)-(↑(m*d%n:ℕ):ℝ) from
    Nat.cast_sub (Nat.mod_lt _ (hm.trans hn)).le]
  have ht := he.2
  rw [mul_sub,← mul_assoc,mul_comm (n:ℝ) (p m n),p_total hn] at ht
  push_cast
  linear_combination (log (q m n)-log (p m n))*ht

theorem g_entropy (hm : 0 < m) (hn : m < n) :
    log (g m n) = log (n.choose m:ℝ) + entropy m n := by
  rw [log_g hm hn,score,entropy,add_assoc]

theorem cost_blend (hm : 0 < m) (hn : m < n) (hb : b ≤ n) :
    n*cost m n b = blend m n (n-b) - n*log (n.choose m:ℝ) - b*entropy m n := by
  rw [cost,mul_sub,F_blend hm hn,g_entropy hm hn,Nat.cast_sub hb]
  ring

theorem blend_le (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) (hb : b < n) :
    blend m n (n-b) ≤ adjustment m n b * unit := by
  have hd := Nat.sub_pos_of_lt hb
  have hj := part_lt hm hn hd
  rw [(part_eq hm hn _).1] at hj
  have hv := (Nat.sub_le n b).trans hu
  unfold blend adjustment
  push_cast
  simp only [add_mul,mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (choose_bound hv hj.le).2 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (choose_bound hv hj).2 (Nat.cast_nonneg _))

theorem entropy_bounds (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) :
    ((lowSum m n:ℝ) - (n*lg n+2*n:ℝ))*unit ≤ entropy m n ∧
    entropy m n ≤ ((lowSum m n:ℝ)+2*n - n*lg n)*unit := by
  have bounds (r : ℕ) (hr : 0 < r) (hr' : r ≤ n) :=
    have h := lg_bound hr (hr'.trans hu)
    And.intro (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) r))
      (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) r))
  have h₁ := bounds m hm hn.le
  have h₂ := bounds (n-m) (Nat.sub_pos_of_lt hn) (Nat.sub_le _ _)
  have h₃ := bounds n (hm.trans hn) le_rfl
  rw [entropy_eq hm hn,lowSum]
  push_cast
  rw [Nat.cast_sub hn.le] at h₂ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

theorem base_le (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) :
    (n:ℝ)^3 * log (g m n) ≤ ((basePlus m n:ℝ) - baseMinus n)*unit := by
  rw [basePlus,baseMinus,g_entropy hm hn]
  push_cast
  have h := (choose_bound hu hn.le).2
  have he := (entropy_bounds hm hn hu).2
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h he) (pow_nonneg (Nat.cast_nonneg n) 3)]

theorem rate_le (hm : 0 < m) (hn : m < n) (hu : n ≤ 87) (hb : b < n) :
    (n:ℝ)^3*rate m n b ≤ ((plus m n b:ℝ)-minus m n b)*unit := by
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (hm.trans hn)
  have h₁ := mul_le_mul_of_nonneg_left (choose_bound hu hn.le).1 (Nat.cast_nonneg n)
  have h₂ := mul_le_mul_of_nonneg_left (entropy_bounds hm hn hu).1 (Nat.cast_nonneg b)
  have h₃ := sub_le_sub (sub_le_sub (blend_le hm hn hu hb) h₁) h₂
  rw [← cost_blend hm hn hb.le] at h₃
  rw [show (n:ℝ)^3*rate m n b =
    ((n:ℝ)^2+3*(↑(n-b:ℕ):ℝ)^2)*(n*cost m n b) by
      rw [rate,Board.ratio,Nat.cast_sub hb.le,Nat.cast_ofNat]
      field_simp]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_
  rw [plus,minus]
  push_cast
  ring

theorem line (hm : 0 < m) (hn : m < n) (hu : n ≤ 87)
    (h : regular m n = true) (hb : b < n) :
    4*(n:ℝ)^3*rate m n b + (n:ℝ)^3 * log (g m n) <
      (4*b-(n:ℝ)) * gradient m n * unit := by
  have h₁ := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  have h₂ : (4*plus m n b + basePlus m n + n*gradient m n) <
      4*minus m n b + baseMinus n + 4*b*gradient m n :=
    of_decide_eq_true h₁
  have he := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr h₂) unit_pos
  push_cast at he
  linarith only [base_le hm hn hu,rate_le hm hn hu hb,he]

theorem S_regular (hm : 0 < m) (hn : m < n) (hu : n ≤ 87)
    (h : regular m n = true) {w : Fin 4 → ℕ} (hw : ∑ i, w i = n)
    (hh : ∀ i, w i < n) : S m n w < 0 := by
  have hx : ∑ i, (w i:ℝ) = n := by rw [← Nat.cast_sum,hw]
  have ht := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin 4))
    (fun i _ => line hm hn hu h (hh i))
  rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,← sum_mul,sum_sub_distrib,← mul_sum,hx] at ht
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  rw [S]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)^3 by positivity)
  linarith only [ht]

def rowP (m n : ℕ) (w : Fin 4 → ℕ) := basePlus m n + ∑ i, plus m n (w i)
def rowM (m n : ℕ) (w : Fin 4 → ℕ) := baseMinus n + ∑ i, minus m n (w i)

theorem upper (hm : 0 < m) (hn : m < n) (hu : n ≤ 87)
    {w : Fin 4 → ℕ} (hh : ∀ i, w i < n) :
    1000000 * S m n w * (10000*D*(n:ℝ)^3) ≤
      6931471808*(rowP m n w:ℝ) - 6931471803*(rowM m n w:ℝ) := by
  have h : (n:ℝ)^3 * S m n w ≤ ((rowP m n w:ℝ)-rowM m n w)*unit := by
    have he := sum_le_sum (s:=univ) (fun i _ => rate_le hm hn hu (hh i))
    rw [← mul_sum,← sum_mul,sum_sub_distrib] at he
    rw [S,rowP,rowM,Nat.cast_add,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
    linarith only [he,base_le hm hn hu]
  rw [unit,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr d_pos)] at h
  have ht : log 2 * 10000000000 ≤ 6931471808 := by linarith only [log_two_lt_d9]
  have hl : 6931471803 ≤ log 2 * 10000000000 := by linarith only [log_two_gt_d9]
  linarith only [h,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (rowP m n w)),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (rowM m n w))]

theorem S_six {u v : ℕ} (hm : 0 < m) (hn : m < n) (hu : n ≤ 87)
    (hr : rows m n d u v = true) {w : Fin 4 → ℕ} (hw : ∑ i, w i = n) (hh : ∀ i, w i < n) :
    1000000 * S m n w ≤ u ∧ ∀ i, ¬ d ∣ w i → 1000000 * S m n w ≤ -(v:ℝ) := by
  rw [Fin.sum_univ_four] at hw
  have h := getRow hr (hh 0) (hh 1) (hh 2) (hh 3) hw
  have he :
      6931471808 * rowP m n w ≤ 6931471803 * rowM m n w + u*10000*D*n^3 ∧
      ((d ∣ w 0 ∧ d ∣ w 1 ∧ d ∣ w 2 ∧ d ∣ w 3) ∨
      6931471808 * rowP m n w + v*10000*D*n^3 ≤ 6931471803 * rowM m n w) := by
    simp only [rowP,rowM,Fin.sum_univ_four]
    exact of_decide_eq_true h
  have hq := hm.trans hn
  have hd := d_pos
  have hp : 0 < 10000*D*(n:ℝ)^3 := by positivity
  have hs := upper hm hn hu hh
  constructor
  · have ht := Nat.cast_le (α:=ℝ) |>.mpr he.1
    push_cast at ht
    exact le_of_mul_le_mul_right (by linarith only [hs,ht]) hp
  intro i hi
  have h' : ¬(d ∣ w 0 ∧ d ∣ w 1 ∧ d ∣ w 2 ∧ d ∣ w 3) := by
    intro h'
    apply hi
    have hg : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hg with rfl|rfl|rfl|rfl
    · exact h'.1
    · exact h'.2.1
    · exact h'.2.2.1
    exact h'.2.2.2
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (he.2.resolve_left h')
  push_cast at ht
  exact le_of_mul_le_mul_right (by linarith only [hs,ht]) hp

theorem identify (h : special m n = true) :
    ∃ d u v, (n,m,d,u,v) ∈ OrderFour.exceptional ∧ d ∣ n ∧ rows m n d u v = true := by
  simp [special] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨2,26059,477385,by decide,by decide,six.1⟩
  · exact ⟨2,113101,312316,by decide,by decide,six.2.1⟩
  · exact ⟨3,9621,265719,by decide,by decide,six.2.2.1⟩
  · exact ⟨2,138781,288937,by decide,by decide,six.2.2.2.1⟩
  · exact ⟨3,26255,255764,by decide,by decide,six.2.2.2.2.1⟩
  exact ⟨2,17811,266256,by decide,by decide,six.2.2.2.2.2⟩

theorem pure_or_lt {w : Fin 4 → ℕ} (hw : ∑ i, w i = n) :
    (∃ i, w i = n) ∨ ∀ i, w i < n := by
  by_cases h : ∃ i, w i = n
  · exact Or.inl h
  exact Or.inr (fun i => lt_of_le_of_ne
    ((single_le_sum (fun t _ => Nat.zero_le (w t)) (mem_univ i)).trans_eq hw)
    (not_exists.mp h i))

theorem pure_dvd {w : Fin 4 → ℕ} (hw : ∑ i, w i = n) (hd : d ∣ n)
    {i : Fin 4} (hi : w i=n) (j : Fin 4) : d ∣ w j := by
  by_cases hh : j=i
  · rwa [hh,hi]
  have ha := (sum_erase_add univ w (mem_univ i)).trans hw
  have hb := single_le_sum (s:=univ.erase i) (f:=w)
    (fun t _ => Nat.zero_le _) (mem_erase.mpr ⟨hh,mem_univ _⟩)
  rw [show w j=0 by omega]
  exact dvd_zero _

variable {B : Cross.Table 4}

theorem negative (h : Input m n B) (hm : ∃ i, ∀ j, B i j < n)
    (hs : ∀ i, (∀ j, B i j < n) → S m n (B i) < 0) : ∑ i, S m n (B i) < 0 := by
  refine sum_neg' (fun i _ => ?_) (let ⟨i,hi⟩ := hm; ⟨i,mem_univ _,hs i hi⟩)
  rcases pure_or_lt (h.marg.1 i) with ⟨j,hj⟩|hh
  · exact (S_pure h.pos h.lt (h.marg.1 i) hj).le
  exact (hs i hh).le

theorem reduce (h : Input m n B) (hm : ∃ i, ∀ j, B i j < n) (h₂ : 2*m ≤ n) (hu : m ≤ 11) :
    (∑ i, S m n (B i) < 0) ∨ ∃ d u v, (n,m,d,u,v) ∈ OrderFour.exceptional ∧
        ∀ i j, d ∣ B i j := by
  rcases le_or_gt (8*m) n with hn|hn
  · exact Or.inl (negative h hm (fun i => S_large h.pos hu hn (h.marg.1 i)))
  have hb : n ≤ 87 := by omega
  rcases swept h.pos hu h₂ hn with he|he
  · obtain ⟨d,u,v,hc,hd,hr⟩ := identify he
    by_cases hh : ∀ i j, d ∣ B i j
    · exact Or.inr ⟨d,u,v,hc,hh⟩
    push Not at hh
    have hrow (i) : 1000000*S m n (B i) ≤ u ∧
        ∀ j, ¬d ∣ B i j → 1000000*S m n (B i) ≤ -(v:ℝ) := by
      rcases pure_or_lt (h.marg.1 i) with ⟨j,hj⟩|ht
      · rw [S_pure h.pos h.lt (h.marg.1 i) hj]
        exact ⟨by simp,fun t ht => (ht (pure_dvd (h.marg.1 i) hd hj t)).elim⟩
      exact S_six h.pos h.lt hb hr (h.marg.1 i) ht
    have hx := OrderFour.indivisible hc h.marg (fun i => 1000000*S m n (B i))
      (fun i => (hrow i).1) (fun i => (hrow i).2) hh
    rw [← mul_sum] at hx
    exact Or.inl (by linarith only [hx])
  exact Or.inl (negative h hm (fun i => S_regular h.pos h.lt hb he (h.marg.1 i)))

end Margin.LogBox
