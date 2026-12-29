module

public import TiltLaw

@[expose] public section

/-! Estimating the last edge and integrating a missing row. The expansions
hold for any supporting slopes, even at empty and full groups. -/
noncomputable section
namespace Margin.Board
open Finset Cross Sample Sample.Setup Binary Real
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k}
variable {a : Config k n} {L F S : Finset (Cell k)} {loss t : ℕ → ℝ}


theorem partial_match (h : Input m n B) (ha : (net h).weight S a ≠ 0)
    {e : Cell k} (he : e ∈ S) : a₁ a e.1 e.2 = need B a e.1 e.2 :=
  (agree_iff h ((net h).weight_valid _ a ha) e).mpr
    (matched h (prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) e he))

theorem edge_product (h : Input m n B) (e : Cell k) (hf : Forest ends L) (hd : Disjoint L F)
    (hl : Minorant m n loss t) (hs : L ∪ F = univ.erase e)
    (H : ℝ) (hH : ∀ i, i ≤ m → hyper n m (B e.1 e.2) i ≤ H) :
    gain loss B F ≤ H * (Z m n B:ℝ) :=
  have hw (a : Config k n) : (net h).weight univ a =
      (net h).weight (univ.erase e) a * (net h).kernel e a := by
    rw [Links.weight,Links.weight,mul_assoc,prod_erase_mul _ _ (mem_univ e)]
  have hpoint (a : Config k n) : (net h).weight (univ.erase e) a ≤ H * (net h).weight univ a :=
    if ha : (net h).weight (univ.erase e) a = 0 then by simp [hw,ha]
    else
      have ha' := (net h).weight_valid _ a ha
      let i := a₁ a e.1 e.2
      have he := reserve_edge h ha' e fun f hne =>
        partial_match h ha (mem_erase.mpr ⟨hne,mem_univ f⟩)
      have e' : (net h).kernel e a = (hyper n m (B e.1 e.2) i)⁻¹ := ite_eq_left he
      have hp : 0 < hyper n m (B e.1 e.2) i := mass_pos ha' (left e)
      have hb : 1 ≤ H * (hyper n m (B e.1 e.2) i)⁻¹ :=
        (mul_inv_cancel₀ hp.ne').symm.trans_le
          (mul_le_mul_of_nonneg_right (hH _ (base_bounds h ha' _ _).2.1) (inv_pos.mpr hp).le)
      by
        rw [hw,e', mul_left_comm]
        exact le_mul_of_one_le_right ((net h).weight_nonneg _ _) hb
  calc
    _ ≤ ∑ a, (net h).weight (univ.erase e) a := by
      simpa [hs] using split h hf hd hl ∅ (by simp)
    _ ≤ _ := by rw [← full h,mul_sum]; exact sum_le_sum fun a _ => hpoint a

theorem edge_strict (h : Input m n B) (e : Cell k) (hf : Forest ends L) (hd : Disjoint L F)
    (hl : Minorant m n loss t) (hs : L ∪ F = univ.erase e)
    (hH : ∀ i, i ≤ m → hyper n m (B e.1 e.2) i < gain loss B F) :
    1 < (Z m n B:ℝ) :=
  let f := hyper n m (B e.1 e.2)
  let ⟨i,hi,hmax⟩ := exists_max_image (range (m+1)) f (nonempty_range_iff.mpr (Nat.succ_ne_zero m))
  have hm : gain loss B F ≤ f i * (Z m n B:ℝ) := edge_product h e hf hd hl hs _
    fun j hj => hmax j (mem_range.mpr (Nat.lt_succ_of_le hj))
  have h₀ : 0 ≤ f i := by unfold f hyper; split <;> positivity
  lt_of_mul_lt_mul_left (by simpa only [mul_one] using
    (hH _ (Nat.le_of_lt_succ (mem_range.mp hi))).trans_le hm : f i * 1 < f i * (Z m n B:ℝ)) h₀

def away (r : Fin k) : Finset (Cell k) := univ.filter (fun e => e.1 ≠ r)

theorem mem_away {r : Fin k} {e : Cell k} : e ∈ away r ↔ e.1 ≠ r := by simp [away]

theorem free_away (h : Input m n B) (r : Fin k) :
    (data h).Free (.inl r) ((net h).weight (away r)) :=
  (net h).independent (fun e he b => by
    have hh := mem_away.mp he
    cases b <;> simp [net,Links.ends,side,left,right,hh])

theorem all_away (h : Input m n B) (r : Fin k) (a : Config k n) :
    (net h).weight univ a = (net h).weight (away r) a * ∏ j, (net h).kernel (r,j) a := by
  rw [Links.weight,Links.weight, mul_assoc]
  have H : (∏ e ∈ away r, (net h).kernel e a) =
      ∏ i ∈ univ.erase r, ∏ j, (net h).kernel (i,j) a := by
    rw [away,prod_filter,Fintype.prod_prod_type, ← filter_ne',prod_filter]
    exact prod_congr rfl fun i _ => if h : i=r then by simp [h] else by simp [h]
  rw [H,prod_erase_mul _ _ (mem_univ r),Fintype.prod_prod_type]

theorem remaining (h : Input m n B) {r : Fin k} (ha : (net h).weight (away r) a ≠ 0) :
    ∑ j, need B a r j = m :=
  reserve_row h ((net h).weight_valid _ a ha) r fun i hi j =>
    partial_match h ha (e:=(i,j)) (mem_away.mpr hi)

theorem fill_legal (h : Input m n B) {r : Fin k} (ha : (net h).weight (away r) a ≠ 0) (j) :
    need B a r j ≤ B r j ∧ need B a r j ≤ m ∧ m - need B a r j ≤ n - B r j :=
  have e := remaining h ha
  have hp := (data h).bounds ((net h).weight_valid _ a ha) (right (r,j))
  have he : a₂ a r j ≤ n-m ∧ n-m-a₂ a r j ≤ n-B r j := hp.2
  have hi := bound h.marg r j
  have h₀ := h.lt
  by unfold need; omega

theorem local_row {b i : ℕ} (hi : i ≤ b)
    (hr : i ≤ m) (hf : m-i ≤ n-b) :
    (b.choose i:ℝ) * (hyper n m b i)⁻¹ * (p m n ^ i * q m n ^ (b-i)) =
      correction m n b i :=
  have hd := Nat.cast_ne_zero (R:=ℝ) |>.mpr (Nat.choose_pos hi).ne'
  have hc := Nat.cast_ne_zero (R:=ℝ) |>.mpr (Nat.choose_pos hf).ne'
  by
    rw [hyper,ite_eq_left hr,correction]
    field_simp

def rowPrice (m n : ℕ) (B : Table k) (r : Fin k) (a : Config k n) :=
  (∏ j, correction m n (B r j) (need B a r j)) / g m n

theorem match_row (h : Input m n B) {r : Fin k} (ha : (net h).weight (away r) a ≠ 0)
    (y : Row (Fin k) n) (hy : ∀ j, (y j).val = need B a r j) :
    (data h).dist (.inl r) y *
      (∏ j, (net h).kernel (r,j) (Function.update a (.inl r) y)) = rowPrice m n B r a :=
  have hm := remaining h ha
  have hl := fill_legal h ha
  have he (j : Fin k) : (net h).kernel (r,j) (Function.update a (.inl r) y) =
      (hyper n m (B r j) (need B a r j))⁻¹ :=
    have he' := (base_bounds' h ((net h).weight_valid _ a ha) r j).1
    have H : a₁ (Function.update a (.inl r) y) r j = need B a r j :=
      by simp [a₁,hy]
    have H' : a₂ (Function.update a (.inl r) y) r j = a₂ a r j :=
      by simp [a₂]
    show (if a₁ _ r j + a₂ _ r j = B r j then (hyper n m (B r j) (a₁ _ r j))⁻¹ else 0) = _
      from by rw [H,H',need,ite_eq_left (Nat.sub_add_cancel he')]
  have he' : (data h).dist (.inl r) y =
      (∏ j, ((B r j).choose (need B a r j):ℝ)) / n.choose m :=
    show ways (B r) m y / n.choose m = _ by simp only [ways,hy,hm,ite_true]
  have hq : (∑ j, (B r j - need B a r j)) = n-m :=
    (sum_tsub_distrib _ fun j _ => (hl j).1).trans (congrArg₂ Nat.sub (h.marg.1 r) hm)
  have eq (j : Fin k) := local_row (hl j).1 (hl j).2.1 (hl j).2.2
  have hp := p_pos h.pos h.lt
  have hq' := q_pos h.lt
  by
    simp only [rowPrice, ← eq,prod_mul_distrib,prod_pow_eq_pow_sum,hm,hq,he,g,he']
    field_simp

theorem missing_average (h : Input m n B) {r : Fin k} (ha : (net h).weight (away r) a ≠ 0) :
    (∑ y, (data h).dist (.inl r) y *
      ∏ j, (net h).kernel (r,j) (Function.update a (.inl r) y)) = rowPrice m n B r a :=
  let b : Row (Fin k) n := fun j => ⟨need B a r j, Nat.lt_succ_of_le
    ((fill_legal h ha j).1.trans (bound h.marg r j))⟩
  have e (y : Row (Fin k) n)
      (hy : (∏ j, (net h).kernel (r,j) (Function.update a (.inl r) y)) ≠ 0) : y = b :=
    funext fun j =>
      have H := matched h (e:=(r,j)) (prod_ne_zero_iff.mp hy j (mem_univ _))
      have he : (y j).val + a₂ a r j = B r j := by simpa [a₁,a₂] using H
      Fin.ext (show (y j).val = B r j - a₂ a r j by omega)
  (sum_eq_single b (fun y _ hy => mul_eq_zero_of_right _
    (Classical.byContradiction fun hn => hy (e y hn))) (fun he => absurd (mem_univ b) he)).trans
    (match_row h ha b (fun _ => rfl))

theorem price_eq (h : Input m n B) (r : Fin k) :
    (Z m n B:ℝ) = ∑ a, (net h).weight (away r) a * rowPrice m n B r a :=
  have he := (free_away h r).integrate (R:=ℝ) (fun a => ∏ j, (net h).kernel (r,j) a)
  calc
    _ = ∑ a, (net h).weight (away r) a * ∏ j, (net h).kernel (r,j) a :=
      (full h).symm.trans (sum_congr rfl (fun a _ => all_away h r a))
    _ = _ := he.trans (sum_congr rfl fun a _ =>
      if ha : (net h).weight (away r) a = 0 then by
        simp [ha]
      else congrArg ((net h).weight (away r) a * ·) (missing_average h ha))

def rowGain (loss : ℕ → ℝ) (B : Table k) (r : Fin k) := ∏ j, exp (-loss (B r j))

theorem rowGain_pos (loss : ℕ → ℝ) (B : Table k) (r : Fin k) :
    0 < rowGain loss B r := prod_pos fun _ _ => exp_pos _

theorem price_lower (h : Input m n B) {r : Fin k} (ha : (net h).weight (away r) a ≠ 0)
    (hl : Minorant m n loss t) :
    rowGain loss B r * rowChange m n t B a r ≤ g m n * rowPrice m n B r a :=
  have hs := fill_legal h ha
  by
    rw [rowPrice,mul_div_cancel₀ _ (g_pos h.pos h.lt).ne',rowGain,rowChange,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => mul_nonneg (exp_pos _).le (change_pos ..).le)
      (fun j _ => hl _ _ (bound h.marg _ _) (hs j).1 (hs j).2.1 (hs j).2.2)

theorem row_product (h : Input m n B) (r : Fin k) (hf : Forest ends L) (hd : Disjoint L F)
    (hl : Minorant m n loss t) (hs : L ∪ F = away r) :
    rowGain loss B r * gain loss B F ≤ g m n * (Z m n B:ℝ) :=
  have hout (i : Fin k) (hi : i ∈ ({r}:Finset _)) (j : Fin k) : (i,j) ∉ L :=
    fun hin => (mem_away.mp (hs ▸ mem_union_left F hin : (i,j) ∈ away r)) (mem_singleton.mp hi)
  have he : gain loss B F ≤ ∑ a, (net h).weight (away r) a * rowChange m n t B a r :=
    by simpa only [hs,prod_singleton] using split h hf hd hl {r} hout
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left he (rowGain_pos ..).le
    _ ≤ _ := by
      rw [price_eq h r,mul_sum,mul_sum]
      exact sum_le_sum fun a _ => if ha : (net h).weight (away r) a=0 then by simp [ha]
        else by
          simpa only [mul_left_comm] using
            mul_le_mul_of_nonneg_left (price_lower h ha hl) ((net h).weight_nonneg (away r) a)

end Margin.Board
