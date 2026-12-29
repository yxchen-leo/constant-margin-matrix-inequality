module

public import LiveStates

@[expose] public section

/-! Translation to full count intervals, with joint support at each cell.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Calibration
open Finset Sample Sample.Setup Board Channel Quota Cross
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k m n : ℕ} {B : Table k} (h : Input m n B)

abbrev Sampled := (data h).Live

def q (_ : Input m n B) (e : Cell k) := span (B e.1 e.2) m (n-m)

def low (_ : Input m n B) (e : Cell k) := B e.1 e.2 - (n-m)
def high (_ : Input m n B) (e : Cell k) := B e.1 e.2 - m

def row (e : Cell k) (a : Sampled h) := a₁ a.val e.1 e.2 - low h e
def col (e : Cell k) (a : Sampled h) := a₂ a.val e.1 e.2 - high h e

theorem row_add (e) (a : Sampled h) : row h e a + low h e = a₁ a.val e.1 e.2 := by
  have := base_bounds h a.property e.1 e.2
  have := bound h.marg e.1 e.2
  unfold row low
  omega

theorem col_add (e) (a : Sampled h) : col h e a + high h e = a₂ a.val e.1 e.2 := by
  have := base_bounds' h a.property e.1 e.2
  have := bound h.marg e.1 e.2
  have := h.lt
  unfold col high
  omega

theorem row_le (e) (a : Sampled h) : row h e a ≤ q h e := by
  have := base_bounds h a.property e.1 e.2
  have := bound h.marg e.1 e.2
  unfold row low q span
  omega

theorem col_le (e) (a : Sampled h) : col h e a ≤ q h e := by
  have := base_bounds' h a.property e.1 e.2
  have := bound h.marg e.1 e.2
  have := h.lt
  unfold col high q span
  omega

theorem balance (e) (a b : Sampled h) :
    row h e a + col h e b = q h e ↔ a₁ a.val e.1 e.2 + a₂ b.val e.1 e.2 = B e.1 e.2 := by
  rw [← row_add h e,← col_add h e]
  have := bound h.marg e.1 e.2
  have := h.lt
  unfold low high q span
  omega

theorem support (e : Cell k) (i j : ℕ) (hi : i ≤ q h e) (hj : j ≤ q h e) :
    ∃ a, row h e a = i ∧ col h e a = j := by
  have := h.lt
  have := bound h.marg e.1 e.2
  unfold q span at hi hj
  obtain ⟨a,ha⟩ := (data h).possible (.inl e.1) e.2 (i + low h e)
    (by simp [data,low]; omega) (by simp [data,low]; omega) (by simp [data,low]; omega)
  obtain ⟨b,hb⟩ := (data h).possible (.inr e.2) e.1 (j + high h e)
    (by simp [data,high]; omega) (by simp [data,high]; omega) (by simp [data,high]; omega)
  obtain ⟨c,u,v⟩ := (data h).combine a b (u:=.inl e.1) (v:=.inr e.2) (by simp)
  exact ⟨c,by rw [row,a₁,u,ha,Nat.add_sub_cancel], by rw [col,a₂,v,hb,Nat.add_sub_cancel]⟩

def l (e : Cell k) (i : ℕ) :=
  rate (B e.1 e.2) m (i + low h e) * factor (B e.1 e.2) m (n-m)
def u (e : Cell k) (j : ℕ) := rate (B e.1 e.2) (n-m) (j + high h e)
def pair : Panel (Cell k) (Sampled h) where
  q := q h
  r := row h
  s := col h
  mass a := (data h).base a.val * ∏ e, l h e (row h e a) * u h e (col h e a)
  row := row_le h
  col := col_le h
  positive a := mul_pos ((data h).ppos a) (prod_pos fun _ _ =>
    mul_pos (mul_pos (rate_pos ..) (factor_pos ..)) (rate_pos ..))

def density (e : Cell k) (i : Fin ((pair h).q e+1)) :=
  hyper n m (B e.1 e.2) (i.val + low h e)

theorem density_row (e) (i : Fin ((pair h).q e+1)) :
    (∑ a, if (pair h).first e a = i then (data h).base a.val else 0) = density h e i := by
  have he := (data h).raw_law (.inl e.1) e.2 (i.val+low h e)
  refine Eq.trans (sum_congr rfl fun a _ => ?_) he
  have hi : (pair h).first e a = i ↔ a₁ a.val e.1 e.2 = i.val + low h e := by
    rw [Fin.ext_iff,← row_add h e]
    exact (Nat.add_right_cancel_iff (m:=row h e a)).symm
  simp only [hi,a₁]

theorem density_col (e) (i : Fin ((pair h).q e+1)) :
    (∑ a, if (pair h).last e a = i then (data h).base a.val else 0) = density h e i := by
  have hi : i.val ≤ q h e := Nat.le_of_lt_succ i.isLt
  let j := q h e - i.val
  obtain ⟨a,hu,hv⟩ := support h e i.val j hi (Nat.sub_le ..)
  have he := (balance h e a a).mp (by rw [hu,hv]; exact Nat.add_sub_of_le hi)
  have hz := hyper_symm (Nat.add_sub_of_le h.lt.le) he (bound h.marg e.1 e.2)
    (base_bounds h a.property e.1 e.2).2.1 (base_bounds' h a.property e.1 e.2).2.1
  rw [← row_add h e, ← col_add h e, hu, hv] at hz
  refine Eq.trans ?_ (((data h).raw_law (.inr e.2) e.1 (j+high h e)).trans hz.symm)
  refine sum_congr rfl fun b _ => ?_
  have hm : (pair h).last e b = i ↔ a₂ b.val e.1 e.2 = j + high h e := by
    rw [Fin.ext_iff,← col_add h e]
    change q h e - col h e b = i.val ↔ _
    have := col_le h e b
    unfold j
    omega
  simp only [hm,a₂]

def experiment : (pair h).Law where
  p a := (data h).base a.val
  h := density h
  l := l h
  u := u h
  pos := (data h).ppos
  norm := (data h).normalized
  lpos _ _ := mul_pos (rate_pos ..) (factor_pos ..)
  upos _ _ := rate_pos ..
  mass _ := rfl
  left := density_row h
  right := density_col h
  cancel e a b he := by
    change l h e (row h e a) * u h e (col h e b) *
      hyper n m (B e.1 e.2) (row h e a + low h e) = _
    rw [l,u,row_add,col_add]
    have hx := rate_cancel ((balance h e a b).mp he)
      (base_bounds h a.property e.1 e.2).2.1 (base_bounds' h b.property e.1 e.2).2.1
    rwa [Nat.add_sub_of_le h.lt.le] at hx
  common := (data h).rational

end Margin.Calibration
