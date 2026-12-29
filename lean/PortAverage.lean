module

public import CoverWeights
public import CentralType

@[expose] public section

/-! An exact empirical law and the admissible permutations at one edge.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv Parts Frequencies
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A : Type} [Fintype E] [Fintype A] {D : Panel E A} {n : ℕ}

def first (D : Panel E A) (e : E) (a : A) : Fin (D.q e + 1) :=
  ⟨D.r e a,Nat.lt_succ_of_le (D.row e a)⟩
def last (D : Panel E A) (e : E) (a : A) : Fin (D.q e + 1) :=
  ⟨D.q e - D.s e a,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

structure Law (D : Panel E A) where
  p : A → ℝ
  h : (e : E) → Fin (D.q e + 1) → ℝ
  l : E → ℕ → ℝ
  u : E → ℕ → ℝ
  pos : ∀ a, 0 < p a
  norm : ∑ a, p a = 1
  lpos : ∀ e a, 0 < l e (D.r e a)
  upos : ∀ e a, 0 < u e (D.s e a)
  mass : ∀ a, D.mass a = p a * ∏ e, l e (D.r e a) * u e (D.s e a)
  left : ∀ e i, (∑ a, if D.first e a = i then p a else 0) = h e i
  right : ∀ e i, (∑ a, if D.last e a = i then p a else 0) = h e i
  cancel : ∀ e a b, D.r e a + D.s e b = D.q e →
    l e (D.r e a) * u e (D.s e b) * h e (D.first e a) = (D.q e).choose (D.r e a)
  common : ∃ k : ℕ, 0 < k ∧ ∀ a, ∃ i : ℕ, (i:ℝ) = k * p a

namespace Law
variable (P : D.Law)

theorem marg (e : E) : ∑ i, P.h e i = 1 := by
  simp_rw [← P.left]
  rw [sum_comm]
  simpa using P.norm

theorem marg0 (e : E) (i : Fin (D.q e + 1)) : 0 ≤ P.h e i := by
  rw [← P.left]
  exact sum_nonneg fun a _ => by split; exact (P.pos a).le; exact le_rfl

def pay (e : E) (a b : A) :=
  P.l e (D.r e a) * P.u e (D.s e b) * kernel (D.q e) (1:ℝ) (D.r e a) (D.s e b)

theorem pay0 (e : E) (a b : A) : 0 ≤ P.pay e a b := by
  rw [pay, at_one (D.row e _) (D.col e _)]
  refine mul_nonneg (mul_pos (P.lpos e a) (P.upos e b)).le ?_
  split <;> positivity

theorem pay_eq (e : E) (a b : A) (h : D.last e b = D.first e a) :
    P.pay e a b * P.h e (D.first e a) = 1 := by
  have he : D.r e a + D.s e b = D.q e := by
    have H : D.q e - D.s e b = D.r e a := congrArg Fin.val h
    have := D.col e b
    omega
  rw [pay,at_one (D.row e _) (D.col e _),ite_eq_left he, mul_right_comm,P.cancel e a b he]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos (D.row e _))).ne'

theorem marg_pos (e : E) (a : A) : 0 < P.h e (D.first e a) := by
  rw [← P.left]
  refine sum_pos' (fun b _ => ?_) ⟨a,mem_univ _, ?_⟩
  · split; exact (P.pos _).le; exact le_rfl
  simpa using P.pos a

variable [DecidableEq A]

theorem matching {v : Fin n → A} (he : ∀ a, (count v a:ℝ) = n * P.p a) (e : E) :
    count (D.first e ∘ v) = count (D.last e ∘ v) := by
  funext i
  have hx := counted (D.first e) i he
  have hy := counted (D.last e) i he
  rw [P.left] at hx
  rw [P.right] at hy
  exact_mod_cast hx.trans hy.symm

def cell (v : Fin n → A) (e : E) (σ : Perm (Fin n)) :=
  ∏ j, P.pay e (v j) (v (σ j))

omit [DecidableEq A] in
theorem cell0 (v : Fin n → A) (e : E) (σ : Perm (Fin n)) : 0 ≤ P.cell v e σ :=
  prod_nonneg fun _ _ => P.pay0 ..

theorem one_port {v : Fin n → A} (he : ∀ a, (count v a:ℝ) = n * P.p a) (e : E) :
    (n.factorial:ℝ) ≤ ∑ σ, P.cell v e σ := by
  let F := D.first e ∘ v
  let G := D.last e ∘ v
  let W := ∏ j, P.h e (F j)
  let T := univ.filter fun σ : Perm (Fin n) => ∀ j, G (σ j) = F j
  have h₀ : 0 < W := prod_pos fun _ _ => P.marg_pos _ _
  apply le_of_mul_le_mul_right _ h₀
  have h₁ : (n.factorial:ℝ) * W ≤ T.card := by
    have h' : T.card = ∏ j, (count F j).factorial := ways (P.matching he e)
    rw [h',Nat.cast_prod]
    exact upper (P.h e) (P.marg0 _) (P.marg e) F
  refine h₁.trans ?_
  rw [sum_mul,← sum_boole (p:=fun σ : Perm (Fin n) => ∀ j, G (σ j) = F j)]
  refine sum_le_sum fun σ _ => ?_
  split
  next h =>
    unfold cell W
    rw [← prod_mul_distrib]
    exact (prod_eq_one fun j _ => P.pay_eq _ _ _ (h j)).symm.le
  exact mul_nonneg (P.cell0 ..) h₀.le

end Law

end Margin.Channel.Panel
