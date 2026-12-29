module

public import PortMinors

@[expose] public section

/-! A scalar inequality for exchanging the two ends of one port.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d i j : ℕ} {M : ℕ → ℕ → ℝ}
variable {N : ℕ → ℕ → ℝ} {A : Type} [Fintype A]

abbrev Index (d : ℕ) := Fin (d+1) × Fin (d+1)

def eval2 (M : ℕ → ℕ → ℝ) (p q : Index d) :=
  M (X p) (Y p) * M (X q) (Y q)
def cross2 (M : ℕ → ℕ → ℝ) (p q : Index d) :=
  M (X p) (Y q) * M (X q) (Y p)

theorem both (hm : Opposite d M) (hn : Opposite d N) (p q : Index d) :
    0 ≤ (eval2 M p q - cross2 M p q) * (eval2 N p q - cross2 N p q) := by
  have first (A : ℕ → ℕ → ℝ) (h : Opposite d A) (p q : Index d) (hx : X p ≤ X q)
      (hy : Y p ≤ Y q) : eval2 A p q ≤ cross2 A p q :=
    (h _ _ _ _ hx hy (Nat.le_of_lt_succ q.1.isLt)
      (Nat.le_of_lt_succ q.2.isLt)).trans_eq (mul_comm _ _)
  have second (A : ℕ → ℕ → ℝ) (h : Opposite d A) (p q : Index d) (hx : X p ≤ X q)
      (hy : Y q ≤ Y p) : cross2 A p q ≤ eval2 A p q :=
    (h _ _ _ _ hx hy (Nat.le_of_lt_succ q.1.isLt)
      (Nat.le_of_lt_succ p.2.isLt)).trans_eq (mul_comm _ _)
  have side (p q : Index d) (hx : X p ≤ X q) :
      0 ≤ (eval2 M p q - cross2 M p q) * (eval2 N p q - cross2 N p q) := by
    rcases le_total (Y p) (Y q) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (first M hm _ _ hx h)) (sub_nonpos.mpr (first N hn _ _ hx h))
    exact mul_nonneg (sub_nonneg.mpr (second M hm _ _ hx h))
      (sub_nonneg.mpr (second N hn _ _ hx h))
  rcases le_total (X p) (X q) with h|h
  · exact side p q h
  simpa [eval2,cross2,mul_comm] using side q p h

def exchange (d : ℕ) : Equiv.Perm (Index d × Index d) where
  toFun r := ((r.1.1,r.2.2),(r.2.1,r.1.2))
  invFun r := ((r.1.1,r.2.2),(r.2.1,r.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem contract_pair (hm : Opposite d M) (hn : Opposite d N) :
    ∑ p : Index d, ∑ q : Index d, eval2 M p q * cross2 N p q ≤
    ∑ p : Index d, ∑ q : Index d, eval2 M p q * eval2 N p q := by
  let f (p : Index d × Index d) := eval2 M p.1 p.2 * (eval2 N p.1 p.2 - cross2 N p.1 p.2)
  have h : 0 ≤ ∑ p, (f p + f (exchange d p)) := by
    apply sum_nonneg
    rintro ⟨p,q⟩ _
    have he := both hm hn p q
    exact he.trans_eq (by simp only [f,exchange,Equiv.coe_fn_mk,eval2,cross2,X,Y];ring)
  rw [sum_add_distrib,Equiv.sum_comp] at h
  simpa [f,Fintype.sum_prod_type,mul_sub,sum_sub_distrib] using
    (show 0 ≤ ∑ p, f p by linarith)

structure Mix (A : Type) (d : ℕ) where
  r : A → ℕ
  s : A → ℕ
  m : A → ℝ
  hr : ∀ a, r a ≤ d
  hs : ∀ a, s a ≤ d
  hm : ∀ a, 0 < m a
  range : ∀ i j, i ≤ d → j ≤ d → ∃ a, r a = i ∧ s a = j

namespace Mix
variable (D : Mix A d)
def bin (i j : ℕ) :=
  ∑ a, if D.r a = i ∧ D.s a = j then D.m a else 0

def entry (i j : ℕ) :=
  D.bin i j / ((d.choose i:ℝ) * d.choose j)

theorem bin_pos : Full d D.bin := by
  intro i j hi hj
  obtain ⟨a,ha⟩ := D.range _ _ hi hj
  exact sum_pos' (fun b _ => by split; exact (D.hm _).le; exact le_rfl)
    ⟨a,mem_univ _,by rw [ite_eq_left ha];exact D.hm _⟩

theorem complete : Full d D.entry :=
  fun i j hi hj => div_pos (D.bin_pos i j hi hj)
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (Nat.cast_pos.mpr (Nat.choose_pos hj)))

theorem by_pair {R : Type} [CommRing R] [Algebra ℝ R] (F : ℕ → ℕ → R) :
    ∑ a, algebraMap ℝ R (D.m a) * F (D.r a) (D.s a) =
      ∑ p : Index d, algebraMap ℝ R (D.bin (X p) (Y p)) * F (X p) (Y p) := by
  simp only [bin,map_sum,sum_mul,apply_ite (algebraMap ℝ R),map_zero,ite_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ (α:=A))]
  refine sum_congr rfl fun a _ => ?_
  let p : Index d := (⟨D.r a,Nat.lt_succ_of_le (D.hr _)⟩, ⟨D.s a,Nat.lt_succ_of_le (D.hs _)⟩)
  rw [sum_eq_single p]
  · simp [p,X,Y]
  · intro q _ hq
    exact ite_eq_right fun h => hq (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
  simp

theorem good (h : Bi D.r D.s (fun a => (D.m a:ℂ))) : Sound d D.entry := by
  intro x y hx hy
  refine ne_of_eq_of_ne ?_ (h x y hx hy)
  have e := D.by_pair (fun i j => x^i*y^j)
  simp only [show algebraMap ℝ ℂ = Complex.ofRealHom by rfl,Complex.ofRealHom_eq_coe,
    Index,Fintype.sum_prod_type,X,Y] at e
  simp only [mul_assoc]
  rw [e,gen,fold]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hi : (d.choose i.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
  have hj : (d.choose j.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  simp only [entry,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  field_simp

theorem sign (h : Bi D.r D.s (fun a => (D.m a:ℂ))) : Opposite d D.bin := by
  intro i j k l hi hj hk hl
  have he := opposite (D.good h) D.complete i j k l hi hj hk hl
  have hp (a : ℕ) (ha : a ≤ d) : 0 < (d.choose a:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos ha)
  have h₁ := hp i (hi.trans hk)
  have h₂ := hp j (hj.trans hl)
  have h₃ := hp k hk
  have h₄ := hp l hl
  simp only [entry] at he
  field_simp at he
  exact he

theorem sum_both (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a, ∑ b, (D.m a * D.m b) * F (D.r a) (D.s a) (D.r b) (D.s b)) =
      ∑ p : Index d, ∑ q : Index d, eval2 D.bin p q * F (X p) (Y p) (X q) (Y q) := by
  have e (G : ℕ → ℕ → ℝ) :
      ∑ a, D.m a * G (D.r a) (D.s a) =
      ∑ p : Index d, D.bin (X p) (Y p) * G (X p) (Y p) := D.by_pair _
  simp only [eval2,mul_assoc,← mul_sum]
  rw [e (fun i j => ∑ b, D.m b * F i j (D.r b) (D.s b))]
  exact sum_congr rfl fun p _ => congrArg _ (e (F (X p) (Y p)))

theorem switching (h : Bi D.r D.s (fun a => (D.m a:ℂ))) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    (∑ a, ∑ b, D.m a * D.m b *
      (kernel d t (D.r a) (D.s b) * kernel d t (D.r b) (D.s a))) ≤
    (∑ a, D.m a * kernel d t (D.r a) (D.s a)) ^ 2 := by
  have hs := contract_pair (D.sign h)
    (opposite (sound_kernel ht hu d) (fun _ _ hi hj => positive ht hu hi hj))
  have e : (∑ a, D.m a * kernel d t (D.r a) (D.s a)) ^ 2 =
      ∑ a, ∑ b, D.m a * D.m b *
        (kernel d t (D.r a) (D.s a) * kernel d t (D.r b) (D.s b)) := by
    rw [sq,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e, D.sum_both (fun i j k l => kernel d t i l * kernel d t k j),
    D.sum_both (fun i j k l => kernel d t i j * kernel d t k l)]
  exact hs

end Mix

end Margin.Channel
