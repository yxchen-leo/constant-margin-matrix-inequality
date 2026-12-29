module

public import ForestLaw

@[expose] public section

/-! Rescaling the forest measure and closing all selected groups by binary matches. -/
noncomputable section
namespace Margin
open Finset Polar Sample Sample.Setup MatchingSlot
set_option autoImplicit false
set_option maxHeartbeats 750000




namespace Binary
variable {A I : Type} [Fintype A] [Fintype I] {k : I → A → ℕ} {w : A → ℝ} {β : I → ℝ}

def tilt (k : I → A → ℕ) (β t : I → ℝ) (a : A) :=
  ∏ i, t i ^ ((k i a:ℝ)-β i)

omit [Fintype A] in
theorem tilt_prod {t : I → ℝ} (ht : ∀ i, 0 < t i) (a : A) :
    tilt k β t a = (∏ i, t i ^ k i a) / (∏ i, t i ^ β i) := by
  simp only [tilt, Real.rpow_sub (ht _),Real.rpow_natCast,prod_div_distrib]

theorem Good.scale (h : Good k w β) {t : I → ℝ} (ht : ∀ i, 0 < t i) :
    Good k (fun a => w a * tilt k β t a) β :=
  have hd : 0 < ∏ i, t i ^ β i := prod_pos fun _ _ => Real.rpow_pos_of_pos (ht _) _
  ⟨fun a => mul_nonneg (h.nonneg a) (prod_pos fun _ _ => Real.rpow_pos_of_pos (ht _) _).le,
    fun z hz =>
      have hu := h.stable (fun i => (t i:ℂ)*z i) (fun i => real_mul_up (hz i) (ht i))
      ne_of_eq_of_ne (by
        simp only [form,tilt_prod ht, Complex.ofReal_mul,Complex.ofReal_div,
          Complex.ofReal_prod,Complex.ofReal_pow, mul_pow,prod_mul_distrib,sum_div,
          ← mul_div_assoc,div_mul_eq_mul_div,mul_assoc])
          (div_ne_zero hu (Complex.ofReal_ne_zero.mpr hd.ne')),
    fun z hz =>
      have hl := h.bound (fun i => t i*z i) (fun i => mul_pos (ht i) (hz i))
      by
        simp only [valR,tilt_prod ht,mul_div_assoc',div_mul_eq_mul_div,← sum_div]
        exact (le_div_iff₀ hd).mpr (by simpa only [Real.mul_rpow (ht _).le (hz _).le,
          valR,mul_pow,prod_mul_distrib,mul_comm,mul_left_comm,mul_assoc] using hl)⟩

theorem Good.total (h : Good k w β) : 1 ≤ ∑ a, w a := by
  simpa [valR] using h.bound (fun _ => 1) (fun _ => one_pos)

end Binary

namespace Sample.Setup
open Binary
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {n : ℕ} {P : Setup V I n} {u v : Port V I} {w : State V I n → ℝ}
  {M : Finset (Port V I)}

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem prob_pos (P : Setup V I n) (v : V) : 0 < P.prob v :=
  div_pos (Nat.cast_pos.mpr (P.pos v)) (Nat.cast_pos.mpr ((P.pos v).trans_le (P.le v)))

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Adj.probs (h : P.Adj u v) : P.prob u.1 + P.prob v.1 = 1 := by
  rw [prob, prob, ← add_div, ← Nat.cast_add,h.quota,div_self
    (Nat.cast_ne_zero.mpr ((P.pos _).trans_le (P.le u.1)).ne')]

def patch {T : Type} (u v : Port V I) (z : Port V I → T) (x y : T) (i : Port V I) :=
  if i=u then x else if i=v then y else z i

omit [Fintype V] [Fintype I] in
theorem patch_all {T : Type} {H : T → Prop} {z : Port V I → T} (hz : ∀ i, H (z i))
    {x y : T} (hx : H x) (hy : H y) (i : Port V I) :
    H (patch u v z x y i) := by unfold patch; split_ifs <;> first | assumption | exact hz i

theorem factors {T B : Type} [CommMonoid T] [Zero B] [Pow T B] (pw : ∀ t : T, t^(0:B) = 1)
    (hu : u ∉ M) (hv : v ∉ M) (hd : u ≠ v)
    (k : Port V I → B) (z : Port V I → T) (x y : T) :
    (∏ i, patch u v z x y i ^ (if i ∈ M then (0:B) else k i)) =
    (∏ i, z i ^ (if i ∈ insert v (insert u M) then (0:B) else k i)) * x ^ k u * y ^ k v :=
  have e (i : Port V I) : patch u v z x y i ^ (if i ∈ M then (0:B) else k i) =
      z i ^ (if i ∈ insert v (insert u M) then (0:B) else k i) *
       (if i=u then x ^ k i else 1) * (if i=v then y ^ k i else 1) :=
    if hi : i=u then by simp [patch,hi,hu,hd,pw]
    else if hi' : i=v then by simp [patch,hi',hv,hd.symm,pw]
    else by simp [patch,hi,hi']
  by simp only [e,prod_mul_distrib,Fintype.prod_ite_eq']

theorem Adj.two (h : P.Adj u v) (hw : P.Valid w)
    (hg : Good (expn M) w (P.index M)) (hu : u ∉ M) (hv : v ∉ M) :
    Duo (P.width u) (P.prob u.1) (P.prob v.1) (expn (insert v (insert u M))) w
      (P.index (insert v (insert u M))) (size u) (size v) :=
  have hd : u ≠ v := fun e => h.diff (congrArg Prod.fst e)
  ⟨hg.nonneg, fun a ha => (P.bounds (hw a ha) u).1,
    fun a ha => (P.bounds (hw a ha) v).1.trans_eq h.same.symm,
    fun z hz x y hx hy =>
      have hs := hg.stable (patch u v z x y) (patch_all hz hx hy)
      have e (a : State V I n) := factors (fun t : ℂ => pow_zero t) hu hv hd (fun i => size i a) z x y
      ne_of_eq_of_ne (by
        simp only [form,expn,e,part,mul_assoc]) hs,
    fun z hz x y hx hy =>
      have hs := hg.bound (patch u v z x y) (patch_all hz hx hy)
      have e (a : State V I n) := factors (fun t : ℝ => pow_zero t) hu hv hd (fun i => size i a) z x y
      have i := factors Real.rpow_zero hu hv hd (fun i => P.width i * P.prob i.1) z x y
      by simpa only [index,expn,valR,e,i,h.same,Binary.two,part,mul_assoc] using hs⟩

end Sample.Setup

namespace Sample.Links
open Binary
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {n : ℕ} {P : Setup V I n} {u v : Port V I} {w : State V I n → ℝ}
variable {E : Type} [DecidableEq E] (G : Links P E)

def pairFee (e : E) (a : State V I n) :=
  fee (P.prob (G.ends e true)) (P.prob (G.ends e false)) (P.width (G.atEnd e true))
    (size (G.atEnd e true) a) (size (G.atEnd e false) a)

omit [DecidableEq V] [DecidableEq I] [DecidableEq E] [Fintype V] in
theorem fee_nn (a : State V I n) (e : E) : 0 ≤ G.pairFee e a :=
  fee_nonneg (P.prob_pos _) (P.prob_pos _) _ _ _

theorem close {L F : Finset E} (hd : Disjoint L F) (hw : P.Valid w)
    (hg : Good (expn (G.ports L)) w (P.index (G.ports L))) :
    Good (expn (G.ports (L ∪ F))) (fun a => w a * ∏ e ∈ F, G.pairFee e a)
      (P.index (G.ports (L ∪ F))) := by
  induction F using Finset.induction_on with
  | empty => simpa using hg
  | @insert e S he ih =>
    have h0 : e ∉ L := fun hh => disjoint_left.mp hd hh (mem_insert_self _ _)
    have hn : e ∉ L ∪ S := fun hh => (mem_union.mp hh).elim h0 he
    have h := (G.linked e).two (fun a ha => hw a (left_ne_zero_of_mul ha))
      (ih (hd.mono_right (subset_insert _ _))) (G.free_port hn _) (G.free_port hn _)
    have hr := h.close (P.prob_pos _) (P.prob_pos _) (G.linked e).probs
    rw [union_insert,G.ports_insert _ _ false]
    simpa only [prod_insert he,pairFee, ends, Bool.not_false,mul_comm,mul_left_comm,mul_assoc] using hr

/-- The remaining ports may also be tilted, for example those of a missing row. -/
theorem contract {L F : Finset E} (h : Forest G.ends L) (hd : Disjoint L F)
    {t : Port V I → ℝ} (ht : ∀ i, 0 < t i) :
    1 ≤ ∑ a, (G.weight L a * tilt (expn (G.ports L)) (P.index (G.ports L)) t a) *
      ∏ e ∈ F, G.pairFee e a :=
  (G.close hd (fun a ha => G.weight_valid L a (left_ne_zero_of_mul ha))
    ((G.forest_good h).scale ht)).total

end Sample.Links

end Margin
