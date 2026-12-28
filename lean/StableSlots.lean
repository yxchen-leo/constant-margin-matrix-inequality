module

public import MatchingSlot
public import HKV28.Rayleigh

@[expose] public section

/-! Binary contraction in Section 2. Complex upper half-plane arguments
use the general polarization and closure lemmas from HKV28. -/

noncomputable section
namespace MatchingSlot
open Finset HKV Filter Topology
set_option autoImplicit false

/-- The mixed linear coefficient of a zero-free quadratic can be recovered
as a limit of two-point polarizations, including when the degree drops. -/
theorem quadratic_mix (a b c x y : ℂ)
    (h : ∀ z : ℂ, Up z → a + b*z + c*z^2 ≠ 0) (hx : Up x) (hy : Up y) :
    a + b*((x+y)/2) + c*(x*y) ≠ 0 :=
  let v : Fin 3 → ℂ := ![a,b,c]
  have e : ∀ z : ℂ, Up z → (∑ i : Fin 3, v i * z ^ i.val) ≠ 0 :=
    fun z hz => by simpa [Fin.sum_univ_three, v] using h z hz
  have r := polar_mix (d := 2) (by decide) v Fin.val (fun i => Nat.le_of_lt_succ i.isLt) e hx hy
  ne_of_eq_of_ne (by
    simp [Fin.sum_univ_three, v, mix]
    ring) r

def approx (a b c : ℂ) (t : ℝ) : ℂ :=
  (1 + (t:ℂ)^2)*b + 2*Complex.I*t*(c-a)

theorem approx_ne (a b c : ℂ)
    (h : ∀ z : ℂ, Up z → a + b*z + c*z^2 ≠ 0) {t : ℝ} (ht : 0 < t) :
    approx a b c t ≠ 0 :=
  have hi : Up Complex.I := by simp [Up]
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have r := quadratic_mix a b c _ _ h (real_mul_up hi ht) (real_mul_up hi (inv_pos.mpr ht))
  ne_of_eq_of_ne (by
    simp only [approx, Complex.ofReal_inv]
    field_simp
    rw [Complex.I_sq]
    linear_combination b*((t:ℂ)^2+1)*Complex.I_sq) (mul_ne_zero (show -2*Complex.I*(t:ℂ) ≠ 0 from
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) ht') r)

variable {ι S : Type} [Fintype ι] [Fintype S]

theorem stable_linear (k : ι → S → ℕ) (a b c : S → ℂ)
    (h : ∀ z, (∀ i, Up (z i)) → ∀ x : ℂ, Up x →
      polyVal k a z + polyVal k b z*x + polyVal k c z*x^2 ≠ 0)
    (hne : polyVal k b (fun _ => 1) ≠ 0) : Stable k b :=
  let u := fun (t : ℝ) (s : S) => approx (a s) (b s) (c s) t
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Stable k (u t) :=
    eventually_mem_nhdsWithin.mono fun t ht z hz =>
      ne_of_eq_of_ne (by
        simp only [polyVal, u, approx, add_mul, sum_add_distrib, sub_mul,
          sum_sub_distrib, mul_assoc, ← mul_sum]) (approx_ne _ _ _ (h z hz) ht)
  stable_lim (l := 𝓝[>] (0:ℝ)) k hh (fun s =>
    have hc : Continuous (fun t => u t s) := by
      unfold u approx
      fun_prop
    by simpa [u, approx] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))) hne

abbrev Pair := Bool × Bool

def valR (k : ι → S → ℕ) (w : S → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ s, w s * ∏ i, z i ^ k i s

def valC (k : ι → S → ℕ) (w : S → ℝ) :=
  polyVal k (fun s => (w s : ℂ))

/-- A,B,C,D may depend on all the remaining variables. A common index
set for their monomials allows for zero coefficients and repeated powers. -/
def pairStable (k : ι → S → ℕ) (w : Pair → S → ℝ) : Prop :=
  ∀ z, (∀ i, Up (z i)) → Bi firstBit lastBit (fun b => valC k (w b) z)

theorem val_cast (k : ι → S → ℕ) (w : S → ℝ) (z : ι → ℝ) :
    valC k w (fun i => z i) = (valR k w z : ℂ) := by
  simp [valC, polyVal, valR]

theorem specialize (k : ι → S → ℕ) (w : Pair → S → ℝ) (h : pairStable k w)
    (z : ι → ℝ) (hne : ∑ b, valR k (w b) z ≠ 0) :
    Bi firstBit lastBit (fun b => (valR k (w b) z : ℂ)) :=
  let v := fun (t : ℝ) (i : ι) => (z i : ℂ) + t*Complex.I
  let u := fun t b => valC k (w b) (v t)
  have hu (t : ℝ) (ht : 0 < t) (i : ι) : Up (v t i) := by
    simpa [v, Up] using ht
  have e : u 0 = fun b => (valR k (w b) z : ℂ) := funext fun b => by
    simp [u, v, val_cast]
  have hc (b : Pair) : Continuous (fun t => u t b) := by
    unfold u valC polyVal v
    fun_prop
  have h0 : ∑ b, u 0 b ≠ 0 := by
    simpa [e, ← Complex.ofReal_sum] using Complex.ofReal_ne_zero.mpr hne
  e ▸ (bi_lim firstBit lastBit (p := u) (fun t ht => h _ (hu t ht)) hc h0)

theorem determinant (k : ι → S → ℕ) (w : Pair → S → ℝ) (h : pairStable k w)
    (z : ι → ℝ) (hn : ∀ b, 0 ≤ valR k (w b) z) :
    valR k (w (false,false)) z * valR k (w (true,true)) z ≤
      valR k (w (true,false)) z * valR k (w (false,true)) z :=
  match (hn (true,true)).eq_or_lt with
  | .inl hd => (mul_eq_zero_of_right (valR k (w (false,false)) z) hd.symm).trans_le
      (mul_nonneg (hn _) (hn _))
  | .inr hd =>
    (two_bi (fun b => valR k (w b) z) hd).mp (specialize k w h z
      (sum_pos' (fun b _ => hn b) ⟨(true,true), mem_univ _, hd⟩).ne')

def contracted (w : Pair → S → ℝ) (p q : ℝ) (s : S) :=
  w (true,false) s / p + w (false,true) s / q

theorem val_contract (k : ι → S → ℕ) (w : Pair → S → ℝ) (p q : ℝ) (z : ι → ℝ) :
    valR k (contracted w p q) z =
      valR k (w (true,false)) z / p + valR k (w (false,true)) z / q := by
  simp only [valR, contracted, add_mul, sum_add_distrib, div_mul_eq_mul_div, sum_div]

theorem val_contract_C (k : ι → S → ℕ) (w : Pair → S → ℝ) (p q : ℝ) (z : ι → ℂ) :
    valC k (contracted w p q) z =
      valC k (w (true,false)) z / p + valC k (w (false,true)) z / q := by
  simp only [valC, polyVal, contracted, Complex.ofReal_add, Complex.ofReal_div,
    add_mul, sum_add_distrib, div_mul_eq_mul_div, sum_div]

/-- Stability of B/p+C/q after matching one position on each side. -/
theorem contracted_stable (k : ι → S → ℕ) (w : Pair → S → ℝ) (h : pairStable k w)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hne : valR k (contracted w p q) (fun _ => 1) ≠ 0) :
    Stable k (fun s => (contracted w p q s : ℂ)) :=
  let a := fun s => (w (false,false) s : ℂ)
  let b := fun s => (contracted w p q s : ℂ)
  let d := fun s => (w (true,true) s : ℂ) / p / q
  have he : polyVal k b (fun _ => 1) ≠ 0 := by
    simpa [valC, b] using (val_cast k (contracted w p q) (fun _ => 1)).trans_ne
      (Complex.ofReal_ne_zero.mpr hne)
  stable_linear k a b d (fun z hz x hx =>
    have heq : polyVal k d z = valC k (w (true,true)) z / p / q := by
      simp only [valC, polyVal, d, div_mul_eq_mul_div, sum_div]
    have r := h z hz _ _ (real_mul_up hx (inv_pos.mpr hp)) (real_mul_up hx (inv_pos.mpr hq))
    ne_of_eq_of_ne (by
      rw [heq, show polyVal k b z = _ from val_contract_C k w p q z]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, firstBit, lastBit,
        Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, Complex.ofReal_inv,
        a, valC]
      ring) r) he

/-- A lower bound on capacity passes to a stable contraction. Quantifying
over every positive vector and every lower bound avoids choosing minimizers. -/
theorem binary_pair (k : ι → S → ℕ) (w : Pair → S → ℝ) (h : pairStable k w)
    (hw : ∀ b s, 0 ≤ w b s) (β : ι → ℝ) {p q L : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hL : 0 < L)
    (bound : ∀ z : ι → ℝ, (∀ i, 0 < z i) → ∀ x y : ℝ, 0 < x → 0 < y →
      L * (∏ i, z i ^ β i) * (x^p * y^q) ≤
        valR k (w (false,false)) z + valR k (w (true,false)) z*x +
          valR k (w (false,true)) z*y + valR k (w (true,true)) z*x*y) :
    Stable k (fun s => (contracted w p q s : ℂ)) ∧
    ∀ z : ι → ℝ, (∀ i, 0 < z i) → L * (∏ i, z i ^ β i) ≤ valR k (contracted w p q) z :=
  have pass (z : ι → ℝ) (hz : ∀ i, 0 < z i) :
      L * (∏ i, z i ^ β i) ≤ valR k (contracted w p q) z :=
    have hn (b : Pair) : 0 ≤ valR k (w b) z :=
      sum_nonneg fun s _ => mul_nonneg (hw b s) (prod_nonneg fun i _ =>
        pow_nonneg (hz i).le _)
    (contract p q _ _ _ _ _ hp hq hpq (hn _) (hn _) (hn _) (hn _)
      (determinant k w h z hn) (bound z hz)).trans_eq (val_contract k w p q z).symm
  have unit : L ≤ valR k (contracted w p q) (fun _ => 1) := by
    simpa using pass (fun _ => 1) (fun _ => one_pos)
  ⟨contracted_stable k w h hp hq (hL.trans_le unit).ne', pass⟩

end MatchingSlot
