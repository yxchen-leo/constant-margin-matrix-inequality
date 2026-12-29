module

public import StableSlots

@[expose] public section

/-! Splitting off one exchangeable position. A geometric mean of the two
positive arguments recovers the original capacity indices. -/
noncomputable section
namespace Margin.Binary
open Finset Margin.Polar MatchingSlot
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {A I : Type} [Fintype A] [Fintype I]


def mixR (d r : ℕ) (x y : ℝ) :=
  ∑ b, chance d r b * y ^ b.toNat * x ^ (r - b.toNat)

def mean (d : ℕ) (x y : ℝ) := x * (y/x) ^ (1/(d:ℝ))

theorem mean_pos (d : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < mean d x y := mul_pos hx (Real.rpow_pos_of_pos (div_pos hy hx) _)

theorem mean_eq (d : ℕ) (p : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mean (d+1) x y ^ ((↑(d+1:ℕ):ℝ)*p) = x ^ ((d:ℝ)*p) * y ^ p :=
  have hd : (↑(d+1:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have he : (1/(↑(d+1:ℕ):ℝ))*((↑(d+1:ℕ):ℝ)*p) = p := by field_simp
  by
    rw [mean,Real.mul_rpow hx.le (Real.rpow_pos_of_pos (div_pos hy hx) _).le,
      ← Real.rpow_mul (div_pos hy hx).le, he, Real.div_rpow hy.le hx.le,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.rpow_add hx]
    rw [mul_assoc,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx p).ne']

theorem mean_bound {r d : ℕ} (hd : 0 < d) (hr : r ≤ d)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mean d x y ^ r ≤ mixR d r x y :=
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have h1 : (r:ℝ) / d + ↑(d-r:ℕ) / d = 1 := by
    rw [← add_div,Nat.cast_sub hr,add_sub_cancel,div_self hd'.ne']
  have h2 := Real.geom_mean_le_arith_mean2_weighted
    (by positivity) (by positivity) (div_pos hy hx).le zero_le_one h1
  have e : x^r * ((r:ℝ)/d * (y/x)) = (r:ℝ)/d * y * x^(r-1) :=
    match r with
    | 0 => by simp
    | j+1 => by rw [pow_succ,Nat.add_sub_cancel]; field_simp
  calc
    _ = x ^ r * ((y/x) ^ ((r:ℝ)/d) * (1:ℝ)^((↑(d-r:ℕ):ℝ)/d)) := by
      rw [mean, mul_pow, ← Real.rpow_mul_natCast (div_pos hy hx).le,
        one_div,inv_mul_eq_div,Real.one_rpow,mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (pow_pos hx r).le).trans_eq (by
      rw [mul_add, e, mixR, Fintype.sum_bool]
      simp [chance,mul_comm])

/-- A stable polynomial and a pointwise capacity lower bound of one. -/
structure Good (k : I → A → ℕ) (w : A → ℝ) (β : I → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  stable : Stable k (fun a => (w a:ℂ))
  bound : ∀ z : I → ℝ, (∀ i, 0 < z i) → ∏ i, z i ^ β i ≤ valR k w z

def part {R : Type} [CommSemiring R] (k : I → A → ℕ) (w : A → R) (z : I → R) (a : A) : R :=
  w a * ∏ i, z i ^ k i a

def two {R : Type} [CommSemiring R] (v : A → R) (r s : A → ℕ) (x y : R) :=
  ∑ a, v a * x ^ r a * y ^ s a

/-- Two unsplit groups of d positions, with opposite conventions for the columns. -/
structure Duo (d : ℕ) (p q : ℝ) (k : I → A → ℕ) (w : A → ℝ)
    (β : I → ℝ) (r s : A → ℕ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  left : ∀ a, w a ≠ 0 → r a ≤ d
  right : ∀ a, w a ≠ 0 → s a ≤ d
  stable : ∀ z, (∀ i, Up (z i)) → Bi r s (part k (fun a => (w a:ℂ)) z)
  bound : ∀ z : I → ℝ, (∀ i, 0 < z i) → ∀ x y : ℝ, 0 < x → 0 < y →
    (∏ i, z i ^ β i) * (x ^ ((d:ℝ)*p) * y ^ ((d:ℝ)*q)) ≤ two (part k w z) r s x y

theorem polar_two {d : ℕ} (hd : 0 < d) (v : A → ℂ) (r s : A → ℕ)
    (hr : ∀ a, v a ≠ 0 → r a ≤ d) (hs : ∀ a, v a ≠ 0 → s a ≤ d)
    (h : Bi r s v) {x y u t : ℂ} (hx : Up x) (hy : Up y) (hu : Up u) (ht : Up t) :
    (∑ a, v a * release d (r a) x u * release d (s a) y t) ≠ 0 :=
  have hl : ∀ b, Up b → (∑ a, v a * release d (r a) x u * b ^ s a) ≠ 0 :=
    fun b hb => ne_of_eq_of_ne (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
      (Margin.Polar.single hd (fun a => v a * b ^ s a) r
        (fun a ha => hr a (left_ne_zero_of_mul ha))
        (fun a ha => ne_of_eq_of_ne (sum_congr rfl fun _ _ => mul_right_comm _ _ _) (h a b ha hb))
        hx hu)
  Margin.Polar.single hd _ s (fun a ha => hs a (left_ne_zero_of_mul ha)) hl hy ht

theorem chance_nonneg (d r : ℕ) (b : Bool) : 0 ≤ chance d r b :=
  by cases b <;> simp [chance] <;> positivity

theorem tail_le {r d : ℕ} (h : r ≤ d+1) (b : Bool) (hb : chance (d+1) r b ≠ 0) :
    r - b.toNat ≤ d :=
  match b with
  | true => Nat.sub_le_iff_le_add.mpr h
  | false => Nat.le_of_lt_succ (lt_of_le_of_ne h (fun (e : r=d+1) => hb (by simp [chance,e])))

def fee (p q : ℝ) (d i j : ℕ) : ℝ :=
  if i+j=d then 1 / ((d.choose i:ℝ)*p^i*q^j) else 0

theorem fee_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (d i j : ℕ) :
    0 ≤ fee p q d i j := by unfold fee; split <;> positivity

theorem fee_symm (p q : ℝ) (d i j : ℕ) : fee p q d i j = fee q p d j i :=
  if h : i+j = d then
    have e : d.choose i = d.choose j :=
      (Nat.choose_symm (show i ≤ d by omega)).symm.trans (congrArg (Nat.choose d) (by omega))
    by simp [fee,e,h,add_comm j i,mul_comm,mul_left_comm]
  else by simp [fee,h,add_comm j i]

theorem fee_step (d i j : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    chance (d+1) i true * chance (d+1) j false / p * fee p q d (i-1) j =
      chance (d+1) i true * fee p q (d+1) i j :=
  match i with
  | 0 => by simp [chance]
  | i+1 =>
    if h : i+j=d then
      have e : i+1+j=d+1 := by omega
      have c : (↑(d+1:ℕ):ℝ) * d.choose i =
          ((d+1:ℕ).choose (i+1):ℝ) * ↑(i+1:ℕ) := by exact_mod_cast Nat.add_one_mul_choose_eq d i
      have hi : (d.choose i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hi' : ((d+1:ℕ).choose (i+1):ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      by
        simp only [chance,ite_true,Bool.false_eq_true,ite_false,show d+1-j=i+1 by omega,
          Nat.add_sub_cancel,fee,h,e,pow_succ]
        field_simp
        rw [mul_comm,← c]
    else by simp [fee,h,show i+1+j ≠ d+1 by omega]

def branch (d i j : ℕ) (b : Pair) := chance d i b.1 * chance d j b.2

def toll (p q : ℝ) (b : Pair) :=
  if b = (true,false) then p⁻¹ else if b = (false,true) then q⁻¹ else 0

theorem fee_rec (d i j : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∑ b : Pair, branch (d+1) i j b * toll p q b *
      fee p q d (i-b.1.toNat) (j-b.2.toNat)) = fee p q (d+1) i j :=
  have e : chance (d+1) i false * chance (d+1) j true / q * fee p q d i (j-1) =
      chance (d+1) j true * fee p q (d+1) i j := by
    rw [mul_comm (chance _ i _), fee_symm,fee_step _ _ _ hq hp,fee_symm q]
  have e' : (chance (d+1) i true + chance (d+1) j true) * fee p q (d+1) i j =
      fee p q (d+1) i j :=
    if h : i+j = d+1 then
      by rw [chance,chance,ite_eq_left rfl,ite_eq_left rfl,← add_div,← Nat.cast_add,h,
        div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)),one_mul]
    else by simp [fee,h]
  by simpa [Fintype.sum_prod_type, Fintype.sum_bool, branch, toll, ← div_eq_mul_inv,
    fee_step _ _ _ hp hq, e, add_mul] using e'

def nextK (k : I → A → ℕ) (r s : A → ℕ) : I ⊕ Bool → A × Pair → ℕ
  | .inl i, t => k i t.1
  | .inr true, t => r t.1 - t.2.1.toNat
  | .inr false, t => s t.1 - t.2.2.toNat

def nextB (β : I → ℝ) (d : ℕ) (p q : ℝ) : I ⊕ Bool → ℝ
  | .inl i => β i
  | .inr true => (d:ℝ)*p
  | .inr false => (d:ℝ)*q

def lifted (w : A → ℝ) (d : ℕ) (r s : A → ℕ) (b : Pair) (t : A × Pair) : ℝ :=
  if t.2 = b then w t.1 * branch d (r t.1) (s t.1) b else 0

def paid (w : A → ℝ) (d : ℕ) (r s : A → ℕ) (p q : ℝ) (t : A × Pair) : ℝ :=
  w t.1 * branch d (r t.1) (s t.1) t.2 * toll p q t.2

omit [Fintype A] in
theorem paid_eq (w : A → ℝ) (d : ℕ) (r s : A → ℕ) (p q : ℝ) :
    paid w d r s p q = contracted (lifted w d r s) p q :=
  funext fun ⟨a,x,y⟩ => by cases x <;> cases y <;>
    simp [paid,lifted,toll,contracted,div_eq_mul_inv]

theorem beta_split (β : I → ℝ) (d : ℕ) (p q : ℝ) (z : I ⊕ Bool → ℝ) :
    (∏ i, z i ^ nextB β d p q i) =
    (∏ i, z (.inl i) ^ β i) * (z (.inr true) ^ ((d:ℝ)*p) * z (.inr false) ^ ((d:ℝ)*q)) := by
  simp only [Fintype.prod_sum_type,Fintype.prod_bool,nextB]

omit [Fintype A] in
theorem next_prod {R : Type} [CommSemiring R] (k : I → A → ℕ) (r s : A → ℕ)
    (z : I ⊕ Bool → R) (t : A × Pair) :
    (∏ i, z i ^ nextK k r s i t) = (∏ i, z (.inl i) ^ k i t.1) *
    (z (.inr true) ^ (r t.1 - t.2.1.toNat) * z (.inr false) ^ (s t.1 - t.2.2.toNat)) := by
  simp only [Fintype.prod_sum_type,Fintype.prod_bool,nextK]

theorem lift_R (k : I → A → ℕ) (w : A → ℝ) (d : ℕ) (r s : A → ℕ)
    (z : I ⊕ Bool → ℝ) (x y : ℝ) :
    two (fun b => valR (nextK k r s) (lifted w d r s b) z) firstBit lastBit x y =
      ∑ a, part k w (fun i => z (.inl i)) a *
        mixR d (r a) (z (.inr true)) x * mixR d (s a) (z (.inr false)) y := by
  simp only [two,valR,Fintype.sum_prod_type, next_prod,lifted,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,sum_mul,part,mixR,mul_sum]
  simp only [Fintype.sum_bool, ← sum_add_distrib, branch, firstBit, lastBit]
  exact sum_congr rfl fun _ _ => by ring

theorem lift_C (k : I → A → ℕ) (w : A → ℝ) (d : ℕ) (r s : A → ℕ)
    (z : I ⊕ Bool → ℂ) (x y : ℂ) :
    two (fun b => valC (nextK k r s) (lifted w d r s b) z) firstBit lastBit x y =
      ∑ a, part k (fun a => (w a:ℂ)) (fun i => z (.inl i)) a *
        release d (r a) (z (.inr true)) x * release d (s a) (z (.inr false)) y := by
  simp only [two,valC,form,apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_mul,Fintype.sum_prod_type, next_prod,lifted,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,sum_mul,part,release,mul_sum]
  simp only [Fintype.sum_bool, ← sum_add_distrib, branch, Complex.ofReal_mul, firstBit, lastBit]
  exact sum_congr rfl fun _ _ => by ring

variable {k : I → A → ℕ} {w : A → ℝ} {r s : A → ℕ} {p q : ℝ} {d : ℕ} {β : I → ℝ}

theorem Duo.split_stable (h : Duo (d+1) p q k w β r s) :
    pairStable (nextK k r s) (lifted w (d+1) r s) :=
  fun z hz x y hx hy =>
    let a := fun i => z (.inl i)
    let v := part k (fun u => (w u:ℂ)) a
    have support (u : A) (hu : v u ≠ 0) : w u ≠ 0 :=
      Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hu)
    ne_of_eq_of_ne (lift_C k w _ r s z x y) (polar_two (Nat.succ_pos _) v r s
      (fun u hu => h.left u (support u hu)) (fun u hu => h.right u (support u hu))
      (h.stable a fun _ => hz _) (hz _) (hz _) hx hy)

theorem Duo.split_bound (h : Duo (d+1) p q k w β r s) (z : I ⊕ Bool → ℝ) (hz : ∀ i, 0 < z i)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∏ i, z i ^ nextB β d p q i) * (x ^ p * y ^ q) ≤
      two (fun b => valR (nextK k r s) (lifted w (d+1) r s b) z) firstBit lastBit x y :=
  let z' := fun i => z (.inl i)
  let u := z (.inr true)
  let v := z (.inr false)
  let a := mean (d+1) u x
  let b := mean (d+1) v y
  have ha : 0 < a := mean_pos _ (hz _) hx
  have hb : 0 < b := mean_pos _ (hz _) hy
  have he (t : A) : part k w z' t * a ^ r t * b ^ s t ≤
      part k w z' t * mixR (d+1) (r t) u x * mixR (d+1) (s t) v y :=
    if ht : w t = 0 then by simp [part,ht]
    else
      have hw : 0 ≤ part k w z' t :=
        mul_nonneg (h.nonneg t) (prod_nonneg fun _ _ => pow_nonneg (hz _).le _)
      have hm : a ^ r t ≤ mixR (d+1) (r t) u x :=
        mean_bound (Nat.succ_pos d) (h.left t ht) (hz _) hx
      mul_le_mul (mul_le_mul_of_nonneg_left hm hw)
        (mean_bound (Nat.succ_pos d) (h.right t ht) (hz _) hy)
        (pow_pos hb _).le (mul_nonneg hw ((pow_pos ha _).le.trans hm))
  calc
    _ = (∏ i, z' i ^ β i) * (a^((↑(d+1:ℕ):ℝ)*p) * b^((↑(d+1:ℕ):ℝ)*q)) := by
      rw [beta_split, mean_eq d p (hz (.inr true)) hx,
        mean_eq d q (hz (.inr false)) hy]
      simp only [z', mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := (h.bound _ (fun _ => hz _) a b ha hb).trans
      ((sum_le_sum (fun t _ => he t)).trans_eq (lift_R k w _ r s z x y).symm)

theorem two_expand (f : Pair → ℝ) (x y : ℝ) :
    two f firstBit lastBit x y =
    f (false,false) + f (true,false)*x + f (false,true)*y + f (true,true)*x*y := by
  simp [two,Fintype.sum_prod_type,firstBit,lastBit,add_comm,add_assoc,add_left_comm]

theorem Duo.next (h : Duo (d+1) p q k w β r s) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) :
    Good (nextK k r s) (paid w (d+1) r s p q) (nextB β d p q) :=
  let f := lifted w (d+1) r s
  have hf : ∀ b a, 0 ≤ f b a :=
    fun b a => ite_nonneg (mul_nonneg (h.nonneg _)
      (mul_nonneg (chance_nonneg ..) (chance_nonneg ..))) le_rfl
  have hw : ∀ a, 0 ≤ contracted f p q a := fun a =>
    add_nonneg (div_nonneg (hf _ _) hp.le) (div_nonneg (hf _ _) hq.le)
  have H := binary_pair _ f h.split_stable hf (nextB β d p q) hp hq hpq (L:=1) one_pos
    (fun z hz x y hx hy => by simpa only [one_mul, two_expand] using h.split_bound z hz x y hx hy)
  (paid_eq w (d+1) r s p q).symm ▸
    (⟨hw,H.1,fun z hz => by simpa only [one_mul] using H.2 z hz⟩ :
      Good (nextK k r s) (contracted f p q) (nextB β d p q))

def decorate {R : Type} (z : I → R) (x y : R) : I ⊕ Bool → R :=
  Sum.elim z fun b => if b then x else y

theorem Duo.after (h : Duo (d+1) p q k w β r s) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) :
    Duo d p q (fun i (a : A × Pair) => k i a.1) (paid w (d+1) r s p q) β
      (fun a => r a.1 - a.2.1.toNat) (fun a => s a.1 - a.2.2.toNat) :=
  have H := h.next hp hq hpq
  have hn {t} (ht : paid w (d+1) r s p q t ≠ 0) :=
    left_ne_zero_of_mul ht
  ⟨H.nonneg,
    fun t ht => tail_le (h.left t.1 (left_ne_zero_of_mul (hn ht))) _
      (left_ne_zero_of_mul (right_ne_zero_of_mul (hn ht))),
    fun t ht => tail_le (h.right t.1 (left_ne_zero_of_mul (hn ht))) _
      (right_ne_zero_of_mul (right_ne_zero_of_mul (hn ht))),
    fun z hz x y hx hy =>
      have hu : ∀ i, Up (decorate z x y i)
        | .inl i => hz i
        | .inr true => hx
        | .inr false => hy
      by simpa only [form, next_prod, part, decorate, Sum.elim_inl, Sum.elim_inr,
        ite_true,Bool.false_eq_true,ite_false,mul_assoc] using H.stable _ hu,
    fun z hz x y hx hy =>
      have hu : ∀ i, 0 < decorate z x y i
        | .inl i => hz i
        | .inr true => hx
        | .inr false => hy
      by simpa only [valR, next_prod, part, two, beta_split, decorate, Sum.elim_inl,
        Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,mul_assoc] using H.bound _ hu⟩

theorem Duo.vacant (h : Duo 0 p q k w β r s) : Good k w β :=
  have e (a : A) : r a = 0 ∧ s a = 0 ∨ w a = 0 :=
    if ha : w a = 0 then Or.inr ha else
      Or.inl ⟨Nat.eq_zero_of_le_zero (h.left a ha),Nat.eq_zero_of_le_zero (h.right a ha)⟩
  ⟨h.nonneg,fun z hz =>
    have hi : Up Complex.I := by simp [Up]
    ne_of_eq_of_ne (sum_congr rfl fun a _ => by
      rcases e a with ⟨u,v⟩|e' <;> simp [part, *]) (h.stable z hz _ _ hi hi),
    fun z hz => by simpa [valR,two,part] using h.bound z hz 1 1 one_pos one_pos⟩

theorem collapse {R : Type} [CommSemiring R] [Algebra ℝ R]
    (hp : 0 < p) (hq : 0 < q) (r s : A → ℕ) (f : A → R) (w : A → ℝ) (d : ℕ) :
    (∑ t : A × Pair, algebraMap ℝ R (paid w (d+1) r s p q t *
      fee p q d (r t.1 - t.2.1.toNat) (s t.1 - t.2.2.toNat)) * f t.1) =
    ∑ a, algebraMap ℝ R (w a * fee p q (d+1) (r a) (s a)) * f a :=
  (Fintype.sum_prod_type _).trans (sum_congr rfl fun a _ => by
    dsimp only
    rw [← sum_mul, ← map_sum, ← fee_rec _ _ _ hp hq, mul_sum]
    simp only [paid,mul_assoc])

/-- Exact total charge for matching a group of any size, even when
some of the count pairs are absent from the support. -/
theorem Duo.close (h : Duo d p q k w β r s) (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) :
    Good k (fun a => w a * fee p q d (r a) (s a)) β := by
  induction d generalizing A with
  | zero =>
    have e : (fun a => w a * fee p q 0 (r a) (s a)) = w :=
      funext fun a => if ha : w a = 0 then by simp [ha] else by
        simp [fee,Nat.eq_zero_of_le_zero (h.left a ha), Nat.eq_zero_of_le_zero (h.right a ha)]
    exact e.symm ▸ h.vacant
  | succ d ih =>
    have ht := ih (h.after hp hq hpq)
    exact ⟨fun a => mul_nonneg (h.nonneg a) (fee_nonneg hp hq _ _ _),
      fun z hz => ne_of_eq_of_ne
        (collapse hp hq r s (fun a => ∏ i, z i ^ k i a) w d).symm (ht.stable _ hz),
      fun z hz => (ht.bound z hz).trans_eq
        (collapse hp hq r s (fun a => ∏ i, z i ^ k i a) w d)⟩

end Margin.Binary
