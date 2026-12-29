module

public import VertexLaw

@[expose] public section

/-! The normalized matching kernel at a leaf preserves every vertex law. -/
noncomputable section
namespace Margin.Sample.Setup
open Finset Margin.Polar
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {n : ℕ} {P : Setup V I n} {u v : Port V I} {w : State V I n → ℝ}


structure Adj (P : Setup V I n) (u v : Port V I) : Prop where
  diff : u.1 ≠ v.1
  same : P.width u = P.width v
  quota : P.quota u.1 + P.quota v.1 = n

def mass (P : Setup V I n) (u : Port V I) (s : ℕ) := hyper n (P.quota u.1) (P.width u) s

def K (P : Setup V I n) (u v : Port V I) (a : State V I n) :=
  if size u a + size v a = P.width u then (P.mass u (size u a))⁻¹ else 0

def want (P : Setup V I n) (u : Port V I) (a : State V I n) := P.width u - size u a

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem Adj.symm (h : P.Adj u v) : P.Adj v u :=
  ⟨h.diff.symm,h.same.symm,(add_comm ..).trans h.quota⟩

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem K_nonneg (P : Setup V I n) (u v : Port V I) (a : State V I n) :
    0 ≤ P.K u v a := by unfold K mass hyper; split_ifs <;> positivity

omit [DecidableEq I] [DecidableEq V] in
theorem Adj.feasible (h : P.Adj u v) {a : State V I n} (ha : P.base a ≠ 0) :
    P.want u a ≤ P.width v ∧ P.want u a ≤ P.quota v.1 ∧
      P.quota v.1 - P.want u a ≤ n-P.width v :=
  have := P.bounds ha u
  have := h.same
  have := h.quota
  have := P.width_le u
  by unfold want; omega

omit [DecidableEq I] [DecidableEq V] in
theorem mass_pos {a : State V I n} (ha : P.base a ≠ 0) (u : Port V I) :
    0 < P.mass u (size u a) :=
  have e := P.bounds ha u
  hyper_pos (P.le _) e.1 e.2.1 e.2.2

omit [DecidableEq I] [DecidableEq V] in
theorem Adj.mass_eq (h : P.Adj u v) {a : State V I n} (ha : P.base a ≠ 0) :
    P.mass v (P.want u a) = P.mass u (size u a) :=
  have hi := P.bounds ha u
  have hm := (h.feasible ha).2.1
  by rw [mass,mass, ← h.same,
    hyper_symm h.quota (Nat.add_sub_of_le hi.1) (P.width_le u) hi.2.1 hm,want]

omit [DecidableEq I] [DecidableEq V] in
theorem Adj.flip (h : P.Adj u v) {a : State V I n} (ha : P.base a ≠ 0) :
    P.K u v a = P.K v u a :=
  if e : size u a + size v a = P.width u then
    have ew : P.want u a = size v a := by unfold want; omega
    by simp [K,e,← h.same,add_comm (size v a),← h.mass_eq ha,ew]
  else by simp [K,e,← h.same,add_comm (size v a)]

omit [Fintype V] [DecidableEq I] in
theorem Adj.refresh (h : P.Adj u v) (a : State V I n) (y : Row I n) :
    P.K u v (Function.update a v.1 y) =
      if size u a + (y v.2).val = P.width u then (P.mass u (size u a))⁻¹ else 0 := by
  simp [K,size,Function.update_of_ne h.diff]
  rfl

omit [DecidableEq V] in
theorem Adj.edge_sum (h : P.Adj u v) {a : State V I n} (ha : P.base a ≠ 0) :
    (∑ y, if size u a + (y v.2).val = P.width u then P.dist v.1 y else 0) =
      P.mass u (size u a) :=
  have hl := (P.bounds ha u).1
  have e (y : Row I n) : size u a + (y v.2).val = P.width u ↔ (y v.2).val = P.want u a :=
    by unfold want; omega
  by simpa only [e,dist] using (marginal (r:=P.quota v.1) (P.total v.1) v.2
    (P.want u a)).trans (h.mass_eq ha)

omit [Fintype V] [DecidableEq V] in
theorem Adj.row_sum (h : P.Adj u v) (y : Row I n) (hy : P.dist v.1 y ≠ 0) :
    (∑ x : Row I n, P.dist u.1 x *
      (if (x u.2).val + (y v.2).val = P.width u then (P.mass u (x u.2).val)⁻¹ else 0)) = 1 :=
  let j := P.width u - (y v.2).val
  have hy' := law_bound (P.total v.1) hy v.2
  have hi : (y v.2).val ≤ P.width u :=
    hy'.1.trans_eq h.same.symm
  have ht : j ≤ P.quota u.1 ∧ P.quota u.1 - j ≤ n - P.width u := by
    have := h.quota
    have e : P.sizes v.1 v.2 = P.width u := h.same.symm
    have := P.width_le u
    unfold j
    omega
  have pos : 0 < P.mass u j := hyper_pos (P.le _) (Nat.sub_le ..) ht.1 ht.2
  have eq (x : Row I n) : P.dist u.1 x *
      (if (x u.2).val + (y v.2).val = P.width u then (P.mass u (x u.2).val)⁻¹ else 0) =
        (if (x u.2).val = j then P.dist u.1 x else 0) * (P.mass u j)⁻¹ :=
    if e : (x u.2).val = j then by simp only [e,ite_true, show j + (y v.2).val = P.width u from Nat.sub_add_cancel hi]
    else by simp [e,show (x u.2).val + (y v.2).val ≠ P.width u from by unfold j at e; omega]
  calc
    _ = (∑ x, if (x u.2).val=j then P.dist u.1 x else 0) * (P.mass u j)⁻¹ :=
      (sum_congr rfl (fun x _ => eq x)).trans (sum_mul ..).symm
    _ = _ := by rw [show (∑ x, if (x u.2).val=j then P.dist u.1 x else 0) =
      P.mass u j from marginal (P.total u.1) u.2 j,mul_inv_cancel₀ pos.ne']

omit [DecidableEq V] in
theorem Adj.condition (h : P.Adj u v) {a : State V I n} (ha : P.base a ≠ 0)
    (z : {i // i ≠ v.2} → ℂ) :
    (∑ y, (P.dist v.1 y:ℂ) *
      (((if size u a + (y v.2).val = P.width u then (P.mass u (size u a))⁻¹ else 0 : ℝ) : ℂ) *
        ∏ i, z i ^ (y i.val).val)) =
      average (rest v.2 (P.sizes v.1)) (P.quota v.1-P.want u a) z :=
  have hf := h.feasible ha
  have hi := (P.bounds ha u).1
  have he := restricted (P.total v.1) v.2 hf.1 hf.2.1 hf.2.2 z
  have hm : hyper n (P.quota v.1) (P.sizes v.1 v.2) (P.want u a) = P.mass u (size u a) := h.mass_eq ha
  have e (y : Row I n) : size u a + (y v.2).val = P.width u ↔ (y v.2).val = P.want u a :=
    by unfold want; omega
  have hp := Complex.ofReal_ne_zero.mpr (mass_pos ha u).ne'
  by
    rw [hm] at he
    have he' := congrArg (fun t : ℂ => t * (P.mass u (size u a):ℂ)⁻¹) he
    simp only [mul_right_comm _ (average _ _ _), mul_inv_cancel₀ hp,one_mul,sum_mul,ite_mul,zero_mul] at he'
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_inv,Complex.ofReal_zero,ite_mul,
      zero_mul,mul_ite,mul_zero,dist,e,mul_assoc,mul_left_comm,mul_comm] using he'

theorem Adj.integral (h : P.Adj u v) (hw : P.Valid w) (hf : P.Free v.1 w)
    (f : State V I n → ℝ) (hc : ∀ a y, f (Function.update a v.1 y) = f a) :
    (∑ a, w a * P.K u v a * f a) = ∑ a, w a * f a :=
  have hh (a : State V I n) (ha : P.base a ≠ 0) :
      (∑ y, P.dist v.1 y * (P.K u v (Function.update a v.1 y) * f (Function.update a v.1 y))) =
        f a :=
    have H := h.edge_sum ha
    have hp := mass_pos ha u
    by
      simp only [h.refresh, hc, ← mul_assoc,← sum_mul]
      simpa only [mul_ite,mul_zero,sum_mul,ite_mul,zero_mul] using
        congrArg (· * f a) ((congrArg (· * (P.mass u (size u a))⁻¹) H).trans
          (mul_inv_cancel₀ hp.ne')) |>.trans (one_mul _)
  have H : (∑ a, w a * (P.K u v a * f a)) = ∑ a, w a * f a :=
    (hf.integrate (R:=ℝ) (fun a => P.K u v a * f a)).trans (sum_congr rfl fun a _ =>
      if ha : w a = 0 then by simp [ha]
      else congrArg (w a * ·) (hh a (hw _ ha)))
  by simpa only [mul_assoc] using H

theorem Adj.inherit (h : P.Adj u v) (hf : P.Free v.1 w)
    (hm : P.Marginal w) (f : Row I n → ℝ) :
    (∑ a, w a * P.K u v a * f (a v.1)) = ∑ y, P.dist v.1 y * f y :=
  let t (a : State V I n) (y : Row I n) :=
    if size u a + (y v.2).val = P.width u then (P.mass u (size u a))⁻¹ else (0:ℝ)
  have eq (y : Row I n) (hy : P.dist v.1 y ≠ 0) : ∑ a, w a * t a y = 1 :=
    (hm u.1 (fun x => if (x u.2).val + (y v.2).val = P.width u then
      (P.mass u (x u.2).val)⁻¹ else 0)).trans (h.row_sum y hy)
  have he := hf.integrate (R:=ℝ) (fun a => P.K u v a * f (a v.1))
  calc
    _ = ∑ y, (P.dist v.1 y * f y) * ∑ a, w a * t a y := by
      simp only [show ∀ x, algebraMap ℝ ℝ x = x from fun x => rfl, h.refresh,Function.update_self] at he
      simp only [mul_assoc,he,mul_sum,t]
      rw [sum_comm]
      simp only [mul_comm,mul_left_comm]
    _ = _ := sum_congr rfl fun y _ => if hy : P.dist v.1 y = 0 then by simp [hy]
      else by rw [eq y hy,mul_one]

theorem Adj.marginal (h : P.Adj u v) (hw : P.Valid w) (hf : P.Free v.1 w) (hm : P.Marginal w) :
    P.Marginal (fun a => w a * P.K u v a) :=
  fun i f => if hi : i = v.1 then by subst i; exact h.inherit hf hm f
    else (h.integral hw hf (fun a => f (a i)) (fun a y =>
      congrArg f (Function.update_of_ne hi y a))).trans (hm i f)

variable {M : Finset (Port V I)}

theorem separate {T : Type} [CommMonoid T] (z : Port V I → T)
    (a : State V I n) (hu : u ∉ M) :
    (∏ e, z e ^ expn M e a) = z u ^ size u a * ∏ e, z e ^ expn (insert u M) e a :=
  have point (e : Port V I) :
      z e ^ expn M e a = (if e=u then z e ^ size e a else 1) * z e ^ expn (insert u M) e a :=
    if he : e=u then by simp [expn,he,hu] else by simp [expn,he]
  by simp only [point,prod_mul_distrib,Fintype.prod_ite_eq']

def outside (M : Finset (Port V I)) (v : V) (z : Port V I → ℂ) (a : State V I n) :=
  ∏ t : {t // t ≠ v}, ∏ i, z (t.val,i) ^ expn M (t.val,i) a

def freeAt (M : Finset (Port V I)) (v : V) : Prop := ∀ j, (v,j) ∉ M

def oldValues (v u : Port V I) (z : Port V I → ℂ) (x : ℂ) (e : Port V I) :=
  if e.1=v.1 then Complex.I else if e=u then x else z e

theorem old_factor (hu : u ∉ M) (hd : u.1 ≠ v.1) (hv : freeAt M v.1)
    {a : State V I n} (ha : P.base a ≠ 0) (z : Port V I → ℂ) (x : ℂ) :
    (∏ e, oldValues v u z x e ^ expn M e a) =
      x ^ size u a * (Complex.I ^ P.quota v.1 * outside (insert u M) v.1 z a) :=
  have hh (i : I) : expn (insert u M) (v.1,i) a = (a v.1 i).val := by
    simp [expn,size,hv i,show (v.1,i) ≠ u from fun e => hd (by simpa only using congrArg Prod.fst e.symm)]
  have ho (t : {t // t ≠ v.1}) (i : I) :
      oldValues v u z x (t.val,i) ^ expn (insert u M) (t.val,i) a =
        z (t.val,i) ^ expn (insert u M) (t.val,i) a :=
    if e : (t.val,i) = u then by simp [expn,e]
    else by simp [oldValues,t.property,e]
  by
    rw [separate _ _ hu,Fintype.prod_prod_type,Fintype.prod_eq_mul_prod_subtype_ne _ v.1]
    simp only [hh,ho,show oldValues v u z x u = x by simp [oldValues,hd],
      show ∀ i, oldValues v u z x (v.1,i) = Complex.I by simp [oldValues],
      prod_pow_eq_pow_sum,(P.raw_spec ha _).1,outside]

theorem new_factor (hv : freeAt M v.1) (hd : u.1 ≠ v.1)
    (a : State V I n) (y : Row I n) (z : Port V I → ℂ) :
    (∏ e, z e ^ expn (insert v (insert u M)) e (Function.update a v.1 y)) =
      (∏ i : {i // i ≠ v.2}, z (v.1,i.val) ^ (y i.val).val) *
        outside (insert u M) v.1 z a :=
  have hh (i : {i // i ≠ v.2}) : expn (insert v (insert u M)) (v.1,i.val)
      (Function.update a v.1 y) = (y i.val).val := by
    simp [expn,size,hv i.val,show (v.1,i.val) ≠ u from fun e => hd (by simpa only using congrArg Prod.fst e.symm),
      show (v.1,i.val) ≠ v from fun e => i.property (congrArg Prod.snd e)]
  have ho (t : {t // t ≠ v.1}) (i : I) :
      expn (insert v (insert u M)) (t.val,i) (Function.update a v.1 y) =
        expn (insert u M) (t.val,i) a := by
    simp [expn,size,show (t.val,i) ≠ v from fun e => t.property (congrArg Prod.fst e),
      Function.update_of_ne t.property]
  by
    rw [Fintype.prod_prod_type, Fintype.prod_eq_mul_prod_subtype_ne _ v.1,
      Fintype.prod_eq_mul_prod_subtype_ne _ v.2]
    have he : expn (insert v (insert u M)) v (Function.update a v.1 y) = 0 := by simp [expn]
    simp only [hh,ho,Prod.mk.eta,he,pow_zero,one_mul,outside]

theorem Adj.old_poly (h : P.Adj u v) (hw : P.Valid w) (hp : Poly M w)
    (hu : u ∉ M) (hv : freeAt M v.1) (z : Port V I → ℂ) (hz : ∀ e, Up (z e))
    (x : ℂ) (hx : Up x) :
    (∑ a, ((w a:ℂ) * outside (insert u M) v.1 z a) * x ^ size u a) ≠ 0 :=
  have h₀ (e : Port V I) : Up (oldValues v u z x e) :=
    if he : e.1 = v.1 then by simp [oldValues,he,Up]
    else if ee : e=u then by simpa [oldValues,he,ee,h.diff] using hx
    else by simpa [oldValues,he,ee] using hz e
  have heq (a : State V I n) : (w a:ℂ) * outside (insert u M) v.1 z a * x ^ size u a *
      Complex.I ^ P.quota v.1 =
       w a * ∏ e, oldValues v u z x e ^ expn M e a :=
    if ha : w a=0 then by simp [ha] else
      by rw [old_factor hu h.diff hv (hw a ha) z x]; ring
  left_ne_zero_of_mul (b:=Complex.I ^ P.quota v.1) (ne_of_eq_of_ne
    ((sum_mul ..).trans (sum_congr rfl fun a _ => heq a)) (hp _ h₀))

theorem Adj.new_poly (h : P.Adj u v) (hw : P.Valid w) (hf : P.Free v.1 w)
    (hv : freeAt M v.1) (z : Port V I → ℂ) :
    form (expn (insert v (insert u M))) (fun a => ((w a * P.K u v a:ℝ):ℂ)) z =
    ∑ a, ((w a:ℂ) * outside (insert u M) v.1 z a) *
      average (rest v.2 (P.sizes v.1)) (P.quota v.1-P.want u a) (fun i => z (v.1,i.val)) :=
  let f := fun a => (P.K u v a:ℂ) * ∏ e, z e ^ expn (insert v (insert u M)) e a
  have hf' := hf.integrate (R:=ℂ) f
  have he : form (expn (insert v (insert u M))) (fun a => ((w a * P.K u v a:ℝ):ℂ)) z =
      ∑ a, (w a:ℂ) * ∑ y, (P.dist v.1 y:ℂ) * f (Function.update a v.1 y) := by
    simpa only [form,Complex.ofReal_mul, show ∀ x, algebraMap ℝ ℂ x = (x:ℂ) from fun _ => rfl,
      f,mul_assoc] using hf'
  he.trans (sum_congr rfl fun a _ =>
    if ha : w a=0 then by simp [ha]
    else by
      rw [← h.condition (hw a ha)]
      simp only [f, h.refresh, new_factor hv h.diff, mul_sum, mul_left_comm, mul_assoc, mul_comm])

theorem Adj.stable (h : P.Adj u v) (hw : P.Valid w) (hf : P.Free v.1 w) (hp : Poly M w)
    (hu : u ∉ M) (hv : freeAt M v.1) :
    Poly (insert v (insert u M)) (fun a => w a * P.K u v a) :=
  fun z hz =>
    let f := fun a => (w a:ℂ) * outside (insert u M) v.1 z a
    let r := fun a => P.quota v.1 - P.want u a
    have val (a : State V I n) (ha : f a ≠ 0) : P.base a ≠ 0 :=
      hw a (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul ha))
    have hr (a) (ha : f a ≠ 0) : r a ≤ n - P.width v :=
      (h.feasible (val a ha)).2.2
    have hs (a) (ha : f a ≠ 0) : r a + P.width u = size u a + P.quota v.1 :=
      have hu' := (P.bounds (val a ha) u).1
      have hv' := (h.feasible (val a ha)).2.1
      by unfold r; unfold want at *; omega
    ne_of_eq_of_ne (h.new_poly hw hf hv z) (transfer _ (outside_total (P.total v.1) v.2)
      f r (size u) (P.width u) (P.quota v.1) hr hs (h.old_poly hw hp hu hv z hz)
      (fun i => z (v.1,i.val)) (fun _ => hz _))

end Margin.Sample.Setup
