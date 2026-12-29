module

public import GroupChoose

@[expose] public section

/-! Polarization into several groups of equal arguments, including empty groups. -/
noncomputable section
namespace Margin.Sample
open Finset Polynomial Margin.Polar
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type} [Fintype I] [DecidableEq I] {n r : ℕ}


def addOne (c : I → ℕ) (i : I) (j : I) := c j + if j = i then 1 else 0

theorem sum_addOne (c : I → ℕ) (i : I) : ∑ j, addOne c i j = (∑ j, c j)+1 := by
  simp [addOne,sum_add_distrib]

theorem prod_addOne (c : I → ℕ) (i : I) (z : I → ℂ) :
    (∏ j, (1+C (z j)*X)^(addOne c i j)) =
    (∏ j, (1+C (z j)*X)^c j) * (1+C (z i)*X) := by
  simp only [addOne,pow_add,prod_mul_distrib]
  simp [apply_ite]

theorem E_addOne (c : I → ℕ) (i : I) (z : I → ℂ) (r : ℕ) :
    E (addOne c i) (r+1) z = E c (r+1) z + z i * E c r z := by
  rw [E,prod_addOne,mul_add,mul_one,← mul_assoc,coeff_add,coeff_mul_X,mul_comm _ (C _),coeff_C_mul]
  rfl

omit [DecidableEq I] in
theorem E_zero (c : I → ℕ) (z : I → ℂ) : E c 0 z = 1 := by
  rw [E,coeff_zero_eq_eval_zero]
  simp only [eval_prod,eval_pow,eval_add,eval_one,eval_mul,eval_X,mul_zero,add_zero,one_pow,prod_const_one]

omit [DecidableEq I] in
theorem E_excess (c : I → ℕ) (z : I → ℂ) (hr : ∑ i, c i < r) :
    E c r z = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    ((natDegree_prod_le _ _).trans (sum_le_sum fun i _ => by
      simpa only [natDegree_pow, ← C_1, natDegree_C_add,natDegree_X,mul_one] using
        Nat.mul_le_mul_left (c i) (natDegree_C_mul_le (z i) X))) hr)

omit [DecidableEq I] in
theorem down (c : I → ℕ) (hc : ∑ j, c j = n) (z : I → ℂ) (hr : r ≤ n+1) :
    (chance (n+1) r false : ℂ) * average c r z =
      E c r z / ((n+1).choose r:ℂ) :=
  if h : r ≤ n then
    have e : (n.choose r:ℂ)*(↑(n+1:ℕ):ℂ) = ((n+1).choose r:ℂ) * ↑(n+1-r:ℕ) :=
      by exact_mod_cast Nat.choose_mul_succ_eq n r
    have h₀ := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.choose_pos h).ne'
    have h₁ := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.choose_pos hr).ne'
    have hd := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.succ_ne_zero n)
    by
      simp only [chance, Bool.false_eq_true,ite_false,Complex.ofReal_div, Complex.ofReal_natCast,
        average,hc]
      field_simp
      linear_combination -E c r z * e
  else by simp [average,E_excess c z (hc.trans_lt (lt_of_not_ge h))]

omit [DecidableEq I] in
theorem up (c : I → ℕ) (hc : ∑ j, c j = n) (z : I → ℂ) (hr : r ≤ n) :
    (chance (n+1) (r+1) true : ℂ) * average c r z =
      E c r z / ((n+1).choose (r+1):ℂ) :=
  have e : (↑(n+1:ℕ):ℂ)*(n.choose r:ℂ) = ((n+1).choose (r+1):ℂ) * ↑(r+1:ℕ) :=
    by exact_mod_cast Nat.add_one_mul_choose_eq n r
  have h₀ := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.choose_pos hr).ne'
  have h₁ := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.choose_pos (Nat.succ_le_succ hr)).ne'
  have hd := Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.succ_ne_zero n)
  by
    simp only [chance,ite_true,Complex.ofReal_div,Complex.ofReal_natCast,average,hc]
    field_simp
    linear_combination -E c r z * e

theorem step (c : I → ℕ) (hc : ∑ j, c j = n) (i : I) (z : I → ℂ) (hr : r ≤ n+1) :
    average (addOne c i) r z =
      ∑ b : Bool, ((chance (n+1) r b:ℂ) * z i ^ b.toNat) * average c (r-b.toNat) z :=
  match r with
  | 0 => by simp [average,E_zero,chance,div_self (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)]
  | r+1 => by
    rw [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, pow_zero, pow_one,
      Nat.sub_zero,Nat.add_sub_cancel,mul_one,mul_right_comm _ (z i),up c hc z (Nat.le_of_succ_le_succ hr),
      down c hc z hr, average, E_addOne, sum_addOne, hc, add_div]
    ring

omit [DecidableEq I] in
theorem chance_support {d j : ℕ} {b : Bool} (hj : j ≤ d+1)
    (h : (chance (d+1) j b:ℂ) ≠ 0) : j - b.toNat ≤ d :=
  match b with
  | true => Nat.sub_le_iff_le_add.mpr hj
  | false => Nat.le_of_lt_succ (lt_of_le_of_ne hj (fun (e : j = d+1) => h (by simp [e,chance])))

theorem extract {c : I → ℕ} (h : ∑ i, c i = n+1) :
    ∃ (i : I) (v : I → ℕ), (∑ j, v j) = n ∧ c = addOne v i :=
  let ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne (Nat.succ_ne_zero _))
  let v := Function.update c i (c i-1)
  have e : c = addOne v i := funext fun j =>
    if hj : j=i then by simp [addOne,hj,v,Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    else by simp [addOne,v,hj]
  ⟨i,v,Nat.succ.inj ((sum_addOne v i).symm.trans ((congrArg (fun t : I → ℕ => ∑ j, t j) e.symm).trans h)),e⟩

variable {A : Type} [Fintype A]

theorem polarize (c : I → ℕ) (hc : ∑ j, c j = n) (w : A → ℂ) (r : A → ℕ)
    (hr : ∀ a, w a ≠ 0 → r a ≤ n)
    (h : ∀ x, Up x → (∑ a, w a * x ^ r a) ≠ 0)
    (z : I → ℂ) (hz : ∀ j, Up (z j)) :
    (∑ a, w a * average c (r a) z) ≠ 0 := by
  induction n generalizing A c with
  | zero =>
    have hh (a : A) : w a * average c (r a) z = w a * Complex.I ^ r a :=
      if e : w a = 0 then by simp [e] else
        by simp [average,Nat.eq_zero_of_le_zero (hr a e),E_zero]
    exact ne_of_eq_of_ne (sum_congr rfl fun a _ => hh a) (h _ (by simp [Up]))
  | succ n ih =>
    obtain ⟨i,v,hv,rfl⟩ := extract hc
    let u : A × Bool → ℂ := fun t =>
      w t.1 * ((chance (n+1) (r t.1) t.2:ℂ) * z i ^ t.2.toNat)
    let l : A × Bool → ℕ := fun t => r t.1 - t.2.toNat
    have hl (t : A × Bool) (ht : u t ≠ 0) : l t ≤ n :=
      chance_support (hr _ (left_ne_zero_of_mul ht)) (left_ne_zero_of_mul (right_ne_zero_of_mul ht))
    have hn (x : ℂ) (hx : Up x) : (∑ t, u t * x ^ l t) ≠ 0 :=
      ne_of_eq_of_ne (by
        simp only [Fintype.sum_prod_type, u, l, release, mul_sum, mul_assoc])
        (Margin.Polar.single (Nat.succ_pos n) w r hr h hx (hz i))
    have he (a : A) :
        w a * average (addOne v i) (r a) z =
          ∑ b : Bool, u (a,b) * average v (l (a,b)) z :=
      if ha : w a = 0 then by simp [ha,u]
      else by simp only [step v hv i z (hr a ha),mul_sum,u,l,mul_assoc]
    exact ne_of_eq_of_ne ((sum_congr rfl (fun a _ => he a)).trans
      (Fintype.sum_prod_type (fun a => u a * average v (l a) z)).symm) (ih v hv u l hl hn)

theorem average_ne (c : I → ℕ) (hc : ∑ j, c j = n) (hr : r ≤ n)
    (z : I → ℂ) (hz : ∀ j, Up (z j)) : average c r z ≠ 0 := by
  simpa using polarize c hc (fun _ : Unit => 1) (fun _ => r)
    (fun _ _ => hr) (fun x hx => by simpa using pow_ne_zero r (up_ne hx)) z hz

/-- The exponent change may have either sign. At zero-weight configurations
there is no restriction on the chosen exponent. -/
theorem transfer (c : I → ℕ) (hc : ∑ j, c j = n) (w : A → ℂ) (r s : A → ℕ) (u v : ℕ)
    (hr : ∀ a, w a ≠ 0 → r a ≤ n)
    (shift : ∀ a, w a ≠ 0 → r a + u = s a + v)
    (h : ∀ x, Up x → (∑ a, w a * x ^ s a) ≠ 0)
    (z : I → ℂ) (hz : ∀ j, Up (z j)) :
    (∑ a, w a * average c (r a) z) ≠ 0 :=
  polarize c hc w r hr (fun x hx =>
    have e (a : A) : w a * x ^ r a * x^u = w a * x ^ s a * x^v :=
      if ha : w a = 0 then by simp [ha] else by rw [mul_assoc,← pow_add,shift a ha,pow_add,mul_assoc]
    left_ne_zero_of_mul (b:=x^u) (ne_of_eq_of_ne (by simp only [sum_mul,e])
      (mul_ne_zero (h x hx) (pow_ne_zero v (up_ne hx))))) z hz

end Margin.Sample
