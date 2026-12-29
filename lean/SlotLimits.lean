module

public import SlotPolar

@[expose] public section

/-! Stability at coefficient limits. Use a line to an explicit nonzero evaluation.
A polynomial with no zeros above the real axis has controlled relative
growth in that half-plane, uniformly over all its coefficients. -/
noncomputable section
namespace Margin.Polar
open Finset Polynomial Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 550000


theorem product_estimate {x y : ℂ} {M : ℝ} (hM : 1 ≤ M) (s : Multiset ℂ) :
    (∀ r ∈ s, ‖y-r‖ ≤ M * ‖x-r‖) →
    ‖(s.map (y - ·)).prod‖ ≤ M^s.card * ‖(s.map (x - ·)).prod‖ :=
  Multiset.induction_on s
    (fun _ => by simp)
    (fun r t ih h =>
      have h' := mul_le_mul (h r (Multiset.mem_cons_self _ _))
        (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hM) (norm_nonneg _))
      by simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ,
        norm_mul, mul_left_comm, mul_comm, mul_assoc] using h')

theorem growth {p : ℂ[X]} {d : ℕ} (hp : p.natDegree ≤ d) {R : ℝ} (hr : 0 < R)
    (hn : ∀ z : ℂ, ‖z‖ < R → p.eval z ≠ 0) :
    ‖p.eval 1‖ ≤ (1 + R⁻¹)^d * ‖p.eval 0‖ :=
  have h0 : p ≠ 0 := fun e => hn 0 (by simpa) (by simp [e])
  have hm : 1 ≤ 1 + R⁻¹ := le_add_of_nonneg_right (inv_pos.mpr hr).le
  have h (r : ℂ) (hs : r ∈ p.roots) : ‖1-r‖ ≤ (1+R⁻¹) * ‖0-r‖ :=
    have he : R ≤ ‖r‖ := le_of_not_gt fun h => hn r h ((mem_roots h0).mp hs)
    have hi : 1 ≤ R⁻¹ * ‖r‖ := (inv_mul_cancel₀ hr.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left he (inv_pos.mpr hr).le)
    (norm_sub_le _ _).trans (by simpa [add_mul, add_comm] using add_le_add_left hi ‖r‖)
  have hs := IsAlgClosed.splits p
  have h₂ := (product_estimate hm p.roots h).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm (hs.natDegree_eq_card_roots ▸ hp : p.roots.card ≤ d))
    (norm_nonneg _))
  by simpa only [hs.eval_eq_prod_roots, norm_mul, mul_left_comm] using
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg p.leadingCoeff)

variable {I A : Type} [Fintype I] [Fintype A]

def form (k : I → A → ℕ) (w : A → ℂ) (z : I → ℂ) :=
  ∑ a, w a * ∏ i, z i ^ k i a

def Stable (k : I → A → ℕ) (w : A → ℂ) : Prop :=
  ∀ z, (∀ i, Up (z i)) → form k w z ≠ 0

def along (k : I → A → ℕ) (w : A → ℂ) (z : I → ℂ) : ℂ[X] :=
  ∑ a, C (w a) * ∏ i, (C (z i) + C (1-z i)*X) ^ k i a

theorem degree_bound (k : I → A → ℕ) (w : A → ℂ) (z : I → ℂ) :
    (along k w z).natDegree ≤ ∑ a, ∑ i, k i a :=
  natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
      ((sum_le_sum fun i _ => by
        simpa only [natDegree_pow,natDegree_C_add,natDegree_X,mul_one] using
          Nat.mul_le_mul_left (k i a) (natDegree_C_mul_le (1-z i) X)).trans
      (single_le_sum (f := fun a => ∑ i, k i a) (fun _ _ => Nat.zero_le _) ha)))

theorem eval_along (k : I → A → ℕ) (w : A → ℂ) (z : I → ℂ) (t : ℂ) :
    (along k w z).eval t = form k w (fun i => z i + (1-z i)*t) := by
  simp [along, form, eval_finsetSum, eval_prod]

theorem radius (z : I → ℂ) (hz : ∀ i, Up (z i)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, ‖t‖ < R → ∀ i, Up (z i + (1-z i)*t) :=
  have h (i : I) : ∀ᶠ t : ℂ in 𝓝 0, Up (z i + (1-z i)*t) :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).eventually_mem
        (show 0 < (z i + (1-z i)*(0:ℂ)).im by simpa [Up] using hz i)
  let ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr h)
  ⟨r,hr,fun t ht => hv (by simpa using ht)⟩

theorem limit {T : Type} {l : Filter T} [l.NeBot] (k : I → A → ℕ)
    {f : T → A → ℂ} {w : A → ℂ} (h : ∀ᶠ t in l, Stable k (f t))
    (hc : ∀ a, Tendsto (fun t => f t a) l (𝓝 (w a))) (hne : form k w (fun _ => 1) ≠ 0) :
    Stable k w :=
  fun z hz =>
    let ⟨r,hr,hu⟩ := radius z hz
    let L := (1 + r⁻¹)^(∑ a, ∑ i, k i a)
    have bound (v : A → ℂ) (hs : Stable k v) :
        ‖form k v (fun _ => 1)‖ ≤ L * ‖form k v z‖ :=
      have hn (t) (ht : ‖t‖ < r) : (along k v z).eval t ≠ 0 :=
        ne_of_eq_of_ne (eval_along _ _ _ _) (hs _ (hu t ht))
      by simpa only [L,eval_along,mul_one,mul_zero,add_zero,add_sub_cancel] using
        growth (degree_bound k v z) hr hn
    have conv (u : I → ℂ) : Tendsto (fun t => ‖form k (f t) u‖) l (𝓝 ‖form k w u‖) :=
      (tendsto_finsetSum univ (fun a _ => (hc a).mul_const (∏ i, u i ^ k i a))).norm
    have H := le_of_tendsto_of_tendsto (conv (fun _ => 1)) ((conv z).const_mul L)
      (h.mono fun _ ht => bound _ ht)
    fun e => (norm_pos_iff.mpr hne).not_ge (by simpa [e] using H)

theorem real_mul_up {z : ℂ} (hz : Up z) {a : ℝ} (ha : 0 < a) : Up ((a:ℂ)*z) :=
  by simpa only [Up, Complex.im_ofReal_mul] using (mul_pos ha hz : 0 < a*z.im)

def Bi (i j : A → ℕ) (c : A → ℂ) : Prop :=
  ∀ x y, Up x → Up y → (∑ a, c a * x ^ i a * y ^ j a) ≠ 0

theorem bi_lim (i j : A → ℕ) {p : ℝ → A → ℂ}
    (h : ∀ t, 0 < t → Bi i j (p t)) (hc : ∀ a, Continuous (fun t => p t a))
    (h0 : ∑ a, p 0 a ≠ 0) : Bi i j (p 0) :=
  let e : Bool → A → ℕ := fun b => if b then i else j
  have stable (t : ℝ) (ht : 0 < t) : Stable e (p t) :=
    fun z hz => by simpa [form,Fintype.prod_bool,e,mul_assoc] using h t ht (z true) (z false) (hz true) (hz false)
  have hs := limit (l := 𝓝[>] (0:ℝ)) e (f := p)
    (eventually_mem_nhdsWithin.mono fun t ht => stable t ht)
    (fun a => (hc a).continuousWithinAt) (by simpa [form] using h0)
  fun x y hx hy => by simpa [form,Fintype.prod_bool,e,mul_assoc] using hs (fun b => if b then x else y) (fun b => by cases b <;> assumption)

def firstBit (a : Bool × Bool) := a.1.toNat
def lastBit (a : Bool × Bool) := a.2.toNat

theorem minor (a b c d : ℝ) (hd : 0 < d)
    (h : ∀ y, Up y → (a:ℂ) + b*Complex.I + (c + d*Complex.I)*y ≠ 0) : a*d ≤ b*c :=
  let v := (c:ℂ) + d*Complex.I
  have hv : v ≠ 0 := up_ne (by simpa [v,Up] using hd)
  let u := (a:ℂ) + b*Complex.I
  have hy : ¬Up (-u/v) := fun t => h _ t (by
    change u + v * (-u/v) = 0
    rw [mul_div_cancel₀ _ hv, add_neg_cancel])
  have hi : (-u/v).im = (a*d-b*c) / Complex.normSq v := by
    simp [u, v, Complex.div_im, ← sub_div]
    rw [sub_eq_add_neg, add_comm]
  le_of_not_gt fun hl => hy (show 0 < (-u/v).im from hi.symm ▸
    div_pos (sub_pos.mpr hl) (Complex.normSq_pos.mpr hv))

theorem negative_cross (f : Bool × Bool → ℝ) (hd : 0 < f (true,true))
    (hf : Bi firstBit lastBit (fun u => (f u:ℂ))) :
    f (false,false) * f (true,true) ≤ f (true,false) * f (false,true) :=
  minor _ _ _ _ hd (fun y hy =>
    ne_of_eq_of_ne (by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, firstBit, lastBit,
        Bool.toNat_true,Bool.toNat_false,pow_one,pow_zero,mul_one]
      ring) (hf Complex.I y (by simp [Up]) hy))

end Margin.Polar
