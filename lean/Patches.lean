module

public import Covers

@[expose] public section

/-! Exchange the states in two regions when their boundary weights are constant.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel.Panel
open Finset Equiv
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E A S T : Type} [Fintype E] [Fintype A] [Fintype S] [Fintype T]
variable {p : Wiring E S} {q : Wiring E T} {r : S → ℕ} {s : T → ℕ}
variable {n : ℕ} {f : S → T} {g : T → S}
variable (D : Panel E A)

def Near (p : Wiring E S) (r : S → ℕ) :=
  ∀ x e, r (p e x) ≤ r x + 1 ∧ r x ≤ r (p e x) + 1

structure Fits (p : Wiring E S) (q : Wiring E T) (r : S → ℕ) (s : T → ℕ)
    (n : ℕ) (f : S → T) (g : T → S) : Prop where
  back : ∀ x, r x ≤ n+1 → g (f x) = x
  level : ∀ x, r x ≤ n+1 → s (f x) = r x
  next : ∀ x, r x ≤ n → ∀ e, f (p e x) = q e (f x)

def join (r : S → ℕ) (m : ℕ) (f : S → T) (a : S → A) (b : T → A) (x : S) :=
  if r x ≤ m then b (f x) else a x

variable {m : ℕ}

omit [Fintype S] [Fintype T] [Fintype E] [Fintype A] in
theorem recover (h : Fits p q r s n f g) (hm : m ≤ n) (a : S → A) (b : T → A) :
    join r m f (join r m f a b) (join s m g b a) = a := by
  funext x
  by_cases hx : r x ≤ m
  · have ht : r x ≤ n+1 := by omega
    simp [join,hx,h.back x ht,h.level x ht]
  simp [join,hx]

def trade (h : Fits p q r s n f g) (h' : Fits q p s r n g f) (hm : m ≤ n) :
    Perm ((S → A) × (T → A)) where
  toFun a := (join r m f a.1 a.2, join s m g a.2 a.1)
  invFun a := (join r m f a.1 a.2, join s m g a.2 a.1)
  left_inv _ := Prod.ext (recover h hm _ _) (recover h' hm _ _)
  right_inv _ := Prod.ext (recover h hm _ _) (recover h' hm _ _)

def band (p : Wiring E S) (r : S → ℕ) (u : Port E S) := max (r u.2) (r (p u.1 u.2)) - 1

def Shut (p : Wiring E S) (r : S → ℕ) (m : ℕ) (z : Port E S → ℂ) :=
  ∀ i, band p r i = m → z i = 0

def Same (r : S → ℕ) (m : ℕ) (f : S → T) (z : Port E S → ℂ) (w : Port E T → ℂ) :=
  ∀ e x, r x ≤ m → z (e,x) = w (e,f x)

variable {z : Port E S → ℂ} {w : Port E T → ℂ}
omit [Fintype S] [Fintype T] [Fintype A] in
theorem outside (hr : Near p r) (hz : Shut p r m z) (a : S → A) (b : T → A)
    {x : S} (hx : ¬r x ≤ m) :
    D.localWeight p z (join r m f a b) x = D.localWeight p z a x := by
  have he : join r m f a b x = a x := by simp [join,hx]
  rw [localWeight,localWeight,he]
  refine congrArg _ (prod_congr rfl fun e _ => ?_)
  simp only [bond,he]
  by_cases hy : r (p e x) ≤ m
  · have H := hr x e
    have hz' := hz (e,x) (by simp only [band]; omega)
    simp only [hz',at_zero (D.row _ _) (D.col _ _)]
  simp [join,hy]

omit [Fintype S] [Fintype T] [Fintype A] in
theorem inside (hr : Near p r) (h : Fits p q r s n f g) (hm : m ≤ n)
    (hz : Shut p r m z) (he : Same r m f z w) (a : S → A) (b : T → A)
    {x : S} (hx : r x ≤ m) :
    D.localWeight p z (join r m f a b) x = D.localWeight q w b (f x) := by
  have ht : join r m f a b x = b (f x) := by simp [join,hx]
  rw [localWeight,localWeight,ht]
  refine congrArg _ (prod_congr rfl fun e _ => ?_)
  simp only [bond,← he e x hx,ht,← h.next x (hx.trans hm)]
  by_cases hy : r (p e x) ≤ m
  · simp [join,hy]
  have H := hr x e
  have hz' := hz (e,x) (by simp only [band]; omega)
  simp only [hz',at_zero (D.row _ _) (D.col _ _)]

omit [Fintype A] in
theorem change (hr : Near p r) (h : Fits p q r s n f g) (h' : Fits q p s r n g f)
    (hm : m ≤ n) (hz : Shut p r m z) (he : Same r m f z w) (a : S → A) (b : T → A) :
    D.weight p z (join r m f a b) =
      (∏ x ∈ univ.filter (fun x => s x ≤ m), D.localWeight q w b x) *
      ∏ x ∈ univ.filter (fun x => ¬r x ≤ m), D.localWeight p z a x := by
  rw [weight_eq,← prod_filter_mul_prod_filter_not (p:=fun x => r x ≤ m)]
  congr 1
  · refine prod_bij' (fun x _ => f x) (fun y _ => g y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have ht := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, (h.level x (by omega)).trans_le ht⟩
    · intro y hy
      have ht := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, (h'.level y (by omega)).trans_le ht⟩
    · intro x hx
      exact h.back x (by have := (mem_filter.mp hx).2; omega)
    · intro y hy
      exact h'.back y (by have := (mem_filter.mp hy).2; omega)
    exact fun x hx => D.inside hr h hm hz he a b (mem_filter.mp hx).2
  exact prod_congr rfl fun x hx => D.outside hr hz a b (mem_filter.mp hx).2

variable [DecidableEq S] [DecidableEq T]

theorem interchange (hr : Near p r) (ht : Near q s) (h : Fits p q r s n f g)
    (h' : Fits q p s r n g f) (hm : m ≤ n)
    {z' : Port E S → ℂ} {w' : Port E T → ℂ}
    (hz : Shut p r m z) (hw : Shut q s m w)
    (he : Same r m f z w') (he' : Same s m g w z')
    (ho : ∀ a x, ¬r x ≤ m → D.localWeight p z a x = D.localWeight p z' a x)
    (ho' : ∀ a x, ¬s x ≤ m → D.localWeight q w a x = D.localWeight q w' a x) :
    (D.over p).Z z * (D.over q).Z w = (D.over q).Z w' * (D.over p).Z z' := by
  simp only [collect]
  rw [mul_comm (∑ a, D.weight q w' a), Fintype.sum_mul_sum,Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type' (f:=fun a b =>
    D.weight p z a * D.weight q w b), ← Equiv.sum_comp (trade h h' hm),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [trade,Equiv.coe_fn_mk]
  rw [D.change hr h h' hm hz he,D.change ht h' h hm hw he',weight_eq,weight_eq,
    ← prod_filter_mul_prod_filter_not (p:=fun x => r x ≤ m) univ (D.localWeight p z' a),
    ← prod_filter_mul_prod_filter_not (p:=fun x => s x ≤ m) univ (D.localWeight q w' b)]
  rw [prod_congr (rfl : univ.filter (fun x => ¬r x ≤ m) = _) (fun i hi =>
      ho a i (mem_filter.mp hi).2),prod_congr (rfl : univ.filter (fun x => ¬s x ≤ m) = _)
        (fun i hi => ho' b i (mem_filter.mp hi).2)]
  ring

variable [DecidableEq E]

omit [Fintype A] [Fintype S] in
theorem other_update {x : S} (hx : r x = 0) (e : E) (u : ℂ) (a : S → A) (y : S)
    (hy : ¬r y ≤ m) :
    D.localWeight p (Function.update z (e,x) u) a y = D.localWeight p z a y := by
  have hne : y ≠ x := by rintro rfl; omega
  simp [localWeight,bond,hne]


omit [Fintype S] [Fintype E] [Fintype T] in
theorem Same.update (he : Same r m f z w) (h : Fits p q r s n f g)
    (hm : m ≤ n) {x : S} (hx : r x = 0) (e : E) (u : ℂ) :
    Same r m f (Function.update z (e,x) u) (Function.update w (e,f x) u) := by
  intro i y hy
  have hxy : f y = f x ↔ y = x :=
    ⟨fun a => (h.back y (by omega)).symm.trans
      ((congrArg g a).trans (h.back x (by omega))),congrArg f⟩
  simp [Function.update, hxy, he i y hy]

omit [Fintype S] [Fintype E] in
theorem Shut.new (hz : Shut p r m z) (hr : Near p r) (hm : 0 < m)
    {x : S} (hx : r x = 0) (e : E) (u : ℂ) :
    Shut p r m (Function.update z (e,x) u) := by
  intro i hi
  have hn : i ≠ (e,x) := by
    rintro rfl
    have h := hr x e
    simp only [band] at hi
    omega
  exact (Function.update_of_ne hn _ _).trans (hz i hi)

omit [DecidableEq S] [DecidableEq T] [DecidableEq E] [Fintype S] [Fintype T] [Fintype E] in
theorem aligned (hr : Near p r) (h : Fits p q r s n f g) (hm : m ≤ n)
    {a : Port E S → ℝ} {b : Port E T → ℝ} (he : ∀ e x, r x ≤ n → a (e,x) = b (e,f x))
    (z : ℕ → ℂ) :
    Same r m f (paint (band p r) a z) (paint (band q s) b z) := by
  intro i x hx
  have ht := hr x i
  simp only [paint,band,← h.next x (by omega),h.level x (by omega),
    h.level (p i x) (by omega),he i x (by omega)]

omit [DecidableEq E] [DecidableEq S] [Fintype E] [Fintype S] in
theorem shut_paint {z : ℕ → ℂ} (h : z m = 0) (hm : 0 < m) (a : Port E S → ℝ) :
    Shut p r m (paint (band p r) a z) := by
  intro i hi
  simp [paint,hi,h,hm.ne']

theorem compare_local (hv : D.Valid) (hr : Near p r) (ht : Near q s)
    (h : Fits p q r s n f g) (h' : Fits q p s r n g f)
    {x : S} (hx : r x = 0) (e : E) {t : ℝ} (hl : 0 ≤ t) (hu : t < 1)
    {a : Port E S → ℝ} {b : Port E T → ℝ}
    (ha : ∀ i, |a i| ≤ t) (hb : ∀ i, |b i| ≤ t)
    (hc : ∀ i, band p r i ≠ 0 → a i = t)
    (hd : ∀ i, band q s i ≠ 0 → b i = t)
    (he : ∀ e x, r x ≤ n → a (e,x) = b (e,f x)) :
    |(D.over p).slope a (e,x) - (D.over q).slope b (e,f x)| ≤
      ((D.q e:ℝ)/(1-t) + D.q e/(1-t))*t^n := by
  have hy : s (f x) = 0 := (h.level x (by omega)).trans hx
  have he' (i : E) (y : T) (hy : s y ≤ n) : b (i,y) = a (i,g y) :=
    by simpa only [h'.back y (by omega)] using (he i _ ((h'.level y (by omega)).trans_le hy)).symm
  have hx' : band p r (e,x) = 0 := by have := hr x e; simp only [band]; omega
  have hy' : band q s (e,f x) = 0 := by have := ht (f x) e; simp only [band]; omega
  have hp := D.over_open p hv.rt
  have hq := D.over_open q hv.rt
  refine from_cuts _ _ hp hq hx' ha hc hy' hb hd hl hu ?_
  intro z hz m hm hm' hez
  have hs := aligned hr h hm' he z
  have hs' := aligned ht h' hm' he' z
  refine agree _ _ (zero_free _ hp (painted hz (fun i => (ha i).trans_lt hu) _))
    (zero_free _ hq (painted hz (fun i => (hb i).trans_lt hu) _)) (hs e x (by omega)) ?_
  intro u
  refine D.interchange hr ht h h' hm'
    ((shut_paint hez hm a).new hr hm hx e u) (shut_paint hez hm b)
    (hs.update h hm' hx e u) hs' (D.other_update hx e u) ?_
  exact fun c y hh => (D.other_update hy e u c y hh).symm

end Margin.Channel.Panel
