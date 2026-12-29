module

public import BetheSample

@[expose] public section

/-! Close the nondegenerate cells with their individual target probabilities. -/
noncomputable section
namespace Margin.Bethe
open Finset Cross Parts Binary Polar MatchingSlot
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k n : ℕ} {B : Cross.Table k} {X Y : Fin k → Fin k → ℝ}
variable {a : Couple k n} {i j : Fin k}


open Sample.Setup

def live (Y : Fin k → Fin k → ℝ) :=
  univ.filter fun e : Cell k => 0 < Y e.1 e.2 ∧ Y e.1 e.2 < 1

def used (F : Finset (Cell k)) := univ.filter fun t : Ports k => t.2 ∈ F

def mask {R : Type} [Zero R] (F : Finset (Cell k)) (z : Ports k → R) (t : Ports k) :=
  if t ∈ used F then 0 else z t

def partialP (F : Finset (Cell k)) (t : Ports k) (a : Couple k n) :=
  mask F (fun x => powers x a) t

def paid (Y : Fin k → Fin k → ℝ) (a : Couple k n) (e : Cell k) :=
  fee (Y e.1 e.2) (1-Y e.1 e.2) n (hist a.1 e.1 e.2) (n - hist a.2 e.2 e.1)

variable {e : Cell k} {F : Finset (Cell k)} {w : Couple k n → ℝ}

theorem used_insert (e : Cell k) (F : Finset (Cell k)) :
    used (insert e F) = insert (false,e) (insert (true,e) (used F)) := by
  ext ⟨b,x⟩
  cases b <;> simp [used]

theorem join {K R : Type} [CommMonoid K] [Zero R] [Pow K R]
    (pw : ∀ z : K, z^(0:R) = 1) (he : e ∉ F) (z : Ports k → K) (r : Ports k → R)
    (x y : K) :
    (∏ t, patch (true,e) (false,e) z x y t ^ mask F r t) =
      (∏ t, z t ^ mask (insert e F) r t) * x ^ r (true,e) * y ^ r (false,e) := by
  simp only [mask,used_insert]
  exact factors pw (by simp [used,he]) (by simp [used,he]) (by simp) r z x y

theorem bind_cell (he : e ∉ F) (hw : Good (partialP F) w (mask F (index Y n))) :
    Duo n (Y e.1 e.2) (1-Y e.1 e.2) (partialP (insert e F)) w
      (mask (insert e F) (index Y n)) (powers (true,e)) (powers (false,e)) :=
  ⟨hw.nonneg,fun _ _ => hist_le _ _ _,fun _ _ => Nat.sub_le _ _,
    fun z hz x y hx hy =>
      have hh := hw.stable (patch (true,e) (false,e) z x y) (patch_all hz hx hy)
      have r (a : Couple k n) := join (fun x : ℂ => pow_zero x) he z
        (fun t => powers t a) x y
      ne_of_eq_of_ne (by simp only [form,part,partialP,r,mul_assoc]) hh,
    fun z hz x y hx hy =>
      have hh := hw.bound (patch (true,e) (false,e) z x y) (patch_all hz hx hy)
      have r (a : Couple k n) := join (fun x : ℝ => pow_zero x) he z
        (fun t => powers t a) x y
      have b := join Real.rpow_zero he z (index Y n) x y
      by simpa only [valR,part,two,partialP,r,b,index,ite_true,Bool.false_eq_true,ite_false,
        mul_assoc] using hh⟩

theorem bind_all (hF : F ⊆ live Y) (hw : Good powers w (index Y n)) :
    Good (partialP F) (fun a => w a * ∏ e ∈ F, paid Y a e) (mask F (index Y n)) := by
  induction F using Finset.induction_on with
  | empty =>
    have h₁ : partialP (n:=n) (∅ : Finset (Cell k)) = powers :=
      funext fun _ => funext fun _ => by simp [partialP,mask,used]
    have h₂ : mask ∅ (index Y n) = index Y n :=
      funext fun _ => by simp [mask,used]
    simpa [h₁,h₂] using hw
  | @insert e T he ih =>
    have hp := (mem_filter.mp (hF (mem_insert_self _ _))).2
    have hb := bind_cell he (ih ((subset_insert _ _).trans hF))
    have hh := hb.close hp.1 (sub_pos.mpr hp.2) (by ring)
    simpa only [paid,powers,ite_true,Bool.false_eq_true,ite_false,prod_insert he,
      mul_comm,mul_assoc,mul_left_comm] using hh

theorem lower {z : Ports k → ℝ} (hz : ∀ t, 0 < z t) (h : DS Y) (n : ℕ) :
    1 ≤ ∑ a : Couple k n, raw Y a * Binary.tilt powers (index Y n) z a *
      ∏ e ∈ live Y, paid Y a e :=
  (bind_all (F:=live Y) Subset.rfl ((raw_good h n).scale hz)).total

theorem certain {b : Plan k n} (h : DS Y) (hw : monomial Y (hist b) ≠ 0) (i j : Fin k) :
    (Y i j = 0 → hist b i j = 0) ∧ (Y i j = 1 → hist b i j = n) := by
  refine ⟨fun hz => Nat.eq_zero_of_not_pos fun hp => mono_ne.mp hw _ _ hp hz,fun he => ?_⟩
  refine Eq.trans ?_ (hist_total b i)
  symm
  apply sum_eq_single_of_mem j (mem_univ _)
  intro t _ ht
  apply Nat.eq_zero_of_not_pos
  intro hp
  have hh := (h.nonneg i t).lt_of_ne (mono_ne.mp hw i t hp).symm
  have hle := sum_le_sum_of_subset_of_nonneg (subset_univ {t,j}) (f:=Y i)
    (fun k _ _ => h.nonneg i k)
  rw [sum_insert (by simp [ht]),sum_singleton,he,h.rows] at hle
  linarith

theorem inactive (h : DS Y) (hw : raw Y a ≠ 0) (he : e ∉ live Y) :
    hist a.1 e.1 e.2 = hist a.2 e.2 e.1 := by
  have l := certain h (left_ne_zero_of_mul hw) e.1 e.2
  have r := certain h.flip (right_ne_zero_of_mul hw) e.2 e.1
  rcases (h.nonneg e.1 e.2).eq_or_lt with hz|hp
  · exact (l.1 hz.symm).trans (r.1 hz.symm).symm
  have ho : Y e.1 e.2 = 1 := (h.le _ _).eq_of_not_lt fun ht =>
    he (mem_filter.mpr ⟨mem_univ _,hp,ht⟩)
  exact (l.2 ho).trans (r.2 ho).symm

theorem agree (h : DS Y) (hw : raw Y a ≠ 0) (hp : (∏ e ∈ live Y, paid Y a e) ≠ 0) :
    aligned a := by
  funext i j
  by_cases he : (i,j) ∈ live Y
  · have hh := prod_ne_zero_iff.mp hp (i,j) he
    have hx := hist_le a.2 j i
    change hist a.1 i j = hist a.2 j i
    simp only [paid,fee] at hh
    split at hh <;> first | contradiction | omega
  exact inactive h hw he

end Margin.Bethe
