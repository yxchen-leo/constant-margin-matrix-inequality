module

public import PortSum

@[expose] public section

/-! The sign of all two-by-two minors from bivariate stability.
The grouped interaction follows the proof of yukiiqwq245, cited in the paper. -/
noncomputable section
namespace Margin.Channel
open Finset Polar Binary
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {d i j : ℕ} {M : ℕ → ℕ → ℝ}

open Complex (I)
def coefP (d : ℕ) (M : ℕ → ℕ → ℝ) (ij : Fin (d+1) × Fin (d+1)) :=
  (d.choose ij.1.val:ℂ) * (d.choose ij.2.val:ℂ) * M ij.1.val ij.2.val

def X (ij : Fin (d+1) × Fin (d+1)) := ij.1.val
def Y (ij : Fin (d+1) × Fin (d+1)) := ij.2.val

theorem of_sound (h : Sound d M) : Bi X Y (coefP d M) := by
  intro x y hx hy
  simpa [gen,fold,Fintype.sum_prod_type,coefP,X,Y,mul_assoc] using h x y hx hy

def mix (M : ℕ → ℕ → ℝ) (u v : Bool → ℂ) (i j : ℕ) :=
  ∑ a : Bool, ∑ b : Bool, (M (i+a.toNat) (j+b.toNat):ℂ) * u a * v b

def array (d : ℕ) (M : ℕ → ℕ → ℝ) (u v : Bool → ℂ) (ij : Fin (d+1) × Fin (d+1)) :=
  (d.choose ij.1.val:ℂ) * (d.choose ij.2.val:ℂ) * mix M u v ij.1.val ij.2.val

theorem release_sum (d : ℕ) (M : ℕ → ℕ → ℝ) (x y u v : ℂ) :
    (∑ i, coefP (d+1) M i * release (d+1) (X i) x u * release (d+1) (Y i) y v) =
    two (array d M (fun b => u^b.toNat) (fun b => v^b.toNat)) X Y x y := by
  let f (i j : ℕ) (a b : Bool) :=
    (M i j:ℂ) * u^a.toNat * v^b.toNat * x^(i-a.toNat) * y^(j-b.toNat)
  refine Eq.trans ?_ ((peel d f).trans ?_)
  · simp only [Fintype.sum_prod_type,fold,coefP,X,Y]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [release,mul_sum,sum_mul,branch,Complex.ofReal_mul,f]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp only [two,Fintype.sum_prod_type,fold,array,X,Y,f,Nat.add_sub_cancel,mix,
      Fintype.sum_bool,mul_add,add_mul,sum_add_distrib,mul_assoc]

def pin (a : Bool) (u : ℝ) (b : Bool) : ℂ :=
  if a=b then 1 else if a then -I*u else I*u

theorem pin_repr (a : Bool) {u : ℝ} (hu : 0 < u) :
    ∃ z k : ℂ, Up z ∧ k ≠ 0 ∧ ∀ b, pin a u b = k*z^b.toNat := by
  have hi : Up I := by simp [Up]
  cases a
  · refine ⟨(u:ℂ)*I,1,real_mul_up hi hu,one_ne_zero,?_⟩
    intro b
    cases b <;> simp [pin,mul_comm]
  refine ⟨((u⁻¹:ℝ):ℂ)*I,-I*u,real_mul_up hi (inv_pos.mpr hu),
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu.ne'),?_⟩
  intro b
  cases b <;> simp [pin]
  field_simp
  simp [Complex.I_sq,neg_div,div_self (Complex.ofReal_ne_zero.mpr hu.ne')]

theorem pinned (h : Sound (d+1) M) (a b : Bool) {u : ℝ} (hu : 0 < u) :
    Bi X Y (array d M (pin a u) (pin b u)) := by
  obtain ⟨x,p,hx,hp,ha⟩ := pin_repr a hu
  obtain ⟨y,q,hy,hq,hb⟩ := pin_repr b hu
  intro z w hz hw
  have H := polar_two (d:=d+1) (Nat.succ_pos d) _ _ _
    (fun i _ => Nat.le_of_lt_succ i.1.isLt) (fun i _ => Nat.le_of_lt_succ i.2.isLt)
    (of_sound h) hz hw hx hy
  rw [release_sum] at H
  refine ne_of_eq_of_ne ?_ (mul_ne_zero (mul_ne_zero hp hq) H)
  simp only [two,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [array,mix,ha,hb,Fintype.sum_bool]
  ring

def sub (M : ℕ → ℕ → ℝ) (a b : Bool) (i j : ℕ) := M (i+a.toNat) (j+b.toNat)

theorem full_sub (h : Full (d+1) M) (a b : Bool) : Full d (sub M a b) := by
  intro i j hi hj
  exact h _ _ (Nat.add_le_add hi (by cases a <;> decide)) (Nat.add_le_add hj (by cases b <;> decide))

theorem zero_pin (d : ℕ) (M : ℕ → ℕ → ℝ) (a b : Bool) :
    array d M (pin a 0) (pin b 0) = coefP d (sub M a b) := by
  funext i
  cases a <;> cases b <;> simp [coefP, array,mix,sub,pin]

theorem total_ne (h : Full d M) : ∑ i, coefP d M i ≠ 0 := by
  let W (p : Fin (d+1) × Fin (d+1)) :=
    (d.choose p.1.val:ℝ) * (d.choose p.2.val:ℝ) * M p.1.val p.2.val
  have hp (p : Fin (d+1) × Fin (d+1)) : 0 < W p :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ p.1.isLt)))
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ p.2.isLt))))
      (h _ _ (Nat.le_of_lt_succ p.1.isLt) (Nat.le_of_lt_succ p.2.isLt))
  simpa [W,coefP] using Complex.ofReal_ne_zero.mpr
    (sum_pos (fun p _ => hp p) univ_nonempty).ne'

theorem sound_sub (h : Sound (d+1) M) (hf : Full (d+1) M) (a b : Bool) :
    Sound d (sub M a b) := by
  have hc (i : Fin (d+1) × Fin (d+1)) :
      Continuous (fun u => array d M (pin a u) (pin b u) i) := by
    have hp (a b : Bool) : Continuous (fun u => pin a u b) := by
      cases a <;> cases b <;> simp [pin] <;> fun_prop
    simp only [array,mix]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (hp a j)).mul (hp b k))
  have ht := bi_lim X Y (p:=fun u => array d M (pin a u) (pin b u))
    (fun _ h' => pinned h a b h') hc (by rw [zero_pin]; exact total_ne (full_sub hf a b))
  rw [zero_pin] at ht
  exact fun x y hx hy => by
    simpa [gen,fold,Fintype.sum_prod_type,coefP,X,Y,mul_assoc] using ht x y hx hy

theorem offset {i : ℕ} (h : i < d+1) (hd : 0 < d) :
    ∃ a : Bool, ∃ u < d, i = u + a.toNat := by
  cases i with
  | zero => exact ⟨false,0,hd,rfl⟩
  | succ k => exact ⟨true,k,by omega,rfl⟩

theorem adjacent (h : Sound d M) (hf : Full d M) (hi : i < d) (hj : j < d) :
    M i j * M (i+1) (j+1) ≤ M (i+1) j * M i (j+1) := by
  induction d generalizing M i j with
  | zero => omega
  | succ d ih =>
    by_cases hd : 0 < d
    · obtain ⟨a,l,hl,rfl⟩ := offset hi hd
      obtain ⟨b,m,hm,rfl⟩ := offset hj hd
      simpa [sub,add_right_comm] using
        ih (sound_sub h hf a b) (full_sub hf a b) hl hm
    obtain rfl : d = 0 := by omega
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    refine minor _ _ _ _ (hf 1 1 le_rfl le_rfl) ?_
    intro y hy
    refine ne_of_eq_of_ne ?_ (h I y (by simp [Up]) hy)
    simp [gen,fold,Fin.sum_univ_two]
    ring

def Opposite (d : ℕ) (M : ℕ → ℕ → ℝ) :=
  ∀ i j k l, i ≤ k → j ≤ l → k ≤ d → l ≤ d →
    M i j * M k l ≤ M k j * M i l

theorem chain {g r : ℕ → ℝ} (hr : ∀ i ≤ d, 0 < r i)
    (h : ∀ i < d, g i*r (i+1) ≤ g (i+1)*r i) {i k : ℕ} (hi : i ≤ k) (hk : k ≤ d) :
    g i*r k ≤ g k*r i := by
  have hm : MonotoneOn (fun j => g j / r j) (Set.Iic d) := by
    exact monotoneOn_of_le_succ Set.ordConnected_Iic fun a _ ha hb =>
      (div_le_div_iff₀ (hr a ha) (hr (a+1) hb)).mpr (h a hb)
  exact (div_le_div_iff₀ (hr i (hi.trans hk)) (hr k hk)).mp (hm (hi.trans hk) hk hi)

theorem opposite (h : Sound d M) (hf : Full d M) : Opposite d M := by
  intro i j k l hi hj hk hl
  refine chain (g:=fun a => M a j) (r:=fun a => M a l)
    (fun a ha => hf _ _ ha hl) ?_ hi hk
  intro a ha
  rw [mul_comm (M (a+1) j)]
  refine chain (g:=M a) (r:=M (a+1)) (fun b hb => hf _ _ ha hb) ?_ hj hl
  intro b hb
  rw [mul_comm (M a (b+1))]
  exact adjacent h hf ha hb

end Margin.Channel
