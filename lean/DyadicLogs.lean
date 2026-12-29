module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Directed bounds for a short table of logarithms. The kernel checks
all its first differences by repeated integer squaring. -/
noncomputable section
namespace Margin.LogBox
open Real
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {x z n i r : ℕ}

def C : ℕ := 2^64
def prec : ℕ := 52
def D : ℕ := 2^prec

def digit (x : ℕ) := if 2*C*C ≤ x*x then 1 else 0

def step (x : ℕ) := x*x / (2^digit x*C)

def bits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, x => 2^r * digit x + bits r (step x)

def mantissa (n : ℕ) := n*C / 2^n.log2

def coarse (n : ℕ) := D*n.log2 + bits prec (mantissa n)

/-- The 88 base-2^64 words are read in increasing order of significance.
They are lower approximations to scaled log-factorials. -/
def packed : ℕ :=
  270149327684152688187416464803038066212843634903040894851009027288916381685049979614294446537155877844999752970951493524773008431999337439156839061015735322714144060589001487450007959904595766180228561922809175949893993343331030022999220442019899083719112939109725570843884431769771350049467112225924546579843113697560157818929385677109116077051124288928999305624273789452720510563303656943044384769809625469322487322461363213960600971813028303018933606242702364962899625128625783391050966311660667942535205240631676014755485692585401152963135308494193157768566643815078905685632817356804521053000790421097261820825190895096141776666299672056063227748804304738863015401492745466546212326577481940472375571419019995931529705599351507046873262553045057949267485358238872056366098150907348852884879380594818752970552991439315697088400019512143776565566821368003042982959178412056761666577607869058044961646672044439680664693279463051569133476765212887298154920541244654550132428983209987826155491780635234207734000253573747237299709061262567728603148431228682782851783989321827033670971685056618987390979821758306296653084956273739664726023390116035891644242810471541623553319266267986605755804215445199814166330917282328674310036262506980057618994163247390331497455736290386057821588831357864723039736633222435088422489444113877700794007799555881237439619428084907586875652729451919765361181919675655127791101240775891863746903060092229211573776676329321900078824231874662924976077573240419231702294113705029515447027153112155630895681329816885881664926503145028528468316766549016426774452967803926612369168523810986738350292593309704365557703615015642356093872583838323074511708134866168942952448

def lf (n : ℕ) := (packed >>> (64*n)) % C

def lg (n : ℕ) := lf n - lf (n-1)

def test (n : ℕ) := decide (lf n = lf (n-1) + coarse n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem checked : lf 0 = 0 ∧ (List.range 87).all (fun i => test (i+1)) = true := by
  decide +kernel

theorem C_pos : 0 < C := by decide

theorem d_pos : 0 < D := by decide

def v (x : ℕ) := log ((x:ℝ)/C)

theorem maintains (hl : C ≤ x) (hu : x < 2*C) :
    C ≤ step x ∧ step x < 2*C := by
  have h := C_pos
  unfold step digit
  split
  next he =>
    rw [pow_one, Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
    exact ⟨by nlinarith, by nlinarith⟩
  next he =>
    rw [pow_zero,one_mul,Nat.le_div_iff_mul_le h,Nat.div_lt_iff_lt_mul h]
    exact ⟨Nat.mul_le_mul hl hl, Nat.lt_of_not_ge he⟩

theorem step_bound (hl : C ≤ x) (hu : x < 2*C) :
    digit x * log 2 + v (step x) ≤ 2*v x ∧
      2*v x ≤ digit x * log 2 + v (step x) + 1/C := by
  have hm := (maintains hl hu).1
  have hv := C_pos
  have hv' := Nat.cast_pos (α:=ℝ) |>.mpr hv
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr (hv.trans_le hl)
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr (hv.trans_le hm)
  let z := (2:ℝ)^digit x * C
  have h₁ : step x * z ≤ (x:ℝ) * x := by
    unfold z
    exact_mod_cast Nat.div_mul_le_self (x*x) (2^digit x*C)
  have h₂ : (x:ℝ)*x < (step x+1:ℝ)*z := by
    unfold z
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by have := C_pos; positivity :
      0 < 2^digit x*C)).mp (Nat.lt_succ_self (step x))
  have hh : 0 < z := by unfold z; positivity
  have hm' := Nat.cast_le (α:=ℝ) |>.mpr hm
  have he : 2*v x - (digit x * log 2 + v (step x)) =
      log ((x:ℝ)*x / (step x*z)) := by
    unfold z v
    rw [log_div hx.ne' hv'.ne',log_div hs.ne' hv'.ne',
      log_div (by positivity) (by positivity),log_mul hx.ne' hx.ne',
      log_mul hs.ne' (by positivity),log_mul (by positivity) hv'.ne',log_pow]
    ring
  constructor
  · exact sub_nonneg.mp (he.trans_ge (log_nonneg ((one_le_div (by positivity)).mpr h₁)))
  apply sub_le_iff_le_add'.mp
  rw [he]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  convert h₂.le.trans (show (step x+1:ℝ)*z ≤ (1/C+1)*(step x*z) by
    field_simp
    nlinarith) using 1

theorem bits_bound (hl : C ≤ x) (hu : x < 2*C) (r : ℕ) :
    bits r x * log 2 ≤ (2:ℝ)^r*v x ∧
    (2:ℝ)^r*v x ≤ (bits r x+1:ℝ)*log 2 + ((2:ℝ)^r-1)/C := by
  induction r generalizing x with
  | zero =>
    have hp := Nat.cast_pos (α:=ℝ) |>.mpr C_pos
    have h₁ : 1 ≤ (x:ℝ)/C := (one_le_div hp).mpr (Nat.cast_le.mpr hl)
    have h₂ : (x:ℝ)/C < 2 := (div_lt_iff₀ hp).mpr (by exact_mod_cast hu)
    simpa [bits,v] using And.intro (log_nonneg h₁)
      (log_le_log (zero_lt_one.trans_le h₁) h₂.le)
  | succ r ih =>
    obtain ⟨ha,hb⟩ := maintains hl hu
    obtain ⟨hc,hd⟩ := ih ha hb
    have he := step_bound hl hu
    have hp := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) r
    rw [bits,pow_succ]
    push_cast
    constructor
    · linarith only [hc,mul_le_mul_of_nonneg_left he.1 hp]
    · simp only [div_eq_mul_inv] at hd he ⊢
      linarith only [hd,mul_le_mul_of_nonneg_left he.2 hp]

theorem mantissa_eq (hn : n ≤ 87) : mantissa n * 2^n.log2 = n*C := by
  have ht : n.log2 ≤ 64 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    exact Nat.le_of_lt_succ ((Nat.log2_lt h.ne').mpr (by omega))
  exact Nat.div_mul_cancel (dvd_mul_of_dvd_right (pow_dvd_pow 2 ht) _)

theorem coarse_bounds (hn : n ≤ 87) (hp : 0 < n) :
    coarse n * log 2 ≤ D*log (n:ℝ) ∧
    D*log (n:ℝ) ≤ (coarse n+2:ℝ)*log 2 := by
  have hc := C_pos
  have hv := Nat.cast_pos (α:=ℝ) |>.mpr hc
  have hx := Nat.cast_pos (α:=ℝ) |>.mpr hp
  have h₁ : C ≤ mantissa n := by
    rw [mantissa,Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hp.ne')
  have h₂ : mantissa n < 2*C := by
    rw [mantissa,Nat.div_lt_iff_lt_mul (by positivity)]
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=n)) hc
    rw [pow_succ] at h
    exact h.trans_eq (by ring)
  have h₃ := Nat.cast_pos (α:=ℝ) |>.mpr (hc.trans_le h₁)
  have he : (mantissa n:ℝ) * 2^n.log2 = n*(C:ℝ) := by exact_mod_cast mantissa_eq hn
  have h := congrArg log he
  rw [log_mul h₃.ne' (by positivity),log_pow,log_mul hx.ne' hv.ne'] at h
  have ha : log n = (n.log2:ℝ)*log 2 + v (mantissa n) := by
    rw [v,log_div h₃.ne' hv.ne']
    linarith only [h]
  have he' : ((2:ℝ)^prec-1)/C ≤ log 2 := by
    refine le_trans ?_ log_two_gt_d9.le
    norm_num [prec,C]
  rw [coarse,ha,D]
  push_cast
  have hl := bits_bound h₁ h₂ prec
  constructor <;> linarith only [hl,he']

noncomputable def unit : ℝ := log 2 / D

theorem unit_pos : 0 < unit :=
  div_pos (log_pos (by norm_num)) (Nat.cast_pos.mpr d_pos)

theorem lf_eq (hp : 0 < n) (hn : n ≤ 87) :
    lf n = lf (n-1) + coarse n := by
  have he := List.all_eq_true.mp checked.2 (n-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hp] at he
  exact of_decide_eq_true he

theorem lg_bound (hp : 0 < n) (hn : n ≤ 87) :
    lg n * unit ≤ log (n:ℝ) ∧ log (n:ℝ) ≤ (lg n+2:ℝ)*unit := by
  rw [lg,lf_eq hp hn,Nat.add_sub_cancel_left,unit,← mul_div_assoc,← mul_div_assoc]
  have h := Nat.cast_pos (α:=ℝ) |>.mpr d_pos
  rw [div_le_iff₀ h,le_div_iff₀ h,mul_comm (log _)]
  exact coarse_bounds hn hp

theorem lf_bound (hn : n ≤ 87) :
    lf n * unit ≤ log (n.factorial:ℝ) ∧ log (n.factorial:ℝ) ≤ (lf n+2*(n:ℝ))*unit := by
  induction n with
  | zero => simp [checked.1]
  | succ n ih =>
    have hc := ih (by omega)
    have hl := lg_bound (Nat.succ_pos n) hn
    have he : lf (n+1) = lf n + lg (n+1) := by simp [lg,lf_eq (Nat.succ_pos n) hn]
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),he,Nat.cast_add]
    rw [Nat.cast_succ] at hl ⊢
    constructor <;> linarith only [hc,hl]

def lo (n i : ℕ) := lf n - (lf i+lf (n-i)+2*n)

def hi (n i : ℕ) := lf n + 2*n - (lf i+lf (n-i))

theorem choose_bound (hn : n ≤ 87) (hi' : i ≤ n) :
    lo n i * unit ≤ log (n.choose i:ℝ) ∧ log (n.choose i:ℝ) ≤ hi n i * unit := by
  have ha := lf_bound hn
  have hb := lf_bound (hi'.trans hn)
  have hc := lf_bound ((Nat.sub_le n i).trans hn)
  rw [Nat.cast_sub hi'] at hc
  have hp : 0 < (n.choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi')
  have he := congrArg (fun t : ℕ => log (t:ℝ)) (Nat.choose_mul_factorial_mul_factorial hi')
  simp only [Nat.cast_mul] at he
  rw [log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity)] at he
  constructor
  · rcases le_total (lf i+lf (n-i)+2*n) (lf n) with h|h
    · rw [lo,Nat.cast_sub h]
      push_cast
      linarith only [ha,hb,hc,he]
    rw [lo,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul]
    exact log_natCast_nonneg _
  · have ht : lf n + 2*n ≤ hi n i + (lf i + lf (n-i)) :=
      Nat.sub_le_iff_le_add.mp le_rfl
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht) unit_pos.le
    push_cast at hu
    linarith only [ha,hb,hc,he,hu]

end Margin.LogBox
