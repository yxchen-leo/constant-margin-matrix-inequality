import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.MeanInequalities

/- Shared rational functions for the profile identity. -/

namespace CoverMass
set_option autoImplicit false

def factor (n d : ℕ) : ℚ := ((n-d).factorial : ℚ) / d.factorial

variable {I : Type*} [Fintype I]

def coeff (k n : ℕ) (d : I → ℕ) : ℚ :=
  (n.factorial : ℚ) ^ (2*(k : ℤ)-(k : ℤ)^2) * ∏ i, factor n (d i)

end CoverMass
