module

public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# The Bessel carrier is closed under differences

`sections/07-inviscid.tex:166-170`: the `H^{-s}` bounds of `∇w^ν` and `∇w^μ` give one of `∇(w^ν - w^μ)`. If
`f, g` have `H^s` bounds `A, B` (`HasSobolevNormLE`), then `f - g` has bound `A + B`.
-/

public section

namespace IntermittentField

open Homogenization
open SpontaneousStochasticity

/-- Triangle inequality for `HasSobolevNormLE`. -/
theorem ivneg_hasSobolevNormLE_sub {d : ℕ} {s A B : ℝ} {f g : Vec d → ℝ}
    (hf : HasSobolevNormLE s f A) (hg : HasSobolevNormLE s g B) : HasSobolevNormLE s (f - g) (A + B) := by
  have h := ivreg_hasSobolevNormLE_lin 1 (-1) hf hg
  simp only [abs_one, abs_neg, one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  exact h

end IntermittentField
