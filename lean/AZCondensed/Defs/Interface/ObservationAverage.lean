module

public import AZCondensed.Frozen.Defs.observationValue
public import AZCondensed.Frozen.Defs.latticeAverage

/-! The spatial average for the chosen observation in Section 5. -/

@[expose] public section

open Homogenization

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The chosen observation's spatial arithmetic mean `T_W(u)` at R = I
for W = y + □_j, with the function and its weak gradient supplied. -/
def observationAverage (n : ℤ) (e' : Vec d)
    (obs : Observation d n)
    (p : ℝ) (y : Vec d) (j : ℤ) (u : Vec d → ℝ) (du : Vec d → Vec d) : ℝ :=
  latticeAverage y n (j - 2) (fun x ↦ |observationValue n e' obs x u du| ^ p)

end

end AZCondensed
