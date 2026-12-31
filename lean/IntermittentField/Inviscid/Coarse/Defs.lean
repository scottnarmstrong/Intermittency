module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
public import IntermittentField.Frozen.Defs.cellOf

/-!
# Coarse-grained ellipticity at positive viscosity: the objects (Lemma 7.2)

`sections/07-inviscid.tex:128-135`. The projection `P_n` of `L²(D)` onto the functions constant on
the cells of `𝒞_n(D)` and the random constant `K_{a,ν}` of (e.inv.K).

`K_{a,ν}` is `ℝ≥0∞`-valued (a supremum over infinitely many cells, which the Lemma shows is
almost surely finite), so that (e.inv.coarse) never reads a junk value of `sSup`. The source's
`|𝐬_*^{-1}(Q)|` is replaced by the constant `λ^{-1}_{1/4,2}(Q; 𝐚_0)` of ABK (2.48), which bounds it
by ABK (2.52) and is the quantity the proof bounds; this is the only coarse-grained matrix with a
usable Lean interface (`AnomalousScaling.lowerEllipticity`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The centre `3^n z` of the cell of `𝒞_n(D)` with index `z`. -/
@[expose] noncomputable def ivcoarse_centre (n : ℤ) (z : Fin d → ℤ) : Vec d :=
  (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)

/-- `P_n f`, the orthogonal projection of `L²(D)` onto the functions constant on the cells of
`𝒞_n(D)`, acting componentwise on vector fields (07:129-130): `P_n f = (f)_Q` on `Q ∈ 𝒞_n(D)`.
The cell containing `x` is `cellOf n x` (`01-statements.tex:287`); the values off `D` are not used. -/
@[expose] noncomputable def ivcoarse_projection (n : ℤ) (f : Vec d → Vec d) : Vec d → Vec d :=
  fun x ↦ volumeAverageVec (cube (ivcoarse_centre n (cellOf n x)) n) f

/-- `K_{a,ν}` (e.inv.K, 07:134): `1 + sup_{n ≤ 0} max_{Q ∈ 𝒞_n(D)} 3^{an} σ̄_0(ν) λ^{-1}(Q; 𝐚_0)`,
with `λ^{-1}(Q; 𝐚) = λ^{-1}_{1/4,2}(Q; 𝐚)` (ABK (2.48)) in place of `|𝐬_*^{-1}(Q)|`. -/
@[expose] noncomputable def ivcoarse_K (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  haveI : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  1 + ⨆ (n : ℤ) (_ : n ≤ 0) (z ∈ cellIndex d n 0),
    ENNReal.ofReal ((3 : ℝ) ^ (a * n) * sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 *
      (lowerEllipticity (1 / 4) (.finite 2) 1 (ivcoarse_centre n z) n (coeffField ν.1 0 ω).toFun)⁻¹)

end IntermittentField
