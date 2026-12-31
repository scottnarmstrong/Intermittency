module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Weighted.TransferB.BadPointwise

/-!
# The homogenization error of a window against its canonical error

AZ `sections/08-weighted.tex:453-461` and `sections/07-root.tex:43-50`: the error
`ℰ_{1/32}(W_V; a_c, σ̄_c)` of the window cube is at most `𝔈^{cor,1/32}_V(𝔯)`, stated for `ℰ`
itself (the case `i = l` of `X_{V,i}` in `badError_top_le_canonicalError`, whose proof, through
`ofReal_homogErrorS_eq_tsum` with `K = 0` and `𝒜^cor_V(l)` matched to the triadic subcubes, is
reused here).
-/

public section

open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

variable {d : ℕ}

/-- `ℰ_{1/32}(W_V; a_c, σ̄_c) ≤ 𝔈^{cor,1/32}_V(𝔯)` for every `γ`, `c_V` and `𝔯`. -/
theorem ofReal_homogErrorS_le_canonicalError_cor [NeZero d] {ν : ℝ} (hν : 0 < ν) (γ : ℝ)
    {σbar : ℤ → ℝ} (V : Window d) (hσ : 0 < σbar V.scale) (cV : ℤ) (r : ℝ)
    (ω : ℤ → ShellField d) :
    ENNReal.ofReal (homogErrorS (1 / 32) V.rot V.centre V.scale (coeffField ν V.scale ω)
      (σbar V.scale)) ≤ canonicalError ν γ σbar V cV .cor (1 / 32) r ω := by
  rw [← badError_top ν σbar 0 V ω]
  simpa using badError_top_le_canonicalError hν γ V hσ 0 cV r ω

end AnomalousScaling.Weighted
