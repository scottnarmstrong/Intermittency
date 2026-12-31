module

public import MatrixChaos.Frozen.Defs.noiseConst
public import MatrixChaos.Frozen.Defs.IsRadial
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Noise.Kernel.Density

/-! Proof of `MatrixChaos.noiseConst_pos`. -/

public section

namespace MatrixChaos.Provider

variable {d : ℕ}

theorem noiseConst_pos (hd : 2 ≤ d) {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (_hrad : IsRadial φ) {γ : ℝ} (hγ : (d : ℝ) ≤ γ) :
    0 < noiseConst d γ k₀ := by
  -- radiality is part of the setting; the sphere-integral form of `c_{d,k₀}` needs none
  exact Noise.noiseConst_pos_of_satisfiesK2 (by omega) hk₀ hγ

end MatrixChaos.Provider
