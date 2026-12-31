module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cubeAverage
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box

/-! # Volumes and averages on concentric cubes (Section 5.4)

Source: `sections/05-dimension.tex:89` and `161-164`. For `I = x + □_l`, `W_I = x + □_{l+2}` and
`V_I = x + □_{l+2+b}` one has `|V_I| = 3^{db} |W_I|` and `|V_I| = 3^{d(b+2)} |I|`, so an average of a
nonnegative function over the smaller cube is at most this ratio times the average over `V_I`. The
inclusions `I ⊆ W_I ⊆ x + □_r ⊆ V_I` are AZ's `TwoLevel.chainA_cube_subset`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- `|x + □_{i+b}| = 3^{db} |y + □_i|`. -/
theorem volume_cube_add_nat (x y : Vec d) (i : ℤ) (b : ℕ) :
    (volume (cube x (i + b))).toReal = (3 : ℝ) ^ (d * b) * (volume (cube y i)).toReal := by
  rw [chain_volume_cube, chain_volume_cube, zpow_add₀ three_ne_zero, zpow_natCast, mul_pow, ← pow_mul,
    mul_comm, mul_comm b d]

/-- `⨍_{x + □_i} f ≤ 3^{db} ⨍_{x + □_{i+b}} f` for `f ≥ 0`. -/
theorem volumeAverage_cube_le_add_nat (x : Vec d) (i : ℤ) (b : ℕ) {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube x (i + b))) :
    volumeAverage (cube x i) f ≤ (3 : ℝ) ^ (d * b) * volumeAverage (cube x (i + b)) f := by
  have h3 : (0 : ℝ) < 3 ^ (d * b) := by positivity
  rw [volumeAverage, volumeAverage, volume_cube_add_nat x x, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ h3.ne', one_mul]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hint (ae_of_all _ hf)
      (chainA_cube_subset x (by lia : i ≤ i + b)).eventuallyLE)
    (inv_nonneg.2 ENNReal.toReal_nonneg)

end ScalarMultifractal.Dimension.Local
