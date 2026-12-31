module

public import AnomalousScaling.TwoLevel.B3.Equations
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.A1.BandReadout
import AnomalousScaling.FirstOrder.Defs.Quantities

/-!
# The child-chain defect in the two-level remainder

On the second chain the lower-band forcing acts on the affine-data child
solution. The fractional forcing uses the small-scale window estimate and
the large-scale box bound. The L² forcing uses the box bound for the
child's affine correction.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.FirstOrder AnomalousScaling.Block
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

/-- Step 4 on the child chain, with the window bounds and the diffusivity
comparison expressed separately. The shell sum here uses unweighted shell
maxima, before the normalization by the square root of the scale gap. -/
theorem exists_twoRem_child_defect_le (d : ℕ) [NeZero d] {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : ℤ → ShellField d) (c L : ℤ) (z y : Vec d) (j : ℤ)
      (_hq : cube y j ⊆ cube z L) (ξ' : Vec d) (v : H1Function (cube z L))
      (γ ν σ b A : ℝ), 0 < σ → 0 ≤ b → 0 ≤ A →
      (∀ k ∈ Finset.Ioc c L, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc c L, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A) →
      ∀ (Yenergy Yfrac Ybox : ℝ≥0∞),
      ENNReal.ofReal (foEnergy σ ν (cube y j) v.grad) ≤ Yenergy →
      (∀ k ∈ Finset.Ioc c L, (∑' l : {l : ℤ // l ≤ min k j},
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k j - l : ℤ) : ℝ)) *
          averagedOscillation z L l v.toFun (cube y j) ^ 2)) ≤ Yfrac ^ 2) →
      (∀ k ∈ Finset.Ioc c L, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation z L l v.toFun (cube y j)) ≤ Yfrac) →
      (∀ k ∈ Finset.Ioc c L, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation z L l
          (fun x ↦ v.toFun x - vecDot ξ' x) (cube y j)) ≤ Ybox) →
      let S (k : ℤ) := cube y j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc c L, shellSize γ k (S k) (ω k)
      let E (t : ℝ) := ENNReal.ofReal (homogErrorS t 1 y j (coeffField ν c ω) σ)
      ENNReal.ofReal (twoRemDTwo s ν σ ω c L z ξ' v y j) ≤
        E (1 / 16) * Yenergy +
          ENNReal.ofReal (C * b) * X * (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Yfrac + Ybox) := by
  obtain ⟨Cf, hCf, Hf⟩ := exists_freshBand_window_frac d hs
  obtain ⟨Cb, hCb, Hb⟩ := exists_freshBand_window_L2 d
  let C := max 1 (max Cf Cb)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro ω c L z y j hq ξ' v γ ν σ b A hσ hb hA hratio hamp Ye Yf Yb he hlo hhi hbhi S X E
  have hC₁ : Cf ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : Cb ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hE₁ := homogErrorS_nonneg (d := d) (s := 1 / 16) (by norm_num) 1 y j (coeffField ν c ω) σ
  have hE₂ := homogErrorS_nonneg (d := d) (s := s / 8) (div_pos hs.1 (by norm_num)) 1 y j (coeffField ν c ω) σ
  let f := fun x ↦ v.toFun x - vecDot ξ' x
  have hf : MemLp f 2 (volume.restrict (cube z L)) := by
    have H := (twoRemAffine z L ξ').memL2
    rw [twoRemAffine_toFun] at H
    exact v.memL2.sub H
  have hL2 := (Hb ω c L z (cube y j) j (isBox_cube y j) hq f hf γ σ b hσ hb hratio Yb hbhi).2
  have hF := Hf ω c L z (cube y j) j (isBox_cube y j) hq v.toFun v.memL2
    γ σ b A hσ hb hA hratio hamp Yf hlo hhi
  have hF' : ENNReal.ofReal (foForcing σ s y j (partitionForcingBand ω c L z L v.toFun)) ≤
      ENNReal.ofReal (Cf * b * A) * X * Yf := by
    unfold foForcing
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_mul (by positivity)]
    rw [← mul_assoc]
    exact (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le).trans hF
  unfold twoRemDTwo blkDefectR
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hE₁ (foEnergy_nonneg ..))
        (mul_nonneg (mul_nonneg hE₂ (by positivity)) (foForcing_nonneg hσ.le _ _ _ _)))
      (mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg ..)),
    ENNReal.ofReal_add (mul_nonneg hE₁ (foEnergy_nonneg ..))
      (mul_nonneg (mul_nonneg hE₂ (by positivity)) (foForcing_nonneg hσ.le _ _ _ _)),
    ENNReal.ofReal_mul hE₁, ENNReal.ofReal_mul (mul_nonneg hE₂ (by positivity)),
    ENNReal.ofReal_mul hE₂, ENNReal.ofReal_add zero_le_one hE₂, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  change E (1 / 16) * _ + E (s / 8) * (1 + E (s / 8)) * _ + _ ≤ _
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl he) (mul_le_mul' le_rfl hF')) hL2).trans ?_
  rw [mul_add (ENNReal.ofReal (C * b) * X), ← add_assoc]
  apply add_le_add (add_le_add le_rfl ?_) (mul_le_mul' (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₂ hb)) le_rfl) le_rfl)
  rw [ENNReal.ofReal_mul (mul_nonneg hCf.le hb)]
  calc
    _ = ENNReal.ofReal (Cf * b) * X *
        (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Yf) := by ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁ hb)) le_rfl) le_rfl

end AnomalousScaling.TwoLevel
