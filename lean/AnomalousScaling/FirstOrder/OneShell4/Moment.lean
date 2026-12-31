module

public import AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
public import AnomalousScaling.FirstOrder.OneShell4.Fresh
import AnomalousScaling.FirstOrder.OneShell4.FactorMoment
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The eighth moment of the band remainder factor

This is the ordinary moment estimate of AZ 13:406. The shell maximum and
the fresh matrix may share upper shells.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

universe u

/-- The factor `𝖷` in AZ 13:406 has an (L^8) bound of order (h^2). -/
theorem exists_eLpNorm_oneShell_band_factor_le (d Nstar : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      ∀ h : ℕ, 1 ≤ h → m - L' ≤ (Nstar : ℤ) * h → m - L = h → γ * h ≤ 1 →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (J : Fin 3 × ℤ → Ω → ShellField d), (∀ i, Measurable (J i)) →
        (∀ i, μ.map (J i) = M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω i.2)) →
      ∀ ω₀ : Ω → (ℤ → ShellField d), MeasurePreserving ω₀ μ M.P.toMeasure →
      ∀ e : Vec d, vecNorm e ≤ 1 →
        let Z := fun ω ↦ (oneShellMaximum γ L' m J ω).toReal
        let T := fun ω ↦ blockFresh M hs i (ω₀ ω)
        let ξ := fun ω ↦ matVecMul (1 + T ω) e
        eLpNorm (fun ω ↦ (1 + Z ω) ^ 3 * (1 + vecNorm (ξ ω)) ^ 3 *
          (1 + (√γ)⁻¹ * matrixOperatorNorm (T ω))) 8 μ ≤ ENNReal.ofReal (C * (h : ℝ) ^ 2) := by
  obtain ⟨K, γ₀, hK, hγ₀, HF⟩ := exists_eLpNorm_blockFresh_band_le d hc
  obtain ⟨B, hB, HZ⟩ := eLpNorm_oneShellMaximum_le.{u} d Nstar
  let A := 1 + B * (√(48 : ℝ) + 1)
  let D := 2 + K * √(96 : ℝ)
  let E := 1 + K * √(32 : ℝ)
  refine ⟨A ^ 3 * D ^ 3 * E, γ₀, by dsimp [A, D, E]; positivity, hγ₀, ?_⟩
  intro γ hγ hγ₀ M hM n L' L m hs i h hh hgap hml hsmall Ω _ μ _ J hJ hlaw ω₀ hω₀ e he Z T ξ
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hr : 1 ≤ √(h : ℝ) := Real.one_le_sqrt.2 hhR
  have hγh : √(γ * h) ≤ 1 := Real.sqrt_le_one.2 hsmall
  have hγh0 : 0 ≤ √(γ * h) := Real.sqrt_nonneg _
  have hmlR : ((m - L : ℤ) : ℝ) = h := by exact_mod_cast hml
  have hγh' : γ * ((m - L : ℤ) : ℝ) ≤ 1 := by rw [hmlR]; exact hsmall
  let Y : Ω → ℝ := fun ω ↦ matrixOperatorNorm (T ω)
  let X : Ω → ℝ := fun ω ↦ vecNorm (ξ ω)
  have hY₀ (ω : Ω) : 0 ≤ Y ω := matrixOperatorNorm_nonneg _
  have hX₀ (ω : Ω) : 0 ≤ X ω := vecNorm_nonneg _
  have : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hTm : AEStronglyMeasurable (blockFresh M hs i) M.P.toMeasure := (NullMeasurable.aemeasurable (Measurable.mono (measurable_blockFresh M hs i)
    (Root.completion_le_completedSigma M (iSup₂_le fun k _ ↦
      (measurable_pi_apply k).comap_le)) le_rfl)).aestronglyMeasurable
  have hY' : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (blockFresh M hs i ω)) M.P.toMeasure :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hTm
  have hY : AEStronglyMeasurable Y μ := hY'.comp_quasiMeasurePreserving hω₀.quasiMeasurePreserving
  have hX : AEStronglyMeasurable X μ := by
    have hc : Continuous (fun A : Mat d ↦ matVecMul (1 + A) e) := by
      change Continuous (fun A : Mat d ↦ (1 + A).mulVec e)
      fun_prop
    have h := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.comp hc
    exact h.comp_aestronglyMeasurable (hTm.comp_quasiMeasurePreserving hω₀.quasiMeasurePreserving)
  have hZ : AEStronglyMeasurable Z μ :=
    ((measurable_oneShellMaximum γ L' m hJ).ennreal_toReal).aestronglyMeasurable
  have hYb (q : ℝ) (hq : 1 ≤ q) :
      eLpNorm Y (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * √q * √(γ * h)) := by
    rw [show Y = (fun ω ↦ matrixOperatorNorm (blockFresh M hs i ω)) ∘ ω₀ from rfl,
      eLpNorm_comp_measurePreserving hY' hω₀, ← hmlR]
    exact HF hγ hγ₀ M hM hs i hγh' q hq
  have hconst (p : ℝ≥0∞) (hp : p ≠ 0) : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p μ = 1 := by
    rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _)]
    simp
  have hZ48 : eLpNorm (fun ω ↦ 1 + Z ω) 48 μ ≤ ENNReal.ofReal (A * √(h : ℝ)) := by
    obtain rfl : M.gamma = γ := hM.1
    have hZb : eLpNorm Z 48 μ ≤ ENNReal.ofReal (B * (√(48 : ℝ) + √(h : ℝ))) := by
      rw [← eLpNorm_ofReal Z (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      refine (eLpNorm_mono_enorm_ae (g := oneShellMaximum M.gamma L' m J)
        (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hZ) (Filter.Eventually.of_forall fun _ ↦ ?_)).trans ?_
      · simpa only [enorm_eq_self] using ENNReal.ofReal_toReal_le
      · simpa only [ENNReal.ofReal_ofNat] using HZ M hh hgap J hJ hlaw 48 (by norm_num)
    have hsum : eLpNorm (fun ω ↦ 1 + Z ω) 48 μ ≤ 1 + ENNReal.ofReal (B * (√(48 : ℝ) + √(h : ℝ))) := by
      have H := eLpNorm_add_le (μ := μ) (f := fun _ : Ω ↦ (1 : ℝ)) (g := Z)
        (by norm_num : (1 : ℝ≥0∞) ≤ 48)
      rw [hconst _ (by norm_num)] at H
      exact H.trans (add_le_add_right hZb _)
    refine hsum.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [A]
    nlinarith only [sub_nonneg.2 hr, mul_nonneg (by positivity : 0 ≤ B * √(48 : ℝ)) (sub_nonneg.2 hr)]
  have hX96 : eLpNorm (fun ω ↦ 1 + X ω) 96 μ ≤ ENNReal.ofReal D := by
    have hx (ω : Ω) : X ω ≤ 1 + Y ω := by
      change vecNorm (matVecMul (1 + T ω) e) ≤ 1 + Y ω
      rw [show matVecMul (1 + T ω) e = e + matVecMul (T ω) e by
        change (1 + T ω).mulVec e = _
        rw [Matrix.add_mulVec, Matrix.one_mulVec]
        rfl]
      exact (chain_vecNorm_add_le _ _).trans (add_le_add he
        ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
          ((mul_le_mul_of_nonneg_left he (hY₀ ω)).trans_eq (mul_one _))))
    have hmono : eLpNorm (fun ω ↦ 1 + X ω) 96 μ ≤ eLpNorm (fun ω ↦ 2 + Y ω) 96 μ := by
      refine eLpNorm_mono_ae (aestronglyMeasurable_const.add hX) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (add_nonneg zero_le_one (hX₀ ω)),
        Real.norm_of_nonneg (add_nonneg zero_le_two (hY₀ ω))]
      linarith only [hx ω]
    refine hmono.trans ?_
    have hY96 : eLpNorm Y 96 μ ≤ ENNReal.ofReal (K * √(96 : ℝ) * √(γ * h)) := by
      simpa only [ENNReal.ofReal_ofNat] using hYb 96 (by norm_num)
    have H := eLpNorm_add_le (μ := μ) (f := fun _ : Ω ↦ (2 : ℝ)) (g := Y)
      (by norm_num : (1 : ℝ≥0∞) ≤ 96)
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)] at H
    simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at H
    refine H.trans ((add_le_add_right hY96 _).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [D]
      linarith only [mul_le_mul_of_nonneg_left hγh (by positivity : 0 ≤ K * √(96 : ℝ))])
  have hT32 : eLpNorm (fun ω ↦ 1 + (√γ)⁻¹ * Y ω) 32 μ ≤ ENNReal.ofReal (E * √(h : ℝ)) := by
    have hσ : 0 < √γ := Real.sqrt_pos.2 hγ
    have hY32 : eLpNorm Y 32 μ ≤ ENNReal.ofReal (K * √(32 : ℝ) * √(γ * h)) := by
      simpa only [ENNReal.ofReal_ofNat] using hYb 32 (by norm_num)
    have H := eLpNorm_add_le (μ := μ) (f := fun _ : Ω ↦ (1 : ℝ)) (g := (√γ)⁻¹ • Y)
      (by norm_num : (1 : ℝ≥0∞) ≤ 32)
    rw [hconst _ (by norm_num), eLpNorm_const_smul] at H
    rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 hσ.le)] at H
    refine H.trans ((add_le_add_right (mul_le_mul_right hY32 _) _).trans ?_)
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), Real.sqrt_mul hγ.le]
    apply ENNReal.ofReal_le_ofReal
    have hs : (√γ)⁻¹ * (K * √(32 : ℝ) * (√γ * √(h : ℝ))) = K * √(32 : ℝ) * √(h : ℝ) := by
      calc
        _ = ((√γ)⁻¹ * √γ) * (K * √(32 : ℝ) * √(h : ℝ)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hσ.ne', one_mul]
    rw [hs]
    dsimp only [E]
    linarith only [hr]
  refine (oneShell_band_factor_moment_le hZ hX hY (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (.of_forall hX₀) hZ48 hX96 hT32).trans_eq ?_
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  rw [← ENNReal.ofReal_pow (mul_nonneg hA (Real.sqrt_nonneg _)), ← ENNReal.ofReal_pow hD,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have heq : √(h : ℝ) ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [show (A * √(h : ℝ)) ^ 3 * D ^ 3 * (E * √(h : ℝ)) =
    A ^ 3 * D ^ 3 * E * (√(h : ℝ) ^ 2) ^ 2 by ring, heq]

end AnomalousScaling.FirstOrder
