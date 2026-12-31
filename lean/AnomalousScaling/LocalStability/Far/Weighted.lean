module

public import AnomalousScaling.LocalStability.Defs.Weight
import AnomalousScaling.Block.Block.Shells
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.pairIndex
import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Root.Defs.Expansion

/-!
# Reduction of the weighted far-adjoint moment

Independence gives the reduction at AZ `sections/12-local-stability.tex:359–362`
once both far quantities are measurable for the joined sigma-algebra.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- The factor four in the reduction of the `(1 + w)` weighted second moment, for a weight `w` of
mean one measurable for `𝓕_{≤L'}(closure W'_i)`. -/
theorem lintegral_loc_far_weighted_le_of_weight {d : ℕ} [NeZero d] {cstar γ : ℝ}
    (M : ABKModel d) (hM : IsShellModel M γ cstar) {n L' L m : ℤ} (i : pairIndex d n L' L m)
    {w : (ℤ → ShellField d) → ℝ≥0∞}
    (hwm : Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w)
    (hw1 : ∫⁻ ω, w ω ∂M.P.toMeasure = 1) {ε F : (ℤ → ShellField d) → ℝ}
    (hεm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε)
    (hFm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] F) (t : ℝ) :
    (∫⁻ ω, (1 + w ω) * ENNReal.ofReal ((ε ω + t * F ω) ^ 2) ∂M.P.toMeasure) ≤
      4 * (∫⁻ ω, ENNReal.ofReal (ε ω ^ 2) ∂M.P.toMeasure) +
        4 * ENNReal.ofReal (t ^ 2) * (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂M.P.toMeasure) := by
  let Ξ := {x : Vec d | ∀ y ∈ cube (latticePt n i.1.2) L',
    2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ Book.Ch02.vecNorm (x - y)}
  let Y := fun ω ↦ ENNReal.ofReal ((ε ω + t * F ω) ^ 2)
  have hΞ : IsClosed Ξ := by
    have hh : Ξ = ⋂ y ∈ cube (latticePt n i.1.2) L',
        {x | 2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ Book.Ch02.vecNorm (x - y)} := by
      ext x
      simp only [Ξ, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hh]
    refine isClosed_biInter fun y _ ↦ isClosed_le continuous_const ?_
    unfold Book.Ch02.vecNorm
    fun_prop
  have hdist (x : Vec d) (hx : x ∈ Ξ)
      (y : Vec d) (hy : y ∈ cube (latticePt n i.1.2) L') :
      Real.sqrt d * (3 : ℝ) ^ L' ≤ Book.Ch02.vecNorm (x - y) := by
    have hh := hx y hy
    exact (by nlinarith only [Real.sqrt_nonneg (d : ℝ), zpow_nonneg (zero_le_three : (0 : ℝ) ≤ 3) L', hh,
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (zpow_nonneg (zero_le_three : (0 : ℝ) ≤ 3) L')])
  have hupper : sigmaIoc M L' m ≤ completion M.P.toMeasure (⨆ k ∈ Set.Ioi L',
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance) :=
    Block.blk_shellSigma_mono M (show Set.Ioc L' m ⊆ Set.Ioi L' from fun _ hk ↦ hk.1)
  have hYm : Measurable[sigmaLE M L' Ξ ⊔ completion M.P.toMeasure (⨆ k ∈ Set.Ioi L',
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)] Y :=
    (((hεm.add (hFm.const_mul t)).pow_const 2).ennreal_ofReal).mono
      (sup_le_sup_left hupper _) le_rfl
  change (∫⁻ ω, (1 + w ω) * Y ω ∂M.P.toMeasure) ≤ _
  rw [lintegral_one_add_weight_mul M hM hwm hw1 hΞ.measurableSet hdist hYm]
  have hYle (ω : ℤ → ShellField d) : Y ω ≤
      2 * ENNReal.ofReal (ε ω ^ 2) + 2 * ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (F ω ^ 2) := by
    dsimp [Y]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (sq_nonneg t)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg (ε ω - t * F ω)])
  have hεae : AEMeasurable (fun ω ↦ ENNReal.ofReal (ε ω ^ 2)) M.P.toMeasure := by
    have hle : farSigma M i ⊔ sigmaIoc M L' m ≤
        (inferInstance : MeasurableSpace (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure)) :=
      sup_le (Root.sigmaLE_le_completedSigma M _ _)
        (Root.completion_le_completedSigma M (shellsSigma_le_pi _))
    exact NullMeasurable.aemeasurable (((hεm.pow_const 2).ennreal_ofReal).mono hle le_rfl)
  refine (mul_le_mul_right (lintegral_mono hYle) _).trans_eq ?_
  have hterm : AEMeasurable (fun ω ↦ 2 * ENNReal.ofReal (ε ω ^ 2)) M.P.toMeasure :=
    aemeasurable_const.mul hεae
  rw [lintegral_add_left' hterm, lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top), mul_add]
  norm_num [mul_assoc, ← mul_assoc]

/-- The factor four in the reduction of the (1+mathsf w) weighted second moment. -/
theorem lintegral_loc_far_weighted_le_of_one_le {d : ℕ} [NeZero d] {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {n L' L m : ℤ} (hL' : n + 2 ≤ L') (i : pairIndex d n L' L m)
    {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1)
    {p : ℝ} (hp : 1 ≤ p) (hS₀ : 0 < structureFunction M n e e' p L')
    (hS : structureFunction M n e e' p L' < ⊤)
    {ε F : (ℤ → ShellField d) → ℝ}
    (hεm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε)
    (hFm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] F) (t : ℝ) :
    (∫⁻ ω, (1 + locWeight M n e e' p hL' i.1.2 ω) *
      ENNReal.ofReal ((ε ω + t * F ω) ^ 2) ∂M.P.toMeasure) ≤
      4 * (∫⁻ ω, ENNReal.ofReal (ε ω ^ 2) ∂M.P.toMeasure) +
        4 * ENNReal.ofReal (t ^ 2) * (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂M.P.toMeasure) :=
  lintegral_loc_far_weighted_le_of_weight M hM i
    (measurable_locWeight M n e e' p (zero_le_one.trans hp) hL' i.1.2)
    (lintegral_locWeight_of_one_le hcstar hγ M hM hR n he he' hp hL' i.1.2 hS₀ hS) hεm hFm t

/-- The order-two specialization. -/
theorem lintegral_loc_far_weighted_le {d : ℕ} [NeZero d] {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    {n L' L m : ℤ} (hL' : n + 2 ≤ L') (i : pairIndex d n L' L m)
    {e e' : Vec d} (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1)
    {p : ℝ} (hp : 2 ≤ p) (hS₀ : 0 < structureFunction M n e e' p L')
    (hS : structureFunction M n e e' p L' < ⊤)
    {ε F : (ℤ → ShellField d) → ℝ}
    (hεm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] ε)
    (hFm : Measurable[farSigma M i ⊔ sigmaIoc M L' m] F) (t : ℝ) :
    (∫⁻ ω, (1 + locWeight M n e e' p hL' i.1.2 ω) *
      ENNReal.ofReal ((ε ω + t * F ω) ^ 2) ∂M.P.toMeasure) ≤
      4 * (∫⁻ ω, ENNReal.ofReal (ε ω ^ 2) ∂M.P.toMeasure) +
        4 * ENNReal.ofReal (t ^ 2) * (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂M.P.toMeasure) :=
  lintegral_loc_far_weighted_le_of_one_le hcstar hγ M hM hR hL' i he he' (one_le_two.trans hp) hS₀ hS hεm hFm t

end AnomalousScaling.LocalStability
