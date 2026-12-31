module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.compEulerFlow
import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.L2.Limit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Proof of `MatrixChaos.existsUnique_tendsto_compEulerFlow`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem existsUnique_tendsto_compEulerFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] EuclideanSpace ℝ (Fin d), MemLp L 2 P ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - L ω) 2 P)
        atTop (𝓝 0) :=
  by
    have hκ : Continuous (fun a => Real.sqrt (g a)) := Real.continuous_sqrt.comp hg
    have hb (a a' : ℝ≥0) (haa' : a ≤ a') :
        ∃ τ ∈ Set.Icc a a', Real.sqrt (g a) = Real.sqrt (g τ) :=
      ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
    obtain ⟨F, hF, hlim⟩ := flowDriver_exists_limit
      (hW.isFlowDriver_forward hd hQ s t) hκ hb le_rfl hst le_rfl x
    obtain ⟨hmem, hconv⟩ := hlim 2 le_rfl
    have hN (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hconv' := hconv atTop (fun n => gridOn s t (2 ^ n))
      (Eventually.of_forall fun n => isFlowPartition_gridOn hst (hN n))
      (tendsto_mesh_gridOn hpow s t)
    let L := AEEqFun.mk (μ := P) F hF.aestronglyMeasurable
    have hLF : L =ᵐ[P] F := AEEqFun.coeFn_mk F _
    have hL : MemLp L 2 P ∧
        Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - L ω) 2 P)
          atTop (𝓝 0) := by
      refine ⟨(by exact_mod_cast hmem : MemLp F 2 P).ae_eq hLF.symm, ?_⟩
      have hconv₂ : Tendsto (fun n : ℕ =>
          eLpNorm (fun ω => flowEuler (fun u ω y => -W u ω y)
            (fun a _ => Real.sqrt (g a)) (gridOn s t (2 ^ n)) ω x - F ω) 2 P) atTop (𝓝 0) := by
        exact_mod_cast hconv'
      refine hconv₂.congr (fun n => ?_)
      rw [compEulerFlow_eq_flowEuler W g s t _ (hN n)]
      exact eLpNorm_congr_ae (hLF.symm.mono fun ω hω => congrArg (fun y => _ - y) hω)
    refine ⟨L, hL, fun L' hL' => AEEqFun.ext ?_⟩
    exact tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL'.2)
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL.2)

end MatrixChaos.Provider
