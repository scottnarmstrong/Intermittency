module

public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceSigma
import SpontaneousStochasticity.Compare.ClassAdmission
import SpontaneousStochasticity.Compare.Radius
import SpontaneousStochasticity.Compare.Discharged
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Comparison field formulas, regularity, and projected variance -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 Grad MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- The comparison formulas and the two bounded bump derivatives. -/
theorem comparisonFieldDefStmt_holds : Interfaces.Compare.comparisonFieldDefStmt := by
  intro d gamma cstar c1 P hP ν m h0 _ ψ hψ s _ h σ B ρ Btr
  exact ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
    comparison_bump_derivatives_bounded hψ⟩

/-- The clipped field inherits the upper-shell measurability and symmetries. -/
theorem comparisonFieldPropertiesStmt_holds : Interfaces.Compare.comparisonFieldPropertiesStmt := by
  intro d gamma cstar c1 P hP ν m h0 hb ψ hψ h B ρ Btr
  let hd := (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
  obtain ⟨φ, L, heq, hφ, hL⟩ := comparison_bump_lipschitz hψ
  have hrange : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => heq ht ▸ hψ.2.1 t ht
  have hzero : ∀ t ≥ 1, φ t = 0 :=
    fun t ht => (heq (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  have hone : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), φ t = 1 :=
    fun t ht => (heq ht.1).trans (hψ.2.2.1 t ht)
  have hwidth : h0 < h := by
    have hh : 4 ≤ h := hb.2.2.2.2.1
    have hq : 4 * h0 ≤ h := hb.2.2.2.2.2.2
    omega
  have hclip : Btr = clippedUpperBlock P hP ν m h h0 hd φ :=
    clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd heq
  have hclass := clippedUpperBlock_isStationarySkewField hP ν m h h0 hwidth hd
    hL.continuous hrange hzero 1
  change Blocks.IsStationarySkewField P
    (fun ω x => (1 : ℝ) • clippedUpperBlock P hP ν m h h0 hd φ ω x) _ at hclass
  simp only [one_smul] at hclass
  obtain ⟨_, hcont, hskew, hshift, _, hneg, hrot, _⟩ := hclass
  rw [hclip]
  refine ⟨hcont, fun ω x => ⟨hskew ω x,
      clippedUpperBlock_frobenius_le hP ν m h h0 hd hrange hzero ω x⟩,
    Model.omegaReg_measure_eq_one P hP, ?_, ?_, hshift, hneg, hrot⟩
  · intro ω _
    refine ⟨?_, clippedUpperBlock_contDiff_two hP ν m h h0 hd
      (comparison_euclideanProjection64_norm_pos hd) (hφ.of_le (by norm_num)) hone ω⟩
    change ContDiff ℝ 2 (Blocks.normalizedUpperBlock P hP ν m h h0 ω)
    unfold Blocks.normalizedUpperBlock
    simp only [finiteShellIncrement_apply, shellReg, ShellField.forgetShell_apply]
    exact (ContDiff.sum fun k _ => (ω k).contDiff_two).const_smul _
  · change @Measurable _ _ (Shell.restrictionSigma (Set.Ioc (m + h0) (m + h)) Set.univ)
      MeasurableSpace.pi (clippedUpperBlock P hP ν m h h0 hd φ)
    rw [comparison_restrictionSigma_univ_eq_indexSigma]
    let : MeasurableSpace (ShellSequence d) := shellIndexSigma (Set.Ioc (m + h0) (m + h))
    exact Measurable.of_eval fun x => clippedUpperBlock_measurable_upper hP ν m h h0 hd hL.continuous x

/-- The projected upper-block forcing has the variance of the source shell sum. -/
theorem comparisonFieldVarianceStmt_holds : Interfaces.Compare.comparisonFieldVarianceStmt := by
  intro d gamma cstar c1 P hP ν m h0 _ e he h B f
  let F := comparisonUpperForcing hP ν m h h0 e he
  have hF : (⇑F : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] f :=
    ae_comparisonUpperForcing hP ν m h h0 e he
  have hf := (Lp.memLp F).ae_eq hF
  have hto : hf.toLp f = F := Lp.ext (hf.coeFn_toLp.trans hF.symm)
  refine ⟨hf, ?_⟩
  change _ =
    ‖(shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).orthogonalProjectionOnto (hf.toLp f)‖ ^ 2
  rw [hto]
  change _ = ‖comparisonProjection P F‖ ^ 2
  rw [comparisonVariance_eq_norm_sq hP ν m h h0 e he]
  unfold Interfaces.Compare.comparisonVariance comparisonVariance
  rw [zpow_neg, inv_pow]
  rfl

end SpontaneousStochasticity.Compare
