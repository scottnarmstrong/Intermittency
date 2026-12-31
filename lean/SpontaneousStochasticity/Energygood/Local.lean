module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Energygood.Harmonic
import SpontaneousStochasticity.Energygood.SkewLoad
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Local equation for the omitted block -/

public section

namespace SpontaneousStochasticity.Energygood

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open Interfaces Interfaces.Energygood
open scoped Matrix.Norms.Elementwise

/-- On regular shells the actual omitted coefficient splits into the
base cutoff and the normalized upper increment times the base diffusivity. -/
theorem block_omitted_split {d : ℕ} {gamma cstar : ℝ} (hg : 0 < gamma)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh0 : 0 ≤ h0) (hh : h0 ≤ h)
    (ω : OmegaReg d gamma) (adjoint : Bool) (x : Vec d) :
    let σ : ℝ := effectiveDiffusivity P hP m ν
    let B := Blocks.normalizedUpperBlock P hP ν m h h0 ω.1
    Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) +
        Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω.1 x) =
      Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) +
        Blocks.retainedShellSum m ∅ ∅ ω.1 x) + σ • Compare.comparisonOrient adjoint (B x) := by
  intro σ B
  have hσ : σ ≠ 0 := (effectiveDiffusivity P hP m ν).2.ne'
  rw [← Blocks.neutralBlockCoefficient_eq_retained hg ν m h h0 hh0 hh ω x,
    Blocks.neutralBlockCoefficient, coefficientCutoff_apply,
    ← Blocks.retainedShellSum_eq_abk_cutoff hg ω]
  change Compare.comparisonOrient adjoint (_ + finiteShellIncrement ω.1 (m + h0) (m + h) x) = _
  have hB : σ • B x = finiteShellIncrement ω.1 (m + h0) (m + h) x := by
    change σ • (σ⁻¹ • finiteShellIncrement ω.1 _ _ x) = _
    rw [smul_smul, mul_inv_cancel₀ hσ, one_smul]
  rw [← hB]
  cases adjoint
  · rfl
  · change (_ + σ • B x).transpose = _ + σ • (B x).transpose
    rw [Matrix.transpose_add, Matrix.transpose_smul]
    rfl

/-- The omitted-block equation and the centered signed load in sections/06-rate.tex:98–102. -/
theorem blockLocalStmt_cond : blockLocalStmt := by
  intro d gamma cstar hg _ P hP ν m c1 h0 hact h σ B a a0 e _ F hF
  have hh0 : 0 ≤ h0 := by have H := hact.2.2.2.2.1; omega
  have hh : h0 ≤ h := by have H := hact.2.2.2.2.2; omega
  have har := ae_all_iff.2 fun adjoint =>
    ae_block_omitted_harmonic P hP ν m h h0 hh0 hh e adjoint (F adjoint) (hF adjoint)
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d gamma :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet gamma)).2
      (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hreg, har] with ω hω hhar
  refine ⟨hω, fun adjoint k _ _ u hu => ?_⟩
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
  let A := fun x => Compare.comparisonOrient adjoint (a ω x)
  let J := ShellField.scale σ⁻¹
    (Algsuperdiff.Section3.Provider.Stream.shellIncrement ω (m + h0) (m + h))
  have hBJ : B ω = (J : Vec d → Mat d) := Blocks.normalizedUpperBlock_eq_shellField P hP ν m h h0 ω
  let J' := fun x => Compare.comparisonOrient adjoint (B ω x)
  have hA : Continuous A := by
    let K := Blocks.retainedShellSum m ∅ ∅ ω
    have hc : Continuous (fun x => (ν : ℝ) • (1 : Mat d) + K x) :=
      continuous_const.add K.continuous
    cases adjoint
    · exact hc
    · exact hc.matrix_transpose
  have hJ' : ContDiff ℝ 1 J' := by
    have hc : ContDiff ℝ 1 (B ω) := hBJ ▸ J.contDiff_two.of_le (by norm_num)
    cases adjoint
    · exact hc
    · exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
        (contDiff_pi.mp ((contDiff_pi.mp hc) j)) i
  have hskew : ∀ x, (J' x).transpose = -J' x := by
    intro x
    have hs : (B ω x).transpose = -(B ω x) := by rw [hBJ]; exact J.skew x
    cases adjoint
    · exact hs
    · change (B ω x).transpose.transpose = -(B ω x).transpose
      rw [Matrix.transpose_transpose, hs, neg_neg]
  have hsplit : (fun x => Compare.comparisonOrient adjoint (a0 ω x)) =
      (fun x => A x + σ • J' x) :=
    funext (block_omitted_split hg P hP ν m h h0 hh0 hh ⟨ω, hω⟩ adjoint)
  have hw := hhar adjoint k u hu
  change IsDivFormWeakSolutionOn (fun x => Compare.comparisonOrient adjoint (a0 ω x)) Q u 0 at hw
  rw [hsplit] at hw
  exact block_skewLoad_of_homogeneous (Resolvent.killed_openCube_domain 0 _) hA hJ' hskew σ u hw

end SpontaneousStochasticity.Energygood
