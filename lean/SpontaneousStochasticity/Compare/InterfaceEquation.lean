module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Compare.Corrector
import SpontaneousStochasticity.Compare.InterfaceGeometry
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.StationaryGradient
import SpontaneousStochasticity.Compare.Radius

/-! # The integral equation and full uniqueness for the comparison field -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Grad Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- In either orientation, the clipped matrix is multiplication by a unit sign. -/
theorem comparisonOrient_clippedUpperBlock (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) (ψ : ℝ → ℝ)
    (adjoint : Bool) (ω : ShellSequence d) (x : Vec d) :
    let A := clippedUpperBlock P hP ν m h h0 hd ψ ω x
    Interfaces.Compare.comparisonOrient adjoint A = (if adjoint then (-1 : ℝ) else 1) • A := by
  apply comparisonOrient_eq_smul
  apply comparisonClip_skew
  unfold Blocks.normalizedUpperBlock
  rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]

/-- The integral equation and the orthogonality formulation have the same solutions. -/
theorem comparisonStationarySolution_iff_signed (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {ψ : ℝ → ℝ}
    (hcont : Continuous ψ) (hrange : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, ψ t = 0) (adjoint : Bool) (H V : ShellGradientL2 P) :
    Interfaces.Compare.isComparisonStationarySolution P
      (clippedUpperBlock P hP ν m h h0 hd ψ) 1 adjoint H V ↔
      IsComparisonSolution (clippedUpperBlockOperator hP ν m h h0 hd hcont hrange hzero)
        (if adjoint then -1 else 1) H V := by
  let K := clippedUpperBlockOperator hP ν m h h0 hd hcont hrange hzero
  let sign : ℝ := if adjoint then -1 else 1
  let Y := sign • shellBoundedCoefficientOperator K V
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  rw [Submodule.mem_orthogonal']
  apply forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [L2.inner_def]
  apply Iff.of_eq
  apply congrArg (· = (0 : ℝ))
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (V + Y) H, Lp.coeFn_add V Y,
    Lp.coeFn_smul sign (shellBoundedCoefficientOperator K V),
    ae_shellBoundedCoefficientOperator_apply K V,
    ae_clippedUpperBlockOperator hP ν m h h0 hd hcont hrange hzero] with ω h₁ h₂ h₃ h₄ h₅
  change _ = ⟪(V + Y + H : ShellGradientL2 P) ω, W ω⟫_ℝ
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply]
  change Y ω = _ at h₃
  change K ω = _ at h₅
  rw [h₃, Pi.smul_apply, h₄, h₅, one_smul, add_matVecMul]
  congr 2
  rw [show matVecMul (1 : Mat d) (V ω).toVec = (V ω).toVec by
    ext i
    simp [matVecMul, Matrix.one_apply]]
  change HilbertVec.ofVecL d _ = _
  rw [map_add]
  congr 1
  unfold shellSkewOperator
  rw [comparisonOrient_clippedUpperBlock, smul_matVecMul, matToHilbertOperator_apply,
    HilbertVec.applyMat_apply]
  exact map_smul (HilbertVec.ofVecL d) _ _

/-- Full uniqueness at the reference viscosity and the integral equation with slope load. -/
theorem comparisonFieldStationaryEquationStmt_holds :
    Interfaces.Compare.comparisonFieldStationaryEquationStmt := by
  intro d gamma cstar c1 P hP ν m h0 hb ψ hψ adjoint e _ h Btr σ a H
  let hd := (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
  obtain ⟨φ, L, heq, _, hL⟩ := comparison_bump_lipschitz hψ
  have hrange : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => heq ht ▸ hψ.2.1 t ht
  have hzero : ∀ t ≥ 1, φ t = 0 :=
    fun t ht => (heq (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  let κ := clippedUpperBlock P hP ν m h h0 hd φ
  have hclip : Btr = κ := clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd heq
  let sign : ℝ := if adjoint then -1 else 1
  have hs : |sign| = 1 := by cases adjoint <;> norm_num [sign]
  have horient ω : Interfaces.Compare.comparisonOrient adjoint (Btr ω 0) = sign • κ ω 0 := by
    rw [hclip, comparisonOrient_clippedUpperBlock]
  have ha : a = fun ω => σ • (1 : Mat d) + (sign * σ) • κ ω 0 := by
    funext ω
    change _ + σ • Interfaces.Compare.comparisonOrient adjoint (Btr ω 0) = _
    rw [horient, smul_smul, mul_comm σ]
  have hwidth : h0 < h := by
    have hh : 4 ≤ h := hb.2.2.2.2.1
    have hq : 4 * h0 ≤ h := hb.2.2.2.2.2.2
    omega
  let I := Set.Ioc (m + h0) (m + h)
  let G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma I, shellIndexSigma_le_borel I⟩
  have hκ := clippedUpperBlock_isStationarySkewField hP ν m h h0 hwidth hd
    hL.continuous hrange hzero (sign * σ)
  have hm := (clippedUpperBlock_measurable_upper hP ν m h h0 hd hL.continuous 0).const_smul (sign * σ)
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨F₀, hF₀, huniq, _, _⟩ := existsUnique_shell_stationary_gradient hP G
    (comparison_translate_measurable_shellIndex I) hκ hm σ hσ e
  have hunique : ∃! F, IsShellStationaryGradient P a e F :=
    ha.symm ▸ ⟨F₀, hF₀, huniq⟩
  refine ⟨hunique, ?_⟩
  let K := clippedUpperBlockOperator hP ν m h h0 hd hL.continuous hrange hzero
  let Q := comparisonCorrectorLoad K sign e
  have hQ : (⇑Q : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] H := by
    filter_upwards [ae_comparisonCorrectorLoad K sign e,
      ae_clippedUpperBlockOperator hP ν m h h0 hd hL.continuous hrange hzero] with ω h₁ h₂
    change Q ω = _ at h₁
    change K ω = _ at h₂
    change Q ω = HilbertVec.ofVec (matVecMul (Interfaces.Compare.comparisonOrient adjoint
      (Btr ω 0)) e)
    rw [h₁, h₂, horient, shellSkewOperator, matToHilbertOperator_apply,
      HilbertVec.applyMat_apply, smul_matVecMul]
    exact (map_smul (HilbertVec.ofVecL d) sign _).symm
  have hH := (Lp.memLp Q).ae_eq hQ
  have hto : hH.toLp H = Q := Lp.ext (hH.coeFn_toLp.trans hQ.symm)
  refine ⟨hH, fun F => ?_⟩
  rw [hto, hclip, comparisonStationarySolution_iff_signed hP ν m h h0 hd
    hL.continuous hrange hzero]
  let F₁ := comparisonCorrector hP ν m h h0 hd hL.continuous hrange hzero sign hs e
  have hF₁ : IsShellStationaryGradient P a e F₁ := by
    rw [ha]
    simpa only [mul_comm sign σ] using comparisonCorrector_isShellStationaryGradient
      hP ν m h h0 hd hL.continuous hrange hzero sign hs e
  have hsol := comparisonCorrector_spec hP ν m h h0 hd hL.continuous hrange hzero sign hs e
  obtain ⟨_, _, hsolUnique⟩ := existsUnique_comparisonCorrector hP ν m h h0 hd
    hL.continuous hrange hzero sign hs e
  obtain ⟨F₂, hF₂, huniq₂⟩ := hunique
  have hstationary : IsShellStationaryGradient P a e F ↔ F = F₁ :=
    ⟨fun hF => (huniq₂ F hF).trans (huniq₂ F₁ hF₁).symm, fun h => h ▸ hF₁⟩
  rw [hstationary]
  exact ⟨fun h => h ▸ hsol, fun hF => (hsolUnique F hF).trans (hsolUnique F₁ hsol).symm⟩

end SpontaneousStochasticity.Compare
