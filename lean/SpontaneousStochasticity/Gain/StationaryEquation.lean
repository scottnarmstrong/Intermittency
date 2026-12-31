module

public import SpontaneousStochasticity.Gain.PotentialOperator
public import SpontaneousStochasticity.Grad.SkewFieldFlux
import SpontaneousStochasticity.Gain.Resolvent

/-! # Stationary comparison gradients on the potential Hilbert space -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Ring

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- The bounded probability-space multiplication by the skew coefficient at zero. -/
noncomputable abbrev comparisonMultiplication
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ) :
    ComparisonL2 P →L[ℝ] ComparisonL2 P :=
  comparisonBoundedMultiplier hB hρ hbound

/-- The probability-space constant corresponding to a loading vector. -/
noncomputable abbrev comparisonLoading (P : ProbabilityMeasure (ShellSequence d)) (e : Vec d) :
    ComparisonL2 P :=
  Lp.const 2 P.toMeasure (HilbertVec.ofVec e)

/-- The forcing is the projection of pointwise multiplication of the loading. -/
@[expose] noncomputable def comparisonForcing
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) (e : Vec d) : comparisonPot P :=
  (comparisonPot P).orthogonalProjectionOnto (M (comparisonLoading P e))

/-- The matrix transpose is the adjoint under the Hilbert-vector inner product. -/
theorem comparison_matrix_inner_transpose (A : Mat d) (x y : HilbertVec d) :
    ⟪matToHilbertOperator d A x, y⟫_ℝ = ⟪x, matToHilbertOperator d A.transpose y⟫_ℝ := by
  simp only [matToHilbertOperator_apply, HilbertVec.applyMat_apply,
    HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  exact (vecDot_matVecMul_transpose x.toVec y.toVec A).symm

/-- A pointwise Frobenius bound controls multiplication in the Hilbert space. -/
theorem comparison_matrix_operator_bound (hbound : ∀ ω x, matrixFrobeniusNorm (B ω x) ≤ ρ) :
    ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ := fun ω =>
  (Grad.norm_shellSkewOperator_eq_matrixOperatorNorm B ω).le.trans
    ((matrixOperatorNorm_le_matrixFrobeniusNorm (B ω 0)).trans (hbound ω 0))

/-- A pointwise skew matrix gives a skew operator in the Hilbert space. -/
theorem comparison_matrix_skew (hskew : ∀ ω x, (B ω x).transpose = -B ω x) :
    ∀ ω x y, ⟪Grad.shellSkewOperator B ω x, y⟫_ℝ = -⟪x, Grad.shellSkewOperator B ω y⟫_ℝ := by
  intro ω x y
  rw [Grad.shellSkewOperator, comparison_matrix_inner_transpose, hskew,
    map_neg, neg_apply, inner_neg_right]

/-- The (L^2) expression for the stationary skew flux agrees with the
pointwise flux almost everywhere. -/
theorem comparison_flux_ae
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    let G := comparisonLoading P e + F
    ((s • G + σ • M G : ComparisonL2 P) : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      Grad.shellSkewFlux s (fun ω x => σ • B ω x) (fun ω => HilbertVec.ofVec e + F ω) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let G := comparisonLoading P e + F
  filter_upwards [Lp.coeFn_add (s • G) (σ • M G), Lp.coeFn_smul s G,
    Lp.coeFn_smul σ (M G), comparisonBoundedMultiplier_ae hB hρ hbound G,
    Lp.coeFn_add (comparisonLoading P e) F,
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  change (↑(s • G + σ • M G) : ShellSequence d → HilbertVec d) ω = _
  rw [h₁]
  have hG : G ω = HilbertVec.ofVec e + F ω := by simpa only [Pi.add_apply, h₆,
    Function.const_apply] using h₅
  simp only [Pi.add_apply, Pi.smul_apply, h₂, h₃, show M G ω = _ from h₄, hG,
    Grad.shellSkewFlux, Grad.shellSkewOperator, map_smul, smul_apply]

private theorem comparison_flux_test_eq
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P)
    (g : ShellSequence d → ℝ) (ψ : Vec d → ℝ) :
    let M := comparisonMultiplication hB hρ hbound
    let G := comparisonLoading P e + F
    let J := s • G + σ • M G
    (∫ ω, vecDot (matVecMul (s • (1 : Mat d) + σ • B ω 0)
      (e + (F ω).toVec)) (Grad.shellSmoothedGradient g ψ ω).toVec ∂P.toMeasure) =
    ∫ ω, ⟪J ω, Grad.shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure := by
  apply integral_congr_ae
  filter_upwards [comparison_flux_ae hB hρ hbound s σ e F] with ω hω
  rw [hω, HilbertVec.inner_def, Grad.shellSkewFlux_toVec]
  rfl

/-- The projection of the gradient flux is the projected equation residual. -/
theorem comparison_projection_flux (hP : ShellLaw d gamma cstar P)
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) (s σ : ℝ) (e : Vec d) (U : comparisonPot P) :
    let G := comparisonLoading P e + (U : ComparisonL2 P)
    (comparisonPot P).orthogonalProjectionOnto (s • G + σ • M G) =
      (s • U + σ • comparisonCompression M U) + σ • comparisonForcing M e := by
  let R := (comparisonPot P).orthogonalProjectionOnto
  have hc : R (comparisonLoading P e) = 0 := comparison_projection_const hP _
  have hu : R U = U := (comparisonPot P).orthogonalProjectionOnto_mem_subspace_eq_self U
  change R (s • (comparisonLoading P e + (U : ComparisonL2 P)) +
    σ • M (comparisonLoading P e + (U : ComparisonL2 P))) = _
  rw [map_add, map_smul, map_smul, map_add, map_add, map_add, hc, zero_add, hu]
  change s • U + σ • (comparisonForcing M e + comparisonCompression M U) = _
  rw [smul_add, add_comm (σ • comparisonForcing M e), ← add_assoc]

/-- At every viscosity, the source bounded-test condition is exactly the
projected equation for the potential correction. -/
theorem comparison_stationary_equation
    (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (s σ : ℝ) (e : Vec d) (F : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F ↔
      ∃ U : comparisonPot P, (U : ComparisonL2 P) = F ∧
        s • U + σ • comparisonCompression M U = -(σ • comparisonForcing M e) := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let G := comparisonLoading P e + F
  let J := s • G + σ • M G
  let R := (comparisonPot P).orthogonalProjectionOnto
  have he (U : comparisonPot P) (hU : (U : ComparisonL2 P) = F) :
      R J = 0 ↔ s • U + σ • comparisonCompression M U = -(σ • comparisonForcing M e) := by
    have hh := comparison_projection_flux hP M s σ e U
    change R (s • (comparisonLoading P e + (U : ComparisonL2 P)) +
      σ • M (comparisonLoading P e + (U : ComparisonL2 P))) = _ at hh
    rw [hU] at hh
    change R J = _ at hh
    rw [hh, add_eq_zero_iff_eq_neg]
  have hw := comparison_flux_test_eq hB hρ hbound s σ e F
  change (F ∈ comparisonPot P ∧ _) ↔ _
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨⟨F, hF⟩, rfl, (he _ rfl).mp ((comparison_projection_eq_zero_iff_tests J).mpr ?_)⟩
    intro g hg hB' ψ hψ hc
    exact (hw g ψ).symm.trans (h g hg hB' ψ hψ hc)
  · rintro ⟨U, rfl, hU⟩
    refine ⟨U.property, fun g hg hB' ψ hψ hc => (hw g ψ).trans ?_⟩
    exact (comparison_projection_eq_zero_iff_tests J).mp ((he U rfl).mpr hU) g hg hB' ψ hψ hc

end SpontaneousStochasticity.Gain
