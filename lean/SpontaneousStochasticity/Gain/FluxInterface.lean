module

public import SpontaneousStochasticity.Gain.FluxEnergy
import SpontaneousStochasticity.Gain.FluxScalarization

/-! # Mean-flux and energy clauses for the comparison field -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Filter Interfaces
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

private theorem comparison_flux_inner_skew
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    (x y : ComparisonL2 P) :
    let M := comparisonMultiplication (P := P) hB hρ hbound
    ⟪x, M y⟫_ℝ = -⟪M x, y⟫_ℝ := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  change ⟪x, M y⟫_ℝ = -⟪M x, y⟫_ℝ
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [comparisonBoundedMultiplier_ae hB hρ hbound x,
    comparisonBoundedMultiplier_ae hB hρ hbound y] with ω hx hy
  change ⟪x ω, M y ω⟫_ℝ = -⟪M x ω, y ω⟫_ℝ
  rw [hx, hy, comparison_matrix_skew hskew, neg_neg]

private theorem comparison_exchange_flux_inner
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    (s σ : ℝ) (e : Vec d) (F Fstar : ComparisonL2 P)
    (hF : F ∈ comparisonPot P) (hFstar : Fstar ∈ comparisonPot P)
    (hJ : (comparisonPot P).orthogonalProjectionOnto
      (s • (comparisonLoading P e + F) +
        σ • comparisonMultiplication hB hρ hbound (comparisonLoading P e + F)) = 0)
    (hJstar : (comparisonPot P).orthogonalProjectionOnto
      (s • (comparisonLoading P e + Fstar) +
        (-σ) • comparisonMultiplication hB hρ hbound (comparisonLoading P e + Fstar)) = 0) :
    Gain.clippedEffectiveDiffusivity P σ B e s F =
      Gain.clippedEffectiveDiffusivity P (-σ) B e s Fstar := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let c := comparisonLoading P e
  let G := c + F
  let Gstar := c + Fstar
  let J := s • G + σ • M G
  let Jstar := s • Gstar + (-σ) • M Gstar
  have he (K U : ComparisonL2 P) (hK : (comparisonPot P).orthogonalProjectionOnto K = 0)
      (hU : U ∈ comparisonPot P) : ⟪U, K⟫_ℝ = 0 := by
    let V : comparisonPot P := ⟨U, hU⟩
    rw [← (comparisonPot P).inner_orthogonalProjectionOnto_eq_of_mem_left V, hK, inner_zero_right]
  calc
    _ = ⟪c, J⟫_ℝ := comparison_meanFlux_scalar_inner hB hρ hbound s σ e F
    _ = ⟪Gstar, J⟫_ℝ := by
      change _ = ⟪c + Fstar, J⟫_ℝ
      rw [inner_add_left, he J Fstar hJ hFstar, add_zero]
    _ = ⟪G, Jstar⟫_ℝ := by
      rw [real_inner_comm Jstar G]
      change ⟪Gstar, s • G + σ • M G⟫_ℝ = ⟪s • Gstar + (-σ) • M Gstar, G⟫_ℝ
      rw [inner_add_left (s • Gstar) ((-σ) • M Gstar) G,
        inner_add_right Gstar (s • G) (σ • M G)]
      simp only [real_inner_smul_left, real_inner_smul_right]
      have h := comparison_flux_inner_skew hB hρ hbound hskew Gstar G
      change ⟪Gstar, M G⟫_ℝ = -⟪M Gstar, G⟫_ℝ at h
      rw [h]
      ring
    _ = ⟪c, Jstar⟫_ℝ := by
      change ⟪c + F, Jstar⟫_ℝ = _
      rw [inner_add_left, he Jstar F hJstar hF, add_zero]
    _ = _ := (comparison_meanFlux_scalar_inner hB hρ hbound s (-σ) e Fstar).symm

private theorem comparison_transpose_gradient_iff {s σ : ℝ} {e : Vec d} {F : ComparisonL2 P}
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x) :
    Grad.IsShellStationaryGradient P (fun ω => (s • (1 : Mat d) + σ • B ω 0).transpose) e F ↔
      Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + (-σ) • B ω 0) e F := by
  have ht : (fun ω => (s • (1 : Mat d) + σ • B ω 0).transpose) =
      fun ω => s • (1 : Mat d) + (-σ) • B ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul,
      hskew, smul_neg, neg_smul]
  rw [ht]

theorem comparison_adjoint_scalar_eq (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    (s σ : ℝ) (e : Vec d) (F Fstar : ComparisonL2 P)
    (hF : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F)
    (hFstar : Grad.IsShellStationaryGradient P
      (fun ω => (s • (1 : Mat d) + σ • B ω 0).transpose) e Fstar) :
    Gain.clippedEffectiveDiffusivity P σ B e s F =
      ⟪HilbertVec.ofVec e, Grad.shellStationaryMeanFlux P s
        (fun ω x => σ • (B ω x).transpose) e Fstar⟫_ℝ := by
  have hFstar' := (comparison_transpose_gradient_iff hskew).mp hFstar
  obtain ⟨hp, hJ⟩ := (comparison_gradient_iff_zero_projection hP hB hρ hbound s σ e F).mp hF
  obtain ⟨hpstar, hJstar⟩ :=
    (comparison_gradient_iff_zero_projection hP hB hρ hbound s (-σ) e Fstar).mp hFstar'
  rw [comparison_exchange_flux_inner hB hρ hbound hskew s σ e F Fstar hp hpstar hJ hJstar]
  have he : (fun ω x => σ • (B ω x).transpose) = fun ω x => (-σ) • B ω x := by
    funext ω x
    rw [hskew, smul_neg, neg_smul]
  rw [he]
  rfl

private theorem comparison_transpose_operator
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x) :
    Grad.shellSkewOperator (fun ω x => (B ω x).transpose) = -Grad.shellSkewOperator B := by
  funext ω
  change matToHilbertOperator d (B ω 0).transpose = -(matToHilbertOperator d (B ω 0))
  rw [hskew, map_neg]

/-- The two comparison mean fluxes have the same scalar coefficient and that
coefficient equals the forward gradient energy. Hypothesis: the statement of `p.comparison.field`
(properties). -/
theorem comparisonGainFluxEnergyStmt_cond (h_properties : Compare.comparisonFieldPropertiesStmt) :
    Gain.comparisonGainFluxEnergyStmt := by
  intro d gamma cstar c1 P hP ν m h0 hblock ψ hψ
  dsimp only
  intro s hs e he F Fstar hF hFstar
  let hd := (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension
  let h := Blocks.blockWidth c1 gamma
  let B := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
  let Bstar := fun ω x => (B ω x).transpose
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let S := Gain.clippedEffectiveDiffusivity P σ B e s F
  obtain ⟨hB, hskew, hnorm, hρ, _⟩ :=
    comparison_clipped_operator_data_cond h_properties P hP ν m h0 hblock hd hψ
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have ht := comparison_transpose_operator hskew
  have hBstar : StronglyMeasurable (Grad.shellSkewOperator Bstar) := ht.symm ▸ hB.neg
  have hnstar (ω : ShellSequence d) : ‖Grad.shellSkewOperator Bstar ω‖ ≤ Compare.comparisonRadius hd := by
    change ‖Grad.shellSkewOperator (fun ω x => (B ω x).transpose) ω‖ ≤ _
    rw [ht, Pi.neg_apply, norm_neg]
    exact hnorm ω
  have hskewstar (ω : ShellSequence d) (x : Vec d) :
      (Bstar ω x).transpose = -Bstar ω x := by
    change (B ω x).transpose.transpose = -(B ω x).transpose
    rw [Matrix.transpose_transpose, hskew, neg_neg]
  have hrot (R : Mat d) (hR : IsSignedPermutationMatrix R) (ω : ShellSequence d) :
      B (comparisonRotateSample R hR ω) 0 = R.transpose * B ω 0 * R := by
    have hh := comparison_clipped_rotate P hP ν m h h0 hd ψ R hR ω 0
    simpa only [matVecMul_zero] using hh
  have hrotstar (R : Mat d) (hR : IsSignedPermutationMatrix R) (ω : ShellSequence d) :
      Bstar (comparisonRotateSample R hR ω) 0 = R.transpose * Bstar ω 0 * R := by
    change (B (comparisonRotateSample R hR ω) 0).transpose = _
    rw [hrot R hR, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hFstar' : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • Bstar ω 0)
      e Fstar := by
    have hcoeff : (fun ω => (Compare.comparisonCoefficient s σ B ω 0).transpose) =
        fun ω => s • (1 : Mat d) + σ • Bstar ω 0 := by
      funext ω
      rw [Compare.comparisonCoefficient, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_smul]
    exact hcoeff ▸ hFstar
  obtain ⟨a, ha⟩ :=
    comparison_stationary_flux_scalar hP hB hρ hnorm hskew hrot hs hσ
  obtain ⟨a', ha'⟩ :=
    comparison_stationary_flux_scalar hP hBstar hρ hnstar hskewstar hrotstar hs hσ
  have hflux := ha e F hF
  have hfluxstar := ha' e Fstar hFstar'
  have hone (b : ℝ) : ⟪HilbertVec.ofVec e, b • HilbertVec.ofVec e⟫_ℝ = b := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hv : S = a := by
    change ⟪HilbertVec.ofVec e, Grad.shellStationaryMeanFlux P s (fun ω x => σ • B ω x) e F⟫_ℝ = _
    rw [hflux, hone]
  have hv' : S = a' := by
    change Gain.clippedEffectiveDiffusivity P σ B e s F = _
    rw [comparison_adjoint_scalar_eq hP hB hρ hnorm hskew s σ e F Fstar hF hFstar]
    change ⟪HilbertVec.ofVec e, Grad.shellStationaryMeanFlux P s
      (fun ω x => σ • Bstar ω x) e Fstar⟫_ℝ = _
    rw [hfluxstar, hone]
  exact ⟨hflux.trans (congrArg (fun q : ℝ => q • HilbertVec.ofVec e) hv.symm),
    hfluxstar.trans (congrArg (fun q : ℝ => q • HilbertVec.ofVec e) hv'.symm),
    comparison_flux_energy hP hB hρ hnorm hskew hs hσ e he F hF⟩

end SpontaneousStochasticity.Gain
