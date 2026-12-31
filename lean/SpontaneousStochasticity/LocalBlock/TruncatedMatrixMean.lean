module

public import SpontaneousStochasticity.LocalBlock.MatrixMeanNorm
public import SpontaneousStochasticity.LocalBlock.ChildGood
import SpontaneousStochasticity.LocalBlock.OmittedCellEntry
import SpontaneousStochasticity.LocalBlock.ChildFailure
import SpontaneousStochasticity.Pairing.Moments

/-! # The truncated matrix mean contains the full viscosity sensitivity -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Interfaces.Dirmean Interfaces.Common Interfaces.Contract Pairing
open scoped ENNReal

/-- The good-child indicator preserves the sensitivity term and adds
the exceptional probability to the (3/8) power to the matrix mean
error. The estimate uses integrable full-carrier entries. -/
theorem localBlock_truncatedMatrixMean (d : ℕ) (hd : 2 ≤ d) (cstar Creg Cψ : ℝ)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ α A C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < α ∧ 0 < A ∧ 0 < C ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m k : ℤ) (_hk : dirichletCellMinScale d ≤ k)
      (hk₂ : 2 ≤ k) (δ : ℝ),
      ∀ ψ : Vec d → ℝ, ∀ hψ : isDirichletCellBump (m + k) Cψ ψ,
      let σ := effectiveDiffusivity P hP m ν
      let F := localBlock_cellMatrix m k ν σ Cψ ψ hψ
      let G := localBlock_childGood hP ν Creg δ 40 m k hk₂ 0
      let B : Mat d := fun i j => ∫ ω, G.indicator F ω i j ∂P.toMeasure
      matrixOperatorNorm B ≤ (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν +
        (A * (3 : ℝ) ^ (-α * (k : ℝ)) + C * (P.toMeasure.real Gᶜ) ^ (3 / 8 : ℝ)) *
          (localPairingFourthMoment hP Creg m ν).toReal := by
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨α, A, gM, hα, _, hA, hgM, hgM₁, hβM, HM⟩ :=
    localBlock_cellMatrix_mean d cstar Cψ hd hcs hCψ Creg hreg
  obtain ⟨gO, C, hgO, _, hC, HO⟩ := localBlock_omittedCellEntry_le d hd cstar Creg hcs hreg
  refine ⟨min gM gO, α, d * A, d * C * Cψ, lt_min hgM hgO, (min_le_left _ _).trans hgM₁,
    hα, by positivity, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m k hk hk₂ δ ψ hψ σ F G B
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact zero_le_one.trans h
  have hβ : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hsmall.trans (min_le_left _ _))) hCreg).trans hβM
  have hβ₀ : 0 ≤ Creg * Real.sqrt γ := mul_nonneg hCreg (Real.sqrt_nonneg _)
  have hG := Shell.restrictionSigma_le_ambient _ _ _
    (localBlock_childGood_measurable hP ν Creg δ 40 hCreg (hβ.trans_lt (by norm_num)) m k hk₂ 0)
  let S := fun v : ℝ => if hv : 0 < v then (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
  let t := (3 : ℝ) ^ (-(d : ℤ)) * (ν.1 * derivWithin S (Set.Ioi 0) ν.1 / σ.1)
  let ρ := localPairingFourthMoment hP Creg m ν
  let p := (P.toMeasure.real Gᶜ) ^ (3 / 8 : ℝ)
  let Q := A * (3 : ℝ) ^ (-α * (k : ℝ)) * ρ.toReal
  let E := C * Cψ * ρ.toReal * p
  have hρ : ρ < ⊤ := localPairingFourthMoment_lt_top hP Creg hβ₀ (hβ.trans_lt (by norm_num)) m ν
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hbound (i j : Fin d) : |B i j - scalarMatrix t i j| ≤ Q + E := by
    obtain ⟨hF, hErr⟩ := HM hγ (hsmall.trans (min_le_left _ _)) hP ν m k hk ψ hψ i j
    let f := fun ω => F ω i j
    have hF' : Integrable f P.toMeasure := hF
    have hO := HO hγ (hsmall.trans (min_le_right _ _)) hP ν m k hk Cψ ψ hψ i j hF' Gᶜ hG.compl
    have hPfin : P.toMeasure Gᶜ < ⊤ := measure_lt_top _ _
    have hO' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hρ.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hPfin.ne).ne) hO
    have hO'' : |∫ ω, Gᶜ.indicator f ω ∂P.toMeasure| ≤ E := by
      rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), max_eq_left hCψ.le, ← ENNReal.toReal_rpow] at hO'
    have hsum : (∫ ω, G.indicator f ω ∂P.toMeasure) +
        (∫ ω, Gᶜ.indicator f ω ∂P.toMeasure) = ∫ ω, f ω ∂P.toMeasure := by
      rw [← integral_add (hF'.indicator hG) (hF'.indicator hG.compl)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (Set.indicator_self_add_compl_apply G f)
    have hGf (ω : ShellSequence d) : G.indicator F ω i j = G.indicator f ω := by
      by_cases h : ω ∈ G <;> simp [h, f]
    have hs : scalarMatrix t i j = (3 : ℝ) ^ (-(d : ℤ)) * vecDot (basisVec i) (basisVec j) *
        (ν.1 * derivWithin S (Set.Ioi 0) ν.1 / σ.1) := by
      rw [vecDot_basisVec_left, basisVec_apply, scalarMatrix, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst j
        simp [t]
      · simp [hij, Matrix.one_apply_ne hij]
    have hErr' : |(∫ ω, f ω ∂P.toMeasure) - scalarMatrix t i j| ≤ Q := by
      rw [hs]
      exact hErr
    have he : B i j - scalarMatrix t i j =
        (((∫ ω, f ω ∂P.toMeasure) - scalarMatrix t i j) - ∫ ω, Gᶜ.indicator f ω ∂P.toMeasure) := by
      dsimp only [B]
      simp_rw [hGf]
      linarith only [hsum]
    rw [he]
    exact (abs_sub _ _).trans (add_le_add hErr' hO'')
  have hh := localBlock_matrixOperatorNorm_le_scalar_add B t (Q + E) (add_nonneg hQ hE) hbound
  have ht : |t| = (3 : ℝ) ^ (-(d : ℤ)) * cutoffSensitivity P hP m ν := by
    dsimp only [t, cutoffSensitivity, S]
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (-(d : ℤ))),
      abs_of_nonneg ν.2.le, abs_of_nonneg σ.2.le]
  rw [ht] at hh
  exact hh.trans_eq (by dsimp only [Q, E, p]; ring)

end SpontaneousStochasticity.LocalBlock
