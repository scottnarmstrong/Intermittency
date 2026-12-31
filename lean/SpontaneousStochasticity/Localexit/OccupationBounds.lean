module

public import SpontaneousStochasticity.Localexit.OccupationComparison
public import SpontaneousStochasticity.Localexit.PoissonBarriers
public import SpontaneousStochasticity.Localexit.Diffusivity
import SpontaneousStochasticity.Localexit.RegularOccupation
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # Mean exit and target occupation on the comparison event -/

public section

namespace SpontaneousStochasticity.Localexit

open Homogenization MeasureTheory MarkovProcess
open SpontaneousStochasticity.Viscous DivergenceFormProcess.Form
open scoped ENNReal BoundedContinuousFunction

variable {d : ℕ}

private theorem localexit_central_mem_targetBall {y ξ x : Vec d}
    (hξ : euclideanNorm ξ ≤ 1 / 8) (hx : x ∈ goodCubeBall y) :
    x ∈ euclideanBall (y + ξ) (1 / 4) := by
  have he : euclideanDist y (y + ξ) = euclideanNorm ξ := by
    unfold euclideanDist
    rw [show y - (y + ξ) = -ξ by abel, euclideanNorm_neg]
  have htri : euclideanDist x (y + ξ) ≤ euclideanDist x y + euclideanNorm ξ := by
    rw [← he]
    simp only [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
    exact dist_triangle _ _ _
  have hx' : euclideanDist x (y + ξ) < 1 / 4 :=
    htri.trans_lt (lt_of_le_of_lt (add_le_add hx hξ) (by norm_num))
  change euclideanSqDist x (y + ξ) < (1 / 4 : ℝ) ^ 2
  rw [euclideanSqDist_eq_euclideanDist_sq]
  exact pow_lt_pow_left₀ hx' (euclideanNorm_nonneg _) (by norm_num)

private theorem localexit_extend_eqOn {y : Vec d} (f : openCube y 1 →ᵇ ℝ) {F : Vec d → ℝ}
    (h : ∀ x : openCube y 1, F x.1 = f x) :
    F =ᵐ[volume.restrict (openCube y 1)] extendCubeDatum (openCube y 1) f :=
  ae_restrict_of_forall_mem (viscousCube_domain y 1).isOpen.measurableSet fun x hx => by
    rw [extendCubeDatum_apply, dite_eq_left hx]
    exact h ⟨x, hx⟩

private theorem localexit_one_occupation_eq_exit [NeZero d] {gamma : ℝ}
    {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32} {j : OmegaReg d gamma}
    {nu : {v : ℝ // 0 < v}} {L : Vec d → PathLaw d} (hd : 2 ≤ d)
    (hL : IsViscousPathFamily hg j nu L) {y x : Vec d} (hx : x ∈ openCube y 1) :
    (∫ path, cubeOccupation (openCube y 1) 0 (BoundedContinuousFunction.const _ 1) path
      ∂(L x).toMeasure) =
      ∫ path, (ContinuousPath.exitTime (openCube y 1) path).toReal ∂(L x).toMeasure :=
  (viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL y zero_lt_one 0 le_rfl _ hx).symm.trans
    (viscous_mean_exit_eq_cubeRep hd hL y zero_lt_one hx)

/-- The two inequalities in the good-cube occupation display, uniform in the
unit cube, the starting point and the two target shifts. -/
theorem localexit_comparisonOccupation (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (hd : 2 ≤ d) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma₀ a₀ eps a₁ : ℝ, 0 < gamma₀ ∧ gamma₀ ≤ 1 / 32 ∧ 0 < a₀ ∧
      eps ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ 0 < a₁ ∧ a₁ ≤ 1 / 2 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P),
        ∀ (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32), gamma ≤ gamma₀ →
        ∀ (nu : {v : ℝ // 0 < v}), let D := Real.sqrt (cstar / gamma)
        nu.1 ≤ D →
        ∀ (j : OmegaReg d gamma) (L : Vec d → PathLaw d), IsViscousPathFamily hg j nu L →
          ∀ y : Vec d, j.1 ∈ localexitComparisonEvent hP nu Creg a₀ y eps →
            (∀ x ∈ openCube y 1,
              (∫ path, (ContinuousPath.exitTime (openCube y 1) path).toReal ∂(L x).toMeasure) ≤
                1 / (2 * D)) ∧
            ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 / 8 →
              ∀ x ∈ goodCubeBall y,
                a₁ / D ≤ ∫ path, cubeOccupation (openCube y 1) 0
                  (goodCubeBumpDatum y (y + ξ)) path ∂(L x).toMeasure := by
  obtain ⟨g₀, a₀, C, hg₀, ha₀, hC, hcomp⟩ :=
    localexit_regular_occupationComparison d cstar hcstar hd Creg hCreg
  obtain ⟨g₁, hg₁, h32, hsig⟩ := localexit_effectiveDiffusivity_bounds d cstar hcstar
  obtain ⟨c, hc, hbarrier⟩ := localexit_poisson_bump_ge d hd
  let cw := min c 1
  let eps := min (1 / 4) (min cw (1 / 8) / C)
  have hcw : 0 < cw := lt_min hc zero_lt_one
  have heps : eps ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (div_pos (lt_min hcw (by norm_num)) hC), min_le_left _ _⟩
  have herr : C * eps ≤ min cw (1 / 8) := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact min_le_right _ _
  refine ⟨min g₀ g₁, a₀, eps, cw / 2, lt_min hg₀ hg₁, (min_le_right _ _).trans h32,
    ha₀, heps, half_pos hcw, div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num), ?_⟩
  intro gamma P hP hg hgamma nu D hnu j L hL y hevent
  let Q := openCube y 1
  let s := (effectiveDiffusivity P hP 0 nu : ℝ)
  let : NeZero d := ⟨by omega⟩
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg.1)
  have hs : 0 < s := (effectiveDiffusivity P hP 0 nu).2
  have hsBounds := hsig hg.1 (hgamma.trans (min_le_right _ _)) hP nu hnu
  have hcompare := hcomp hP hg (hgamma.trans (min_le_left _ _)) nu eps heps j L hL y hevent
  constructor
  · let f : Q →ᵇ ℝ := BoundedContinuousFunction.const Q 1
    have hf : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr (by simp [f])
    obtain ⟨w, wRep, hCw, hwEq, hw, hpoint⟩ := hcompare f hf
    have hw1 := hw.congr_datum (localexit_extend_eqOn f (F := fun _ => 1) (fun _ => rfl))
    have hbound := localexit_poisson_one_le hd w hw1 hCw.continuousOn hwEq
    intro x hx
    have hp := hpoint x hx
    rw [localexit_one_occupation_eq_exit hd hL hx] at hp
    have haux : s *
        (∫ path, (ContinuousPath.exitTime Q path).toReal ∂(L x).toMeasure) ≤ 1 / 4 := by
      linarith only [(abs_le.mp hp).2, hbound x hx, herr.trans (min_le_right _ _)]
    calc
      _ ≤ (1 / 4) / s := (le_div_iff₀ hs).mpr (by rwa [mul_comm])
      _ ≤ (1 / 4) / (D / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos hD) hsBounds.1
      _ = _ := by ring
  · intro ξ hξ x hx
    let f := goodCubeBumpDatum y (y + ξ)
    have hf : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun t => by
      rw [show f t = goodCubeBump (y + ξ) t.1 from goodCubeBumpDatum_apply _ _ _,
        Real.norm_eq_abs, abs_of_nonneg (goodCubeBump_nonneg _ _)]
      exact goodCubeBump_le_one _ _
    obtain ⟨w, wRep, hCw, hwEq, hw, hpoint⟩ := hcompare f hf
    have hwb := hw.congr_datum
      (localexit_extend_eqOn f (fun t => (goodCubeBumpDatum_apply y (y + ξ) t).symm))
    have hbound := hbarrier y ξ hξ w hwb wRep hCw.continuousOn hwEq x
      (localexit_central_mem_targetBall hξ hx)
    have hp := hpoint x (goodCubeBall_subset_openCube y hx)
    have haux : cw ≤ s * (∫ path, cubeOccupation Q 0 f path ∂(L x).toMeasure) := by
      have hh : cw ≤ c := min_le_left _ _
      linarith only [hbound, (abs_le.mp hp).1, herr.trans (min_le_left _ _), hh]
    calc
      _ = cw / (2 * D) := by ring
      _ ≤ cw / s := div_le_div_of_nonneg_left hcw.le hs hsBounds.2
      _ ≤ _ := (div_le_iff₀ hs).mpr (by rwa [mul_comm])

end SpontaneousStochasticity.Localexit
