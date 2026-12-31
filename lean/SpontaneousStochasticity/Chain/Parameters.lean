module

public import SpontaneousStochasticity.Chain.Comparison
public import SpontaneousStochasticity.Localexit.GoodCube
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Localexit.OccupationBounds
import SpontaneousStochasticity.Localexit.WindowHit
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The stream event supplying the chain of good cubes -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MeasureTheory
open Localexit
open scoped ENNReal NNReal

/-- At each viscosity up to (D), there is a measurable event of probability
at least (exp(-(N+1))) on which every cube from (0) to (N) is good for
the same window and success probability. -/
theorem chainParameters (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (delta₁ delta₂ p₀ : ℝ),
      0 < delta₁ ∧ delta₁ < delta₂ ∧ p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ g.1)
          {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d gamma cstar P),
        let gr : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans g.2.2⟩
        let D := Real.sqrt (cstar / gamma)
        ∀ (nu : {v : ℝ // 0 < v}), nu.1 ≤ D →
          ∀ (e : Vec d), euclideanNorm e = 1 → ∀ T : ℝ≥0,
            2 * delta₂ + 8 * Real.sqrt d * delta₂ ≤ D * T →
            let N := ⌊D * (T : ℝ) / delta₂⌋₊
            ∃ (E : Set (ShellSequence d)) (hEr : E ⊆ OmegaReg d gamma),
              MeasurableSet E ∧ ENNReal.ofReal (Real.exp (-((N : ℝ) + 1))) ≤ P.toMeasure E ∧
              ∀ j : E, ∀ L : Vec d → PathLaw d, IsViscousPathFamily gr ⟨j.1, hEr j.2⟩ nu L →
                ∀ i ≤ N, IsGoodCube L D (chainCenter e i) e delta₁ delta₂ p₀ := by
  obtain ⟨Creg, hCreg, hComp⟩ := chainComparison d hd cstar hcstar
  obtain ⟨gO, a₀, eps, a₁, hgO, h32, ha₀, heps, ha₁, ha₁le, hOcc⟩ :=
    localexit_comparisonOccupation d cstar hcstar hd Creg hCreg
  obtain ⟨gC, hgC, _, hChain⟩ := hComp a₀ ha₀ eps heps
  let δ₁ := a₁ / 4
  let δ₂ := 1 / a₁
  let p₀ := a₁ / (2 * δ₂)
  have hδ₂ : 0 < δ₂ := one_div_pos.mpr ha₁
  have hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos ha₁ (by positivity), (div_lt_iff₀ (by positivity)).mpr ?_⟩
    rw [one_mul]
    have h : 2 ≤ δ₂ := (le_div_iff₀ ha₁).mpr (by linarith only [ha₁le])
    linarith only [ha₁le, h]
  have hδ : δ₁ < δ₂ := by
    change a₁ / 4 < 1 / a₁
    rw [lt_div_iff₀ ha₁]
    nlinarith only [ha₁le, ha₁, sq_nonneg a₁]
  let g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32} :=
    ⟨min gO gC, lt_min hgO hgC, (min_le_left _ _).trans h32⟩
  refine ⟨g, δ₁, δ₂, p₀, div_pos ha₁ (by norm_num), hδ, hp₀, ?_⟩
  intro gamma hg P hP gr D nu hnu e he T _ N
  let B := ⋂ i ∈ Finset.range (N + 1),
    localexitComparisonEvent hP nu Creg a₀ (chainCenter e i) eps
  have hB : MeasurableSet B := MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ : i ∈ Finset.range (N + 1) =>
      measurableSet_localexitComparisonEvent hP nu Creg a₀ (chainCenter e i) eps
  have hreg := Model.omegaReg_measurableSet (d := d) gamma
  have hfull := Model.omegaReg_measure_eq_one P hP
  have hae : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d gamma := (mem_ae_iff_prob_eq_one hreg).mpr hfull
  refine ⟨B ∩ OmegaReg d gamma, Set.inter_subset_right, hB.inter hreg, ?_, ?_⟩
  · rw [Set.inter_comm, Measure.measure_inter_eq_of_ae hae]
    simpa only [Nat.cast_add, Nat.cast_one] using
      hChain hg.1 (hg.2.trans (min_le_right _ _)) hP nu e he (N + 1)
  · intro j L hL i hi x hx ξ hξ
    have hξ' := goodCube_target_dist he hξ
    have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp j.2.1 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    let y := chainCenter e i
    obtain ⟨hmean, hocc⟩ := hOcc hP gr (hg.2.trans (min_le_left _ _))
      nu hnu ⟨j.1, j.2.2⟩ L hL y hmem
    let z := y + ξ
    let f := goodCubeBumpDatum y z
    have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg.1)
    exact localexit_windowHit hL hD ha₁ (goodCubeBall_subset_openCube y hx)
      (isClosed_goodCubeBall z) f
      (fun t => (goodCubeBumpDatum_apply y z t).symm ▸ goodCubeBump_nonneg z t.1)
      (fun t => (goodCubeBumpDatum_apply y z t).symm ▸ goodCubeBump_le_one z t.1)
      (fun t ht => (goodCubeBumpDatum_apply y z t).trans (goodCubeBump_eq_zero z t.1 ht))
      hmean (hocc ξ hξ' x hx)

end SpontaneousStochasticity.Chain
