module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.Diff.AdjointEllipticity
import SpontaneousStochasticity.Reinsert.Diff.FluxBound
import SpontaneousStochasticity.Reinsert.Diff.LoadFiniteness
import SpontaneousStochasticity.Reinsert.Diff.Probability
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # Integrating the localized spatial flux estimate -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Grad Blocks
open Interfaces Interfaces.Blocksetup Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_flux_energy_congr {d : ℕ} {U : Set (Vec d)} (ν σ : ℝ)
    {G H : Vec d → Vec d} (h : G =ᵐ[volume.restrict U] H) :
    Energy.blockNormalizedEnergy ν σ U G = Energy.blockNormalizedEnergy ν σ U H := by
  have he := integral_congr_ae (h.mono fun x hx =>
    congrArg (fun v => ‖HilbertVec.ofVec v‖ ^ 2) hx)
  unfold Energy.blockNormalizedEnergy normalizedL2On volumeAverage
  rw [he]

/-- Integrating the duality estimate costs the third moments of the
load factor, the energy and the square root of the lower ellipticity. -/
theorem exists_reinsertion_localized_average_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ 2 ζ) (hζc : HasCompactSupport ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ}
      (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P)
      (ν σ : {v : ℝ // 0 < v}) (m h₀ : ℤ) (β : ℝ), 0 ≤ β → β ≤ 1 / 4 →
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
      let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
      let χ := fun (x : Vec d) => (1 / 2 : ℝ) * ζ (((3 : ℝ) ^ m)⁻¹ • x)
      ∀ (κ : ShellSequence d → C(Vec d, Mat d)) (hk : ∀ ω x, (κ ω x).transpose = -κ ω x)
        (e : Vec d) (Ft : ShellGradientL2 P)
        (w v : ShellSequence d → H1Function U),
      (∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e Ft ω (v ω) ∧
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + -κ ω x) U (v ω) 0) →
      ∀ (δ : OmegaReg d γ → H1Function V) (G : OmegaReg d γ → Vec d → Vec d),
      (∀ ω : OmegaReg d γ, (w ω.1).toFun = (δ ω).toFun) →
      let T (ω : ShellSequence d) : CoeffField d := finiteShellIncrement ω m (m + h₀)
      let L (ω : OmegaReg d γ) :=
        (ENNReal.ofReal σ.1⁻¹ * ENNReal.ofReal (skewSupNorm U (T ω.1)) + forcingHolderGauge m σ U (T ω.1)) *
          Pairing.holderPairNorm m β σ V (δ ω).toFun (G ω)
      let A (ω : ShellSequence d) :=
        σ.1 * (lambdaSq (originCube d m) (1 / 4) (.finite 2)
          (blockCenteredCoeffFamily ν 0 (κ ω) (hk ω) true))⁻¹
      let E (ω : ShellSequence d) := Energy.blockNormalizedEnergy ν σ U
        (Energy.blockGradientRealization e Ft ω)
      MemLp L 3 μ → MemLp A 3 P.toMeasure → MemLp E 64 P.toMeasure →
      let f (ω : ShellSequence d) := volumeAverage U (fun x => vecDot
        (((w ω) x - volumeAverage U (w ω).toFun) •
          (χ x • blockColumnDivergence (T ω) x +
            matVecMul (T ω x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)))) ((v ω).grad x))
      ENNReal.ofReal |∫ ω, f ω ∂P.toMeasure| ≤ ENNReal.ofReal (C * σ.1) *
        eLpNorm L 3 μ * (1 + eLpNorm A 3 P.toMeasure) * eLpNorm E 64 P.toMeasure := by
  obtain ⟨C, hC, HC⟩ := exists_reinsertion_cutoff_flux_bound d hd ζ hζ hζc
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP ν σ m h₀ β hβ hβ₁ U V μ χ κ hk e Ft w v hv δ G hw T L A E hL hA hE f
  have hdom := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  let : IsFiniteMeasure (volume.restrict V) :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (m + 1))).isFiniteMeasure_restrict_volume
  have hUV : U ⊆ V := Dirmean.dirichlet_openCube_mono 0 (by omega)
  have hπ : MeasurePreserving (Subtype.val : OmegaReg d γ → ShellSequence d) μ P.toMeasure :=
    reinsertion_regular_orientation_preserving P hP false
  let A' (ω : OmegaReg d γ) := ENNReal.ofReal (Real.sqrt (A ω.1))
  let E' (ω : OmegaReg d γ) := ENNReal.ofReal (E ω.1)
  obtain ⟨hAp, hAn⟩ := reinsertion_sqrt_moment_three hA
  have hEnn : ∀ᵐ ω ∂P.toMeasure, 0 ≤ E ω :=
    Filter.Eventually.of_forall fun _ =>
      mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  obtain ⟨hEp, hEn⟩ := reinsertion_ofReal_moment
    (hE.mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 64)) hEnn
  have hE₃ : eLpNorm E 3 P.toMeasure ≤ eLpNorm E 64 P.toMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hAb : eLpNorm A' 3 μ ≤ 1 + eLpNorm A 3 P.toMeasure :=
    (eLpNorm_comp_measurePreserving hAp.aestronglyMeasurable hπ).le.trans hAn
  have hEb : eLpNorm E' 3 μ ≤ eLpNorm E 64 P.toMeasure :=
    (eLpNorm_comp_measurePreserving hEp.aestronglyMeasurable hπ).le.trans (hEn.le.trans hE₃)
  have hχ : Differentiable ℝ χ := by
    exact (contDiff_const.mul (hζ.comp (contDiff_id.const_smul _))).differentiable (by norm_num)
  have hpoint : ∀ᵐ ω ∂μ, ENNReal.ofReal |f ω.1| ≤ ENNReal.ofReal (C * σ.1) * L ω * A' ω * E' ω := by
    filter_upwards [hπ.quasiMeasurePreserving.ae hv, reinsertion_readout_ae_finite (by norm_num) (by norm_num) hL] with ω hvω hω
    have hT := reinsertion_finite_band_contDiff ω.1 m (m + h₀)
    have hδV : IntegrableOn (δ ω).toFun V := (δ ω).memL2.integrable (by norm_num)
    have hδ : IntegrableOn (δ ω).toFun U := hδV.mono_set hUV
    rcases reinsertion_load_finite_or_zero_skew hdom m σ β σ.2 (T ω.1) hT.continuous
      (δ ω).toFun (G ω) hω with hH | hzero
    · have hskew (x : Vec d) : ((-κ ω.1) x).transpose = -(-κ ω.1) x := by
        change (-κ ω.1 x).transpose = -(-κ ω.1 x)
        rw [Matrix.transpose_neg, hk]
      have hB := HC m ν σ β hβ hβ₁ (-κ ω.1) hskew (T ω.1) hT (v ω.1) hvω.2
        V hUV (δ ω).toFun (G ω) hδ hH
      dsimp only at hB
      rw [reinsertion_adjoint_lambdaSq ν (originCube d m) (κ ω.1) (hk ω.1) hskew,
        reinsertion_flux_energy_congr ν σ hvω.1] at hB
      simpa only [f, hw ω, L, A', A, E', E, mul_assoc] using hB
    · have hz := reinsertion_cutoff_load_eqOn_zero hdom.isOpen χ (T ω.1)
        hχ (hT.differentiable (by norm_num)) hzero
      have hfzero : f ω.1 = 0 := by
        dsimp only [f, volumeAverage]
        refine mul_eq_zero_of_right _ ?_
        rw [← integral_zero (G := ℝ) (μ := volume.restrict U)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hdom.isOpen.measurableSet] with x hx
        have hzx : χ x • blockColumnDivergence (T ω.1) x +
            matVecMul (T ω.1 x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)) = 0 := hz hx
        rw [hzx, smul_zero, vecDot_zero_left]
      rw [hfzero, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hI := reinsertion_integral_three_moments hπ f hL
    (hAp.comp_measurePreserving hπ) (hEp.comp_measurePreserving hπ) _ hpoint
  exact hI.trans (mul_le_mul' (mul_le_mul_right hAb _) hEb)

end SpontaneousStochasticity.Reinsert
