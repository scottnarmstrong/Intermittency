module

public import AZCondensed.Slopes.BandRowA2.FreshAverage
public import AZCondensed.Slopes.BandRowA.DeletionIdentity
public import AZCondensed.Frozen.Defs.topObservationA
public import AZCondensed.Frozen.Defs.latticeAverage
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.BandRowA2.ShellFactors
import AZCondensed.Slopes.Tilt.QuadraticMoment
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Shell measurability and readouts for the replacement of the fresh product. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

theorem band_row_top_product_measurable [NeZero d] (M : ABKModel d) (z z' : Vec d) (m L c : ℤ)
    (hcL : c ≤ L) (hLm : L ≤ m) (hz : z ∈ cube 0 (m - 2)) (hz' : z' ∈ cube z (L - 2))
    (I : Set ℤ) (a : (ℤ → ShellField d) → ℤ → ShellField d)
    (ha : ∀ k ∈ Finset.Ioc c m, Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ a ω k))
    (hu : Measurable (fun j : ShellField d ↦ volumeAverageMat
      (cube z (L - 2)) (oneShellTensor 0 m j)))
    (hv : Measurable (fun j : ShellField d ↦ volumeAverageMat
      (cube z' (c - 2)) (oneShellTensor z L j)))
    (hdec : ∀ (y : Vec d) (u : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      freshTensor M y u g ω =ᵐ[volume.restrict (cube y u)]
      (fun x ↦ (sigmaBar M (u - g))⁻¹ •
        ∑ k ∈ Finset.Ioc (u - (g : ℤ)) u, oneShellTensor y u (ω k) x)) :
    Measurable[Cutoff.shellIndexSigma I] (fun ω ↦ topFreshProduct M z z' m L c (a ω)) := by
  have h₁ := freshPairMatrix_measurable_of_shellCoordinates M 0 z m L hLm
    (fun _ hx ↦ (deletion_cube_margin hLm hz hx).1) a I (fun k hk ↦
      ha k (Finset.mem_Ioc.2 ⟨lt_of_le_of_lt hcL (Finset.mem_Ioc.1 hk).1,
        (Finset.mem_Ioc.1 hk).2⟩)) hu (hdec 0 m (m - L).toNat)
  have h₂ := freshPairMatrix_measurable_of_shellCoordinates M z z' L c hcL
    (fun _ hx ↦ (deletion_cube_margin hcL hz' hx).1) a I (fun k hk ↦
      ha k (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hk).1,
        (Finset.mem_Ioc.1 hk).2.trans hLm⟩)) hv (hdec z L (L - c).toNat)
  let _ := Cutoff.shellIndexSigma (d := d) I
  apply measurable_pi_iff.2
  intro i
  apply measurable_pi_iff.2
  intro j
  change Measurable (fun ω ↦ ∑ k : Fin d, freshPairMatrix M z z' L c (a ω) i k *
    freshPairMatrix M 0 z m L (a ω) k j)
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp h₂)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp h₁))

theorem band_row_update_coordinate_measurable (l k : ℤ) (I : Set ℤ)
    (hk : k ≠ l → k ∈ I) :
    Measurable[Cutoff.shellIndexSigma I]
      (fun ω : ℤ → ShellField d ↦ Function.update ω l (ShellField.zero d) k) := by
  by_cases h : k = l
  · subst k
    simp only [Function.update_self]
    exact measurable_const
  · simpa only [Function.update_of_ne h] using
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (d := d) (hk h))

/-- The signed replacement readout is measurable even for random matrices
specified only almost everywhere. -/
theorem band_row_replacementAverage_aemeasurable [NeZero d] (M : ABKModel d)
    (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ)
    (z z' : Vec d) (m L c : ℤ) (hc : n + 2 ≤ c)
    (Q Θ : (ℤ → ShellField d) → Mat d)
    (hP : AEMeasurable (topFreshProduct M z z' m L c) M.P.toMeasure)
    (hQ : AEMeasurable Q M.P.toMeasure) (hΘ : AEMeasurable Θ M.P.toMeasure)
    (hη : ∀ b ∈ cellIndex d n (c - 2),
      AEMeasurable (observationVector M n e' obs z' c (z' + triadicLatticePoint n b)) M.P.toMeasure) :
    AEMeasurable (fun ω ↦ latticeAverage z' n (c - 2) (fun y ↦
      let v := observationVector M n e' obs z' c y ω
      let a := topObservationA M n e' obs m L c z z' y ω
      let b := matVecMul (Q ω).transpose v
      vecDot (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b) (matVecMul (Θ ω).transpose v)))
      M.P.toMeasure := by
  apply tilt_latticeAverage_aemeasurable (by omega)
  intro k hk
  let v := observationVector M n e' obs z' c (z' + triadicLatticePoint n k)
  have hV : AEMeasurable v M.P.toMeasure := hη k hk
  have hT (B : (ℤ → ShellField d) → Mat d) (hB : AEMeasurable B M.P.toMeasure) :
      AEMeasurable (fun ω ↦ matVecMul (B ω).transpose (v ω)) M.P.toMeasure :=
    (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable.comp_aemeasurable
      (hB.prodMk hV)
  have hR (f : (ℤ → ShellField d) → Vec d) (hf : AEMeasurable f M.P.toMeasure) :
      AEMeasurable (fun ω ↦ vecNorm (f ω) ^ (p - 2) • f ω) M.P.toMeasure :=
    (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable hf).pow_const _).smul hf
  exact (continuous_fst.dotProduct continuous_snd).measurable.comp_aemeasurable
    (((hR _ (hT _ hP)).sub (hR _ (hT _ hQ))).prodMk (hT _ hΘ))

/-- The normalized tilt has the same weighted second moment that appears in the paper's display. -/
theorem band_row_weighted_norm_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T Z : Ω → ℝ} (hT : Measurable T) (hZ : Measurable Z) (hT₀ : ∀ ω, 0 ≤ T ω) :
    eLpNorm T 2 (μ.withDensity fun ω ↦ ENNReal.ofReal (Z ω)) =
      (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (T ω)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hT.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.enorm_of_nonneg (hT₀ _)]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hZ.ennreal_ofReal.aemeasurable
    (hT.ennreal_ofReal.pow_const _).aemeasurable]
  rfl

end AZCondensed.Slopes
