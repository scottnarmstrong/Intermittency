module

public import AnomalousScaling.FirstOrder.Mean.Gradient
public import AnomalousScaling.FirstOrder.Mean.Remainder
public import AnomalousScaling.FirstOrder.Mean.RootMoment
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Mean remainder on a grandchild

The remainder is bounded by the mean gradient estimate and the second moment of
the majorant for the normalized size (AZ 13:518–522).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.TwoLevel AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

private theorem mean_normalizedSize_ae_eq {d : ℕ} {u v : Vec d → ℝ} {W : Set (Vec d)}
    {σ : ℤ → ℝ} {Cδ : ℝ} {l : ℤ} {g : Vec d → Vec d}
    (h : u =ᵐ[volume.restrict W] v) :
    normalizedSize σ Cδ l W u g = normalizedSize σ Cδ l W v g := by
  have ha : volumeAverage W u = volumeAverage W v := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  have hsub : (fun x ↦ u x - volumeAverage W u) =ᵐ[volume.restrict W]
      (fun x ↦ v x - volumeAverage W v) := h.mono fun x hx ↦ congrArg₂ (· - ·) hx ha
  rw [normalizedSize, normalizedSize, cubeOscillation, cubeOscillation,
    Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae hsub]

private theorem mean_remainder_aemeasurable {d : ℕ} (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (hS : AEMeasurable (coarseSlope M hs i) M.P.toMeasure) (a b : Fin d) :
    AEMeasurable (fun ω ↦ cellAvg _ (fun y : pairCells d n L' i.1 ↦ remainderW M hs y ω a b))
      M.P.toMeasure := by
  classical
  let : NeZero d := neZero_of_model M
  let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (AnomalousScaling.Proof.finite_pairCells i.1)
  have hD := subcube_subset_cube (v := i.1.1) (x := 0) (by omega : L - 2 ≤ L) hs.2.2
    (by simpa only [sub_zero] using i.2.1)
  have hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc
      (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _ hD).1
  have hQ {l : ℤ} (hl : n + 2 ≤ l)
      {z w : Fin d → ℤ} (hw : w - z ∈ cellIndex d n (l - 2)) :
      Measurable (cellMatrix M.nu_pos hl hw) :=
    Measurable.of_eval_matrix _ fun a b ↦ measurable_cellMatrix M.nu_pos hl hw a b
  rw [show (fun ω ↦ cellAvg _ (fun y : pairCells d n L' i.1 ↦ remainderW M hs y ω a b)) =
      (fun ω ↦ (∑ y : pairCells d n L' i.1, remainderW M hs y ω a b) /
        Nat.card (pairCells d n L' i.1)) from funext fun ω ↦ by rw [cellAvg, finsum_eq_sum_of_fintype]]
  refine (Finset.univ.aemeasurable_fun_sum fun y _ ↦ ?_).div aemeasurable_const
  have hR : AEMeasurable (remainderW M hs y) M.P.toMeasure :=
    ((hQ _ _).aemeasurable.sub ((hQ _ _).aemeasurable.mul (aemeasurable_const.add hT))).sub
      ((hQ _ _).aemeasurable.mul hS)
  exact (measurable_pi_apply b).comp_aemeasurable ((measurable_pi_apply a).comp_aemeasurable hR)

private theorem mean_lintegral_mul_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {Y : Ω → ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hY : AEMeasurable Y μ) :
    ∫⁻ ω, ‖f ω‖ₑ * Y ω ∂μ ≤ eLpNorm f 2 μ * eLpNorm Y 2 μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable.enorm hY
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by simp) hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) (by norm_num) (by simp) hY.aestronglyMeasurable]
  simpa only [Pi.mul_apply, ENNReal.toReal_ofNat, enorm_eq_self, one_div] using H

/-- An L² majorant of the grandchild normalized size gives the corresponding bound for the
mean cell remainder. -/
theorem exists_mean_remainder_entry_le (d : ℕ) [NeZero d] {cstar s : ℝ}
    (hcstar : 0 < cstar) (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ B γ₀ : ℝ, 0 < B ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → 64 * γ ≤ s →
      ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
        (i : pairIndex d n L' L m) (Cδ : ℝ), 1 ≤ Cδ →
      ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞), AEMeasurable Y M.P.toMeasure →
      ∀ A : ℝ, 0 ≤ A → eLpNorm Y 2 M.P.toMeasure ≤ ENNReal.ofReal A →
      AEMeasurable (coarseSlope M hs i) M.P.toMeasure →
      let W := cube (latticePt n i.1.2) L'
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        (∃ F : H1Function W, F.toFun =ᵐ[volume.restrict W] twoW' M hs i ω ξ ∧
          IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W F (twoG' M hs i ω ξ)) ∧
        normalizedSize (sigmaBar M) Cδ L' W (twoW' M hs i ω ξ) (twoG' M hs i ω ξ) ≤
          Y ω * ENNReal.ofReal (vecNorm ξ)) →
      ∀ a b : Fin d,
        let Z := fun ω ↦ cellAvg _ (fun y : pairCells d n L' i.1 ↦ remainderW M hs y ω a b)
        Integrable Z M.P.toMeasure ∧ |∫ ω, Z ω ∂M.P.toMeasure| ≤ B * A := by
  obtain ⟨C, B, γ₀, hC, hB, hγ₀, H⟩ := mean_gradient_inner d hcstar hs hs8
  refine ⟨B, γ₀, hB, hγ₀, ?_⟩
  intro γ M hM hR hγ h64 n L' L m hscale i Cδ hδ Y hY A hA hY₂ hS W hdata a b Z
  obtain ⟨hgrad, hΘ, hΘ₂⟩ := H γ M hM hR hγ h64 L' (latticePt n i.1.2)
  let Θ (ω : ℤ → ShellField d) := C * (1 + homogErrorS (s / 8) 1 (latticePt n i.1.2) L'
    (coeffField M.nu L' ω).toFun (sigmaBar M L')) ^ 7
  have hZ : AEMeasurable Z M.P.toMeasure := mean_remainder_aemeasurable M hscale i hS a b
  have hb : vecNorm (basisVec b : Vec d) = 1 := by
    rw [← sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one, vecNorm_sq_eq_vecNormSq]
    simp [vecNormSq, vecDot, basisVec_apply]
  have hΘ0 (ω) : 0 ≤ Θ ω := mul_nonneg hC.le (pow_nonneg
    (by have := homogErrorS_nonneg (d := d) (show 0 < s / 8 by positivity) 1 (latticePt n i.1.2)
          L' (coeffField M.nu L' ω).toFun (sigmaBar M L'); positivity) _)
  have hpoint : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal |Z ω| ≤ ‖Θ ω‖ₑ * Y ω := by
    filter_upwards [hdata] with ω hω
    obtain ⟨⟨F, hF, hEq⟩, hsize⟩ := hω (basisVec b)
    have hZeq : Z ω = volumeAverageVec (cube (latticePt n i.1.2) (L' - 2)) F.grad a := by
      have hh := remainderW_avg_mulVec_eq_mean_grad M hscale i ω (basisVec b) F hF a
      simpa only [Z, cellAvg, volumeAverageVec, matVecMul, basisVec_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh
    have Hω := hgrad Cδ hδ ω (twoG' M hscale i ω (basisVec b)) F hEq
    rw [mean_normalizedSize_ae_eq hF] at Hω
    rw [hZeq, Real.enorm_of_nonneg (hΘ0 ω)]
    refine (ENNReal.ofReal_le_ofReal (compare_abs_le_vecNorm _ a)).trans (Hω.trans ?_)
    rw [hb, ENNReal.ofReal_one, mul_one] at hsize
    exact mul_le_mul_right hsize _
  have hlin : (∫⁻ ω, ENNReal.ofReal |Z ω| ∂M.P.toMeasure) ≤ ENNReal.ofReal (B * A) := by
    rw [ENNReal.ofReal_mul hB.le]
    exact (lintegral_mono_ae hpoint).trans ((mean_lintegral_mul_two hΘ.aestronglyMeasurable hY).trans
      (mul_le_mul' hΘ₂ hY₂))
  have hi : Integrable Z M.P.toMeasure := ⟨hZ.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal_abs] using hlin.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, abs_integral_le_integral_abs.trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le hA)).1 ?_)⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (.of_forall fun _ ↦ abs_nonneg _)]
  exact hlin

/-- The order-four pure-factor bounds turn an admissible expansion into a second moment
bound on the original shell law. -/
theorem admissibleAtRoot_eLpNorm_two_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ} (hc : V.scale ≤ cV)
    {s₀ rs Ct p : ℝ} {D a : ℕ} {Y : (ℤ → ShellField d) → ℝ≥0∞}
    {B : ℝ≥0∞ → ℝ≥0∞} (hY : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B)
    {q : ℝ≥0∞} (hq : 4 ≤ q)
    (hpure : ∀ i : PureIndex RootAtom, i.Admissible D a →
      eLpNorm (i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
        (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs)) 4 (completedLaw M) ≤
          i.profile CX (radiusProfile Ct p M.gamma rs)) :
    eLpNorm Y 2 M.P.toMeasure ≤ B q := by
  obtain ⟨hYm, ι, hι, E, hi, -, hE⟩ := hY
  have htrim : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun t ht ↦ by rw [trim_measurableSet_eq _ ht]; rfl
  have hYc : AEMeasurable Y (completedLaw M) :=
    aemeasurable_of_aemeasurable_trim (pi_le_completedSigma M) (htrim.symm ▸ hYm)
  rw [← eLpNorm_completedLaw M hYm]
  refine (E.eLpNorm_two_le_norm_four (mΩ := completedSigma M) (outsideSigma_le_completedSigma M V) CX _ hYc ?_
    (fun i ↦ hpure _ (hi i))).trans ((E.norm_mono CX _ hq).trans (hE q))
  exact fun i ↦ (measurable_pureFactor M M.nu_pos M.gamma (fun l ↦ (Annealed.sigmaBar M l).2)
    CX δcnt ε₀ h T V hc s₀ rs (E.index i)).mono (sigmaLE_le_completedSigma M _ _) le_rfl

end AnomalousScaling.FirstOrder
