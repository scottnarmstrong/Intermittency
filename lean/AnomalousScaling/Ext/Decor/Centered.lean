module

public import AnomalousScaling.Ext.Decor.Cutoff
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.matInner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.meanSlope
import AnomalousScaling.FirstOrder.Decoupling.Cell
import AnomalousScaling.FirstOrder.Decoupling.Changes
import AnomalousScaling.FirstOrder.Decoupling.Condition
import AnomalousScaling.FirstOrder.Decoupling.Lower
import AnomalousScaling.FirstOrder.Decoupling.Version
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Root.Defs.Expansion
import AnomalousScaling.FirstOrder.OneShell5.Main
import AnomalousScaling.Ext.LocalStab.Main
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Ext.Step.MeanTerm
import AnomalousScaling.Proof.Recurrence.MajorantS
import AnomalousScaling.Prelim.Shared.ShellSigma
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.MeasureTheory.Function.L2Space
import AnomalousScaling.Proof.Recurrence.ErrorIntegral
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Ext.Range.Block
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Model.Core.Facts
import Mathlib.Probability.Independence.Integration
import AnomalousScaling.Common.Range.Arithmetic

/-! # The centered cutoff pairing

*The multifractal structure*, §6.1, Step 3 uses the shell differences of AZ §13 with the observation
weight at the original order, including order one.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Decor

open AnomalousScaling.FirstOrder AnomalousScaling.Proof AnomalousScaling.Root
open AnomalousScaling.SecondOrder
variable {d : ℕ} {n L' L m : ℤ}

private theorem decor_real_shell_budget {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {w : Ω → ℝ} (hw : AEMeasurable w μ) (hw₀ : ∀ ω, 0 < w ω)
    {R : ι → Ω → ℝ≥0∞} (hR : ∀ k ∈ s, Measurable (R k))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (h : (∫⁻ ω, ENNReal.ofReal (w ω) *
      ∑ k ∈ s, ENNReal.ofReal a * R k ω ^ (1 / 4 : ℝ) ∂μ) ≤ ENNReal.ofReal B) :
    (∀ᵐ ω ∂μ, ∀ k ∈ s, R k ω ≠ ⊤) ∧
      Integrable (fun ω ↦ w ω * ∑ k ∈ s, (R k ω ^ (1 / 4 : ℝ)).toReal) μ ∧
      a * (∫ ω, w ω * ∑ k ∈ s, (R k ω ^ (1 / 4 : ℝ)).toReal ∂μ) ≤ B := by
  let Z ω := ENNReal.ofReal (w ω) * ∑ k ∈ s, ENNReal.ofReal a * R k ω ^ (1 / 4 : ℝ)
  let T ω := w ω * ∑ k ∈ s, (R k ω ^ (1 / 4 : ℝ)).toReal
  have hZm : AEMeasurable Z μ := hw.ennreal_ofReal.mul
    (Finset.measurable_fun_sum _ fun k hk ↦ ((hR k hk).pow_const _).const_mul _).aemeasurable
  have hfin : ∀ᵐ ω ∂μ, ∀ k ∈ s, R k ω ≠ ⊤ := by
    filter_upwards [ae_lt_top' hZm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)] with ω hω k hk htop
    have he : ∑ l ∈ s, ENNReal.ofReal a * R l ω ^ (1 / 4 : ℝ) = ⊤ := by
      refine ENNReal.sum_eq_top.2 ⟨k, hk, ?_⟩
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']
    exact hω.ne (by simp only [Z, he, ENNReal.mul_top (ENNReal.ofReal_pos.2 (hw₀ ω)).ne'])
  have hTm : AEMeasurable T μ := hw.mul
    (Finset.measurable_fun_sum _ fun k hk ↦ ((hR k hk).pow_const _).ennreal_toReal).aemeasurable
  have hT₀ ω : 0 ≤ T ω := mul_nonneg (hw₀ ω).le (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have he : (fun ω ↦ ENNReal.ofReal (a * T ω)) =ᵐ[μ] Z := by
    filter_upwards [hfin] with ω hω
    dsimp only [T, Z]
    rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul (hw₀ ω).le, mul_left_comm,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hω k hk))]
  have hh := recurrence_integral_of_nonneg_bound (hTm.const_mul a)
    (fun ω ↦ mul_nonneg ha.le (hT₀ ω)) hB ENNReal.one_lt_top
    (by simpa only [lintegral_congr_ae he, mul_one] using h)
  refine ⟨hfin, (integrable_const_mul_iff (IsUnit.mk0 _ ha.ne') _).1 hh.1, ?_⟩
  simpa only [integral_const_mul, ENNReal.toReal_one, mul_one] using hh.2

private theorem decor_condSlope_eq (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) {St : (ℤ → ShellField d) → Mat d}
    (hSt : ∀ a b, Measurable fun ω ↦ St ω a b)
    (hSte : coarseSlope M hs i =ᵐ[M.P.toMeasure] St)
    (hSi : Integrable (coarseSlope M hs i) M.P.toMeasure.completion)
    (hSti : ∀ a b, Integrable (fun ω ↦ St ω a b) M.P.toMeasure) :
    condSlope M hs i =ᵐ[M.P.toMeasure] decLower M L' St := by
  have h (a b : Fin d) : (fun ω ↦ condSlope M hs i ω a b) =ᵐ[M.P.toMeasure]
      fun ω ↦ decLower M L' St ω a b := by
    let T : Mat d →L[ℝ] ℝ := (ContinuousLinearMap.proj b).comp
      (ContinuousLinearMap.proj a : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    have h₁ : (fun ω ↦ condSlope M hs i ω a b) =ᵐ[completedLaw M]
        (completedLaw M)[fun ω ↦ coarseSlope M hs i ω a b | sigmaLE M L' Set.univ] :=
      T.comp_condExp_comm hSi
    exact (show _ =ᵐ[M.P.toMeasure] _ from ae_iff.2 (ae_iff.1 h₁)).trans
      (dec_condExp M L' (hSt a b).stronglyMeasurable (hSti a b)
        (hSte.mono fun ω hω ↦ congrFun (congrFun hω a) b))
  filter_upwards [ae_all_iff.2 fun a ↦ ae_all_iff.2 (h a)] with ω hω
  exact Matrix.ext hω

private theorem decor_far_integrable (M : ABKModel d) (i : pairIndex d n L' L m)
    {X : (ℤ → ShellField d) → Mat d} (hXm : Measurable[farSigma M i] X)
    (hXi : Integrable X M.P.toMeasure.completion) :
    Integrable X M.P.toMeasure := by
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hm : AEMeasurable X M.P.toMeasure := NullMeasurable.aemeasurable
    (hXm.mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  refine ⟨hm.aestronglyMeasurable (β := Fin d → Fin d → ℝ), ?_⟩
  change (∫⁻ ω, ‖X ω‖ₑ ∂M.P.toMeasure) < ⊤
  rw [← so_lintegral_completedLaw M hm.enorm]
  exact hXi.2

private theorem decor_indep_far (M : ABKModel d) (i : pairIndex d n L' L m)
    (h : PointRangeDependence M) :
    Indep (sigmaLE M L' (cube (latticePt n i.1.2) L')) (farSigma M i) M.P.toMeasure := by
  let W := cube (latticePt n i.1.2) L'
  let Ξ : Set (Vec d) := {x | ∀ y ∈ W, 2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ vecNorm (x - y)}
  have hm : MeasurableSet Ξ := by
    have he : Ξ = ⋂ y ∈ W, {x | 2 * Real.sqrt d * (3 : ℝ) ^ L' ≤ vecNorm (x - y)} := by
      ext x
      simp [Ξ]
    rw [he]
    exact (isClosed_biInter fun y _ ↦ isClosed_le continuous_const (by
      unfold vecNorm
      fun_prop)).measurableSet
  refine (indep_sigmaLE M h L' hm (measurableSet_cube _ _) fun x hx y hy ↦ ?_).symm
  have h₀ : 0 ≤ Real.sqrt d * (3 : ℝ) ^ L' := by positivity
  have hxy := hx y hy
  linarith only [h₀, hxy]

private theorem decor_cutoff_average {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {mLocal : MeasurableSpace Ω} {J : Set (Fin d → ℤ)} [Fintype J]
    {η : J → Ω → Vec d} {p S K : ℝ} (hp : 0 < p) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hη : ∀ y, Measurable[mLocal] (η y))
    (hTest : ∀ (x : Vec d) (P Q : Mat d),
      matrixOperatorNorm (cutoffSlopeTest p x P) ≤ K * vecNorm x ^ p ∧
      matrixOperatorNorm (cutoffSlopeTest p x P - cutoffSlopeTest p x Q) ≤
        K * vecNorm x ^ p * matrixOperatorNorm (P - Q)) :
    let Φ (ω : Ω) (P : Mat d) := (Nat.card J : ℝ)⁻¹ • ∑ y : J, cutoffSlopeTest p (η y ω) P
    let w (ω : Ω) := S + cellAvg J (fun y ↦ vecNorm (η y ω) ^ p)
    (∀ P, Measurable[mLocal] (fun ω ↦ Φ ω P)) ∧
    (∀ᵐ ω ∂μ, ∀ P Q : Mat d,
      matrixOperatorNorm (Φ ω P) ≤ Real.exp ((2 - 1) * matrixOperatorNorm (P - 1)) * (K * w ω) ∧
      matrixOperatorNorm (Φ ω P - Φ ω Q) ≤ 2 * Real.exp ((2 - 2) *
        (matrixOperatorNorm (P - 1) + matrixOperatorNorm (P - Q))) *
          matrixOperatorNorm (P - Q) * (K * w ω)) ∧
    ∀ ω P Z, matInner (Φ ω P) Z = cellAvg J (fun y ↦ matInner (cutoffSlopeTest p (η y ω) P) Z) := by
  classical
  intro Φ w
  refine ⟨fun P ↦ ?_, ?_, fun ω P Z ↦ ?_⟩
  · have hprod : Measurable (fun x : Vec d ↦ (x, P)) := measurable_prodMk_right
    have hJoint : Measurable (fun z : Vec d × Mat d ↦ cutoffSlopeTest p z.1 z.2) :=
      measurable_cutoffSlopeTest hp
    have hcut : Measurable (fun x : Vec d ↦ cutoffSlopeTest p x P) :=
      by simpa only [Function.comp_def] using hJoint.comp hprod
    have hm (y : J) : Measurable[mLocal] (fun ω ↦ cutoffSlopeTest p (η y ω) P) :=
      by simpa only [Function.comp_def] using hcut.comp (hη y)
    let : MeasurableSpace Ω := mLocal
    refine measurable_pi_iff.2 fun u ↦ measurable_pi_iff.2 fun v ↦ ?_
    simp only [Φ, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (Finset.measurable_fun_sum _ fun y _ ↦
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (hm y))).const_mul _
  · refine ae_of_all _ fun ω P Q ↦ ?_
    have hw : 0 ≤ w ω := add_nonneg hS (div_nonneg
      (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _))
    have hsum (f : J → Mat d) {t : ℝ} (ht : 0 ≤ t)
        (hf : ∀ y, matrixOperatorNorm (f y) ≤ t * vecNorm (η y ω) ^ p) :
        matrixOperatorNorm ((Nat.card J : ℝ)⁻¹ • ∑ y, f y) ≤ t * w ω := by
      have hN : 0 ≤ (Nat.card J : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      unfold matrixOperatorNorm
      rw [map_smul, map_sum, norm_smul, Real.norm_of_nonneg hN]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ hf y))
        hN).trans ?_
      rw [← Finset.mul_sum, mul_left_comm, ← div_eq_inv_mul]
      simpa only [w, cellAvg, finsum_eq_sum_of_fintype] using
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS : cellAvg J _ ≤ S + cellAvg J _) ht
    have hPQ := matrixOperatorNorm_nonneg (P - Q)
    refine ⟨(hsum _ hK fun y ↦ (hTest _ P Q).1).trans ?_, ?_⟩
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
      exact le_mul_of_one_le_left (mul_nonneg hK hw)
        (Real.one_le_exp (matrixOperatorNorm_nonneg _))
    · rw [show Φ ω P - Φ ω Q = (Nat.card J : ℝ)⁻¹ •
        ∑ y : J, (cutoffSlopeTest p (η y ω) P - cutoffSlopeTest p (η y ω) Q)
        by simp only [Φ, Finset.sum_sub_distrib, smul_sub]]
      refine (hsum _ (mul_nonneg hK hPQ) fun y ↦ ?_).trans ?_
      · simpa only [mul_right_comm K] using (hTest (η y ω) P Q).2
      · simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
        rw [show K * matrixOperatorNorm (P - Q) * w ω = matrixOperatorNorm (P - Q) * (K * w ω) by ring,
          mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · simp only [Φ, cellAvg, finsum_eq_sum_of_fintype, div_eq_inv_mul, matInner, matTranspose,
      Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]

private theorem decor_centered_pair [NeZero d] {cstar γ p : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1) (hp : 1 ≤ p)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hLm : L' < m)
    (i : pairIndex d n L' L m) (hS₀ : 0 < structureFunction M n e e' p L')
    (hS : structureFunction M n e e' p L' < ⊤)
    {A B D K : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hTest : ∀ (x : Vec d) (P Q : Mat d),
      matrixOperatorNorm (cutoffSlopeTest p x P) ≤ K * vecNorm x ^ p ∧
      matrixOperatorNorm (cutoffSlopeTest p x P - cutoffSlopeTest p x Q) ≤
        K * vecNorm x ^ p * matrixOperatorNorm (P - Q))
    (hΔ : ∀ k ∈ Finset.Ioc L' m,
      AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (B * Real.sqrt γ) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (4 * (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
        matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A)
    (hSi : Integrable (coarseSlope M hs i) M.P.toMeasure.completion)
    {X : (ℤ → ShellField d) → Mat d} (hXm : Measurable[farSigma M i] X)
    (hXi : Integrable X M.P.toMeasure.completion)
    (hUpper : ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (D * γ) * structureFunction M n e e' p L')
    {E : ℝ} (hE : 0 ≤ E)
    (hLower : ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ENNReal.ofReal (matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤ ENNReal.ofReal (E * p * γ) * structureFunction M n e e' p L') :
    let F ω := cellAvg (pairCells d n L' i.1) fun y ↦
      matInner (cutoffSlopeTest p (obsGrand M hs e' y ω) (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ z, coarseSlope M hs i z ∂M.P.toMeasure)
    Integrable F M.P.toMeasure ∧ |∫ ω, F ω ∂M.P.toMeasure| ≤
      (d : ℝ) ^ 2 * A * K * (2 * B * D + 3 * E * p) * γ * (structureFunction M n e e' p L').toReal := by
  classical
  intro F
  let μ := M.P.toMeasure
  let J := pairCells d n L' i.1
  let : Finite J := finite_pairCells i.1
  let : Fintype J := Fintype.ofFinite J
  let S := structureFunction M n e e' p L'
  let a (ω : ℤ → ShellField d) (y : J) := vecNorm (obsGrand M hs e' y ω) ^ p
  let w (ω : ℤ → ShellField d) := S.toReal + cellAvg J (a ω)
  let W := cube (latticePt n i.1.2) L'
  have ha ω y : 0 ≤ a ω y := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hav ω : 0 ≤ cellAvg J (a ω) := div_nonneg (finsum_nonneg (ha ω)) (Nat.cast_nonneg _)
  have hs₀ : 0 < S.toReal := ENNReal.toReal_pos hS₀.ne' hS.ne
  have hw₀ ω : 0 < w ω := add_pos_of_pos_of_nonneg hs₀ (hav ω)
  have hwEq ω : S + ENNReal.ofReal (cellAvg J (a ω)) = ENNReal.ofReal (w ω) := by
    rw [ENNReal.ofReal_add hs₀.le (hav ω), ENNReal.ofReal_toReal hS.ne]
  have hObs := (AnomalousScaling.Block.block_observations_measurable M hs i e').2
  have hη (y : J) : Measurable[sigmaLE M L' W] (obsGrand M hs e' y) :=
    (measurable_pi_apply y).comp hObs
  have hwm : Measurable[sigmaLE M L' W] w := by
    let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' W
    have hc : Continuous (fun x : Vec d ↦ vecNorm x ^ p) := by
      apply Continuous.rpow_const
      · unfold vecNorm
        fun_prop
      · exact fun _ ↦ Or.inr (by linarith)
    simpa only [w, a, cellAvg, finsum_eq_sum_of_fintype, Function.comp_apply] using
      ((Finset.measurable_fun_sum Finset.univ fun y _ ↦ hc.measurable.comp (hη y)).div_const
        (Nat.card J : ℝ)).const_add S.toReal
  have hwM : AEMeasurable w μ :=
    NullMeasurable.aemeasurable (hwm.mono (sigmaLE_le_completedSigma M _ _) le_rfl)
  obtain ⟨hai, haMean⟩ := recurrence_grand_moments_of_pos M hγ hcstar hM hRot he he'
    (zero_lt_one.trans_le hp) hs hS i
  have hai' : Integrable (fun ω ↦ cellAvg J (a ω)) μ := recurrence_integrable_cellAvg hai
  have hwi : Integrable w μ := (integrable_const S.toReal).add hai'
  have hwMean : ∫ ω, w ω ∂μ = 2 * S.toReal := by
    change (∫ ω, S.toReal + cellAvg J (a ω) ∂μ) = _
    rw [integral_add (integrable_const _) hai', recurrence_integral_cellAvg hai, haMean]
    simp [two_mul, S, μ]
  obtain ⟨St, hStm, hSte⟩ := dec_slope_version M hs i
  have hSt (a b : Fin d) : Measurable fun ω ↦ St ω a b :=
    ((hStm a b).mono (shellsSigma_le_pi _)).measurable
  have hSiμ : Integrable (coarseSlope M hs i) μ := by
    have hm : AEMeasurable (coarseSlope M hs i) μ :=
      (Measurable.of_eval fun a ↦ Measurable.of_eval (hSt a)).aemeasurable.congr hSte.symm
    refine ⟨hm.aestronglyMeasurable (β := Fin d → Fin d → ℝ), ?_⟩
    change (∫⁻ ω, ‖coarseSlope M hs i ω‖ₑ ∂μ) < ⊤
    rw [← so_lintegral_completedLaw M hm.enorm]
    exact hSi.2
  have hSti (a b : Fin d) : Integrable (fun ω ↦ St ω a b) μ :=
    (((hSiμ.congr hSte).eval a).eval b)
  have hXiμ := decor_far_integrable M i hXm hXi
  have hXab (a b : Fin d) : Integrable (fun ω ↦ X ω a b) μ := (hXiμ.eval a).eval b
  let Y := decLower M L' St
  let G ω := matrixOperatorNorm (Y ω - X ω)
  have hG₀ ω : 0 ≤ G ω := matrixOperatorNorm_nonneg _
  have hGi : Integrable G μ := dec_opNorm_integrable fun a b ↦
    (dec_lower_spec M L' hSt hSti a b).1.sub (hXab a b)
  have hcond := decor_condSlope_eq M hs i hSt hSte hSi hSti
  have hGbound : Integrable (fun ω ↦ w ω * G ω) μ ∧
      (∫ ω, w ω * G ω ∂μ) ≤ E * p * γ * S.toReal := by
    have hm : AEMeasurable (fun ω ↦ w ω * G ω) μ := hwM.mul hGi.aemeasurable
    apply recurrence_integral_of_nonneg_bound hm (fun ω ↦ mul_nonneg (hw₀ ω).le (hG₀ ω))
      (mul_nonneg (mul_nonneg hE (by linarith)) hγ.1.le) hS
    rw [← so_lintegral_completedLaw M hm.ennreal_ofReal]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hLower
    filter_upwards [so_ae_completedLaw M hcond] with ω hω
    dsimp only [G, Y]
    rw [hω, hwEq, ENNReal.ofReal_mul (hw₀ ω).le]
  have hGMean : (∫ ω, G ω ∂μ) ≤ E * p * γ := by
    apply le_of_mul_le_mul_left _ hs₀
    rw [← integral_const_mul, mul_comm S.toReal]
    exact (integral_mono (hGi.const_mul _) hGbound.1 fun ω ↦
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hav ω)) (hG₀ ω)).trans hGbound.2
  have hwX : Integrable (fun ω ↦ w ω * matrixOperatorNorm (X ω)) μ := by
    have hm : Measurable[farSigma M i] (fun ω ↦ matrixOperatorNorm (X ω)) :=
      ShellField.continuous_matrixOperatorNorm.measurable.comp hXm
    have hi : IndepFun w (fun ω ↦ matrixOperatorNorm (X ω)) μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (decor_indep_far M i hM.2.2) hwm.comap_le) hm.comap_le
    exact hi.integrable_mul hwi (dec_opNorm_integrable hXab)
  have hYi : Integrable (fun ω ↦ matrixOperatorNorm (Y ω)) μ :=
    dec_opNorm_integrable fun a b ↦ (dec_lower_spec M L' hSt hSti a b).1
  have hwY : Integrable (fun ω ↦ w ω * matrixOperatorNorm (Y ω)) μ := by
    refine (hGbound.1.add hwX).mono' (hwi.aestronglyMeasurable.mul hYi.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw₀ ω).le (matrixOperatorNorm_nonneg _)), Pi.add_apply,
      ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw₀ ω).le
    simp only [matrixOperatorNorm, map_sub, G]
    exact norm_le_norm_sub_add _ _
  obtain ⟨R, hRm, hRcmp, hRae⟩ := dec_changes M hs i hSt hSte
  have hZ : (∫⁻ ω, ENNReal.ofReal (w ω) *
      ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) * R k ω ^ (1 / 4 : ℝ) ∂μ) ≤
      ENNReal.ofReal (D * γ * S.toReal) := by
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (w ω) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) * R k ω ^ (1 / 4 : ℝ)) μ :=
      hwM.ennreal_ofReal.mul (Finset.measurable_fun_sum _ fun k _ ↦
        ((hRm k).pow_const (1 / 4 : ℝ)).const_mul (ENNReal.ofReal (Real.sqrt γ))).aemeasurable
    rw [← so_lintegral_completedLaw M hm, ENNReal.ofReal_mul (mul_nonneg hD hγ.1.le),
      ENNReal.ofReal_toReal hS.ne]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hUpper
    filter_upwards [so_ae_completedLaw M ((Finset.eventually_all (Finset.Ioc L' m)).2
      fun k _ ↦ hRae k)] with ω hω
    rw [hwEq]
    exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by rw [hω k hk])
  obtain ⟨hRfin, hT, hTbound⟩ := decor_real_shell_budget hwM hw₀ (fun k _ ↦ hRm k)
    (Real.sqrt_pos.2 hγ.1) (mul_nonneg (mul_nonneg hD hγ.1.le) hs₀.le) hZ
  obtain ⟨hΦm, hΦb, hΦeq⟩ :=
    decor_cutoff_average (μ := μ) (J := J) (p := p) (S := S.toReal)
      (zero_lt_one.trans_le hp) hs₀.le hK hη hTest
  let Φ ω P := (Nat.card J : ℝ)⁻¹ • ∑ y : J, cutoffSlopeTest p (obsGrand M hs e' y ω) P
  have hcell := dec_cell M hM (le_rfl : (2 : ℝ) ≤ 2) hs hLm i
    (fun ω ↦ mul_nonneg hK (hw₀ ω).le) (hwi.const_mul K) hΦm hΦb hA hB
    (AnomalousScaling.Block.block_factors_indep_past M hs i).2.1
    (fun k hk ↦ (hΔ k hk).1) (fun k hk ↦ (hΔ k hk).2.1)
    (fun k hk ↦ by simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using (hΔ k hk).2.2)
    hStm hSte hSti hXm hXab hRcmp hRfin
    (by simpa only [mul_assoc] using hT.const_mul K)
    (by simpa only [mul_assoc] using hwY.const_mul K)
    (by simpa only [mul_assoc] using hGbound.1.const_mul K)
  have hF : F = fun ω ↦ matInner (Φ ω (laggedFactor M hs i ω))
      (coarseSlope M hs i ω - ∫ z, coarseSlope M hs i z ∂μ) :=
    funext fun ω ↦ (hΦeq ω _ _).symm
  rw [hF]
  refine ⟨hcell.1, hcell.2.1.trans ?_⟩
  simp only [mul_assoc K, integral_const_mul]
  rw [show (∫ ω, w ω ∂M.P.toMeasure) = 2 * S.toReal from hwMean]
  have hu := mul_le_mul_of_nonneg_left hTbound ((by positivity) : 0 ≤ (d : ℝ) ^ 2 * (2 * A * B * K))
  have hl := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hGbound.2 hK)
      (mul_le_mul_of_nonneg_left hGMean (by positivity : 0 ≤ K * (2 * S.toReal))))
    (by positivity : 0 ≤ (d : ℝ) ^ 2 * A)
  calc
    _ ≤ ((d : ℝ) ^ 2 * (2 * A * B * K)) * (D * γ * S.toReal) +
        ((d : ℝ) ^ 2 * A) * (K * (E * p * γ * S.toReal) + (K * (2 * S.toReal)) * (E * p * γ)) := by
      convert add_le_add hu hl using 1
      ring
    _ = _ := by ring

private theorem decor_lagged_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Mat d} (hP : AEStronglyMeasurable P μ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm (fun ω ↦ matrixOperatorNorm (P ω)) 4 μ ^ 2 ≤ ENNReal.ofReal B) :
    MemLp P 2 μ ∧ (∫ ω, ‖P ω‖ ^ 2 ∂μ) ≤ B := by
  have hn := eLpNorm_mono_ae_real (p := 4) hP
    (ae_of_all μ fun ω ↦ Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm (P ω))
  have h₂ : eLpNorm P 2 μ ^ 2 ≤ ENNReal.ofReal B :=
    (pow_le_pow_left' ((eLpNorm_le_eLpNorm_of_exponent_le (p := 2) (q := 4) (by norm_num)).trans hn)
      2).trans h
  have hfin : eLpNorm P 2 μ < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun ht ↦ ?_
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
    exact hf (by simp [ht])
  have hi := (memLp_two_iff_integrable_sq_norm hP).mp (memLp_iff.mpr hfin)
  refine ⟨memLp_iff.mpr hfin, ?_⟩
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hP
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] at he
  rw [← ENNReal.ofReal_le_ofReal_iff hB,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine le_trans (le_of_eq ?_) h₂
  rw [he]
  exact lintegral_congr fun ω ↦ by
    simp only [sq, ENNReal.ofReal_mul (norm_nonneg (P ω)), ofReal_norm]
    rfl

private theorem decor_pair_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : (i : pairIndex d n L' L m) → pairCells d n L' i.1 → Ω → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, Integrable (fun ω ↦ cellAvg _ (fun y ↦ f i y ω)) μ ∧
      |∫ ω, cellAvg _ (fun y ↦ f i y ω) ∂μ| ≤ D) :
    Integrable (fun ω ↦ pairCellAvg (fun i y ↦ f i y ω)) μ ∧
      |∫ ω, pairCellAvg (fun i y ↦ f i y ω) ∂μ| ≤ D := by
  classical
  let I := pairIndex d n L' L m
  let : Fintype I := @Fintype.ofFinite I (finite_pairIndex d n L' L m)
  have he (ω : Ω) : pairCellAvg (fun i y ↦ f i y ω) =
      (∑ i : I, cellAvg _ (fun y ↦ f i y ω)) / Nat.card I := by
    rw [pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype]
  simp_rw [he]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ (h i).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ (h i).1), abs_div, Nat.abs_cast]
  apply div_le_of_le_mul₀ (Nat.cast_nonneg _) hD
  calc
    _ ≤ ∑ _ : I, D := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (h i).2)
    _ = _ := by simp [Nat.card_eq_fintype_card, mul_comm]

private theorem decor_add_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G H : Ω → ℝ} {s C₁ C₂ p : ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (h : ∀ ω, H ω = F ω + G ω)
    (h₁ : |∫ ω, F ω ∂μ| ≤ C₁) (h₂ : |(∫ ω, G ω ∂μ) - s| ≤ C₂) (hp : 0 ≤ p) :
    Integrable H μ ∧ |p * (∫ ω, H ω ∂μ) - p * s| ≤ p * (C₁ + C₂) := by
  have he : H = F + G := funext h
  refine ⟨he ▸ hF.add hG, ?_⟩
  have heI : (∫ ω, H ω ∂μ) = (∫ ω, F ω ∂μ) + ∫ ω, G ω ∂μ := by
    simpa only [← h] using integral_add hF hG
  rw [heI, ← mul_sub, abs_mul, abs_of_nonneg hp, add_sub_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) hp

/-- The centered cutoff pairing and the full first-order cutoff estimate in
*The multifractal structure*, §6.1, Step 3, for orders from one through two. -/
theorem cutoff_slope_decoupling_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
    let _ := neZero_of_model M
    let T (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) ω :=
      cutoffSlopeTest p (obsGrand M hs e' y ω) (laggedFactor M hs i ω)
    let F ω := pairCellAvg (fun i y ↦ matInner (T i y ω)
      (coarseSlope M hs i ω - ∫ z, coarseSlope M hs i z ∂M.P.toMeasure))
    let H ω := pairCellAvg (fun i y ↦ matInner (T i y ω) (coarseSlope M hs i ω))
    let S := (structureFunction M n e e' p L').toReal
    Integrable F M.P.toMeasure ∧ |∫ ω, F ω ∂M.P.toMeasure| ≤ C * γ * S ∧
    Integrable H M.P.toMeasure ∧
      |p * (∫ ω, H ω ∂M.P.toMeasure) - p * (meanSlope M hs * S)| ≤ C * γ * S := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Jm, Hmean⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jl, Hlocal⟩ := LocalStability.local_stability_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨Jb, Hblock⟩ := block_independence d hd cstar hcstar κ hκ
  obtain ⟨K, hK, Htest⟩ := cutoffSlopeTest_estimates d
  obtain ⟨Ct, hCt, Htaylor⟩ := Step.step_cutoff_mean_slope d
  refine ⟨max 1 (max Jm (max Jl Jb)), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨Cm, γm, hγm, Hmean⟩ := Hmean J j J₀ hJ.2.1 hj hJ₀
  obtain ⟨E, cl, hE, hcl, hcl₁, Hlocal⟩ := Hlocal J j J₀ hJ.2.2.1 hj hJ₀
  obtain ⟨D, cu, hD, hcu, _, Hupper⟩ :=
    one_shell_changes_b_of_one_le d hd cstar hcstar κ hκ J j J₀ hJ.1 hj hJ₀
  obtain ⟨_, cb, γb, A, B, hcb, _, hγb, _, hA, hB, Hblock⟩ :=
    Hblock J j J₀ hJ.2.2.2 hj hJ₀
  have hj₁ : (0 : ℝ) < j + 1 := by positivity
  obtain ⟨γ₄, hγ₄, _, H₄⟩ := Range.exists_block_length_threshold hκ.1 0 (a := 1) one_pos 1
    (div_pos hcb hj₁)
  obtain ⟨γ₅, hγ₅, _, H₅⟩ := Range.exists_block_length_threshold hκ.1 0 (a := 1) one_pos 5
    (c' := 1) one_pos
  let C₁ := (d : ℝ) ^ 2 * A * K * (2 * B * D + 6 * E)
  let C₂ := Ct * max 1 Cm * (B * (j + 1))
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨max 1 (2 * (C₁ + C₂)), min cl cu, le_max_left _ _, lt_min hcl hcu,
    (min_le_left _ _).trans hcl₁, fun c hc hcc ↦ ?_⟩
  obtain ⟨γl, hγl, hγl', Hlocal⟩ := Hlocal c hc (hcc.trans (min_le_left _ _))
  obtain ⟨γu, hγu, _, Hupper⟩ := Hupper c hc (hcc.trans (min_le_right _ _))
  refine ⟨min γl (min γu (min γm (min γb (min γ₄ γ₅)))),
    lt_min hγl (lt_min hγu (lt_min hγm (lt_min hγb (lt_min hγ₄ hγ₅)))),
    (min_le_left _ _).trans hγl', ?_⟩
  intro γ p hRange hp₂ M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs instModel T F H S
  obtain ⟨hγ, hγle, hp, hpc⟩ := hRange
  simp only [le_min_iff] at hγle
  obtain ⟨hγl, hγu, hγm, hγb, hγ₄, hγ₅⟩ := hγle
  have hγ256 := hγl.trans hγl'
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hh : 0 < blockLength κ γ := by
    have hr := r.pos
    rw [hM.1] at hr
    omega
  have hhNat : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hh.le
  have hhCast : ((blockLength κ γ).toNat : ℝ) = (blockLength κ γ : ℝ) := by
    exact_mod_cast hhNat
  have hsmall := (H₄ γ hγ hγ₄ _ hhNat).2
  rw [hhCast, Real.rpow_one, Real.rpow_one, le_div_iff₀ hj₁] at hsmall
  have hγh5 := (H₅ γ hγ hγ₅ _ hhNat).2
  rw [hhCast, Real.rpow_one, Real.rpow_ofNat] at hγh5
  have hL'm : L' < m := by
    have heq : m - L' = ((j : ℤ) + 1) * blockLength κ γ := by
      rw [hm, hL']
      unfold residueScale
      calc
        _ = ((j : ℤ) + 1) * blockLength κ M.gamma := by ring
        _ = _ := congrArg (fun x ↦ ((j : ℤ) + 1) * blockLength κ x) hM.1
    exact sub_pos.mp (heq ▸ mul_pos (by positivity) hh)
  have hS : 0 < structureFunction M n e e' p L' ∧ structureFunction M n e e' p L' < ⊤ := by
    rw [hL', ← show ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j by omega]
    exact ⟨(hmono _ _ le_rfl (by omega)).1, (hmono _ _ le_rfl (by omega)).2.1⟩
  have hBk (i : pairIndex d n L' L m) (k : ℤ) (hk : k ∈ Finset.Ioc L' m) :=
    Hblock γ hγ hγb hγ256 1 le_rfl (by simpa only [one_pow, one_mul, mul_right_comm γ] using hsmall)
      M hM hR n r b hb m L L' hm hL hL' hs i k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2
  have hPair (i : pairIndex d n L' L m) :
      Integrable (fun ω ↦ cellAvg _ (fun y ↦ matInner (T i y ω)
        (coarseSlope M hs i ω - ∫ z, coarseSlope M hs i z ∂M.P.toMeasure))) M.P.toMeasure ∧
      |∫ ω, cellAvg _ (fun y ↦ matInner (T i y ω)
        (coarseSlope M hs i ω - ∫ z, coarseSlope M hs i z ∂M.P.toMeasure)) ∂M.P.toMeasure| ≤ C₁ * γ * S := by
    obtain ⟨hSi, X, hXm, hXi, hLower⟩ :=
      Hlocal γ p ⟨hγ, hγl, hp, hpc⟩ M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i
    have hUpper := Hupper γ p ⟨hγ, hγu, hp, hpc⟩ M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i
    have h := decor_centered_pair hcstar ⟨hγ, hγ256⟩ M hM hR he he' hp hs hL'm i hS.1 hS.2
      hA (zero_le_one.trans hB) (zero_le_one.trans hD) hK
      (fun x P Q ↦ ⟨(Htest p hp hp₂ x).2.1 P, (Htest p hp hp₂ x).2.2 P Q⟩)
      (fun k hk ↦ ⟨(hBk i k hk).2.1, (hBk i k hk).2.2.2.1,
        (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
          nlinarith only [matrixOperatorNorm_nonneg (laggedFactor M hs i ω - 1),
            matrixOperatorNorm_nonneg (blockFresh M hs i ω),
            matrixOperatorNorm_nonneg (laggedDelta M hs i k ω)]))).trans (hBk i k hk).2.2.2.2⟩)
      hSi hXm hXi hUpper (zero_le_one.trans hE) hLower
    refine ⟨h.1, h.2.trans ?_⟩
    dsimp only [C₁]
    rw [show 6 * E = (3 * E) * 2 by ring]
    gcongr
  have hCS : 0 ≤ γ * S := mul_nonneg hγ.le ENNReal.toReal_nonneg
  have hF := decor_pair_integral (show 0 ≤ C₁ * γ * S from by
    rw [mul_assoc]; exact mul_nonneg hC₁ hCS) hPair
  let μ := M.P.toMeasure
  let I := pairIndex d n L' L m
  let Pmean (i : I) := ∫ z, coarseSlope M hs i z ∂μ
  let G ω := pairCellAvg (fun i y ↦ matInner (T i y ω) (Pmean i))
  have hMean := Hmean γ hγ hγm hγ256 M hM hR n r b hb m L L' hm hL hL' hs
  have hh₀ : 0 ≤ (blockLength κ γ : ℝ) := by exact_mod_cast hh.le
  let B₀ := B * γ * (j + 1) * blockLength κ γ
  let D₀ := max 1 Cm * γ * (blockLength κ γ : ℝ) ^ 4
  have hB₀ : 0 ≤ B₀ := mul_nonneg (by positivity) hh₀
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hPmean (i : I) : ‖Pmean i‖ ≤ D₀ := by
    have hfinite : Finite I := finite_pairIndex d n L' L m
    refine (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans
      ((le_ciSup (Set.finite_range _).bddAbove i).trans (hMean.2.2.2.1.trans ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le) (by positivity)
  have hk : L' + 1 ∈ Finset.Ioc L' m := Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hPlp (i : I) := decor_lagged_second
    ((recurrence_aemeasurable_sigmaIoc
      (AnomalousScaling.Block.block_factors_indep_past M hs i).2.1).aestronglyMeasurable
      (β := Fin d → Fin d → ℝ) |>.sub aestronglyMeasurable_const)
    hB₀ (hBk i (L' + 1) hk).2.2.1
  obtain ⟨hGi, hGbound⟩ := Htaylor M ⟨hγ, hγ256⟩ hcstar hM hR he he' hp hp₂ hs hS.2 hD₀ Pmean
    hPmean hMean.2.1 (fun i ↦ (hPlp i).1) (fun i ↦ (hBk i (L' + 1) hk).1) (fun i ↦ (hPlp i).2)
  have hG : Integrable G μ := recurrence_integrable_pairCellAvg hGi
  have hGbound' : |(∫ ω, G ω ∂μ) - meanSlope M hs * S| ≤ C₂ * γ * S := by
    refine hGbound.trans ?_
    have heq : Ct * D₀ * B₀ * S = (C₂ * γ * S) * (γ * (blockLength κ γ : ℝ) ^ 5) := by
      dsimp only [C₂, D₀, B₀]
      ring
    rw [heq]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hC₂ hγ.le) ENNReal.toReal_nonneg) hγh5
  have hHG (ω : ℤ → ShellField d) : H ω = F ω + G ω := by
    let ι := Σ i : I, pairCells d n L' i.1
    let : Fintype ι := @Fintype.ofFinite ι (finite_pairCellSigma d n L' L m)
    dsimp only [H, F, G, Pmean, μ]
    simp only [pairCellAvg_eq_sum, matInner, Matrix.mul_sub, Matrix.trace_sub, Finset.sum_sub_distrib,
      sub_div, sub_add_cancel]
  have hTotal := decor_add_mean hF.1 hG hHG hF.2 hGbound' hp₀
  have hCmax : (C₁ + C₂) * 2 ≤ max 1 (2 * (C₁ + C₂)) := by
    rw [mul_comm]
    exact le_max_right _ _
  refine ⟨hF.1, hF.2.trans ?_, hTotal.1, hTotal.2.trans ?_⟩
  · simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right
      (show C₁ ≤ max 1 (2 * (C₁ + C₂)) by linarith only [hC₁, hC₂, hCmax]) hCS
  · rw [show p * (C₁ * γ * S + C₂ * γ * S) = (p * (C₁ + C₂)) * (γ * S) by ring]
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hp₂ (add_nonneg hC₁ hC₂)).trans (le_max_right 1 _)) hCS

end AnomalousScaling.Decor
