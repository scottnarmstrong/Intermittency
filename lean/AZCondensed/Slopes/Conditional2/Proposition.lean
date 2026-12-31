module

public import AZCondensed.Slopes.Conditional2.Shells
public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.twoLevelSigma
public import AZCondensed.Frozen.Defs.sigmaLE
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Slopes.Conditional2.WeightedMoments
import AZCondensed.Slopes.Conditional.WeightedError
import AZCondensed.Slopes.Conditional.Density
import AZCondensed.Model.Law.Completion
import AZCondensed.Slopes.Conditional.Absorption
import AZCondensed.Slopes.Conditional.Ladder
import AZCondensed.Slopes.SecondRemainder.Geometry
import AZCondensed.Slopes.SecondRemainder.TiltMoment
import AZCondensed.Model.Obs2.Measurable
import all AZCondensed.Model.Meas.Pullback -- for the localShellSigma equation
import AZCondensed.Model.Meas.Observation
import AZCondensed.Local.Localized.Observation
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.TwoLevel.StartupB.History
import AZCondensed.Induction.Step2.ObservationMoment
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The linear slope and the nonlinear defect under the observation weight -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem latticeSlopeCenter_mem_cube {l m : ℤ} (hl : l ≤ m)
    {a : Fin d → ℤ} (ha : a ∈ cellIndex d l m) :
    triadicLatticePoint l a ∈ cube (0 : Vec d) m := by
  apply Prelim.mem_cube_iff_coord.2
  intro i
  have hn := norm_le_pi_norm (triadicLatticePoint l a) i
  have hm := Prelim.latticePoint_margin hl ha
  have hp : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hn ⊢
  linarith only [hn, hm, hp]

private theorem normalized_observation_weight (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M)
    (n c : ℤ) (hc : n + 2 ≤ c) (p : ℝ) (hp : 2 ≤ p)
    (hpmax : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (a : Fin d → ℤ)
    (hpos : 0 < observationMoment M n e' obs p c 0)
    (hfin : observationMoment M n e' obs p c 0 < ⊤) :
    let z := triadicLatticePoint (c - 2) a
    let Z := observationTilt M n e' obs p z c
    (∀ ω, 0 ≤ Z ω) ∧ Measurable[sigmaLE M c] Z ∧
      Integrable Z M.P.toMeasure ∧ (∫ ω, Z ω ∂M.P.toMeasure) = 1 ∧
      Indep (MeasurableSpace.comap Z inferInstance)
        (Cutoff.shellIndexSigma (Set.Ioi c)) M.P.toMeasure := by
  classical
  intro z Z
  let Ω := ℤ → ShellField d
  let μ := M.P.toMeasure
  let S := observationMoment M n e' obs p c 0
  let F : Ω → ℝ := fun ω ↦ latticeAverage z n (c - 2) (fun y ↦
    vecNorm (observationVector M n e' obs z c y ω) ^ p)
  have hσ : Model.localShellSigma M c (cube z c) ≤ sigmaLE M c := by
    unfold Model.localShellSigma sigmaLE
    apply sup_le_sup _ le_rfl
    refine iSup₂_le fun (k : ℤ) hk ↦ iSup₂_le fun (x : Vec d) _ ↦ ?_
    have H := Cutoff.measurable_shellCoordinate_shellIndexSigma (d := d) (I := Set.Iic c) (k := k) hk
    exact ((ShellField.continuous_eval x).measurable.comp H).comap_le
  have hV (b : Fin d → ℤ) (hb : b ∈ cellIndex d n (c - 2)) :
      Measurable[Model.localShellSigma M c (cube z c)] (observationVector M n e' obs z c (z + triadicLatticePoint n b)) := by
    let y := z + triadicLatticePoint n b
    have hy : y ∈ Set.range (triadicLatticePoint n) := by
      rw [← Prelim.range_latticePoint_add_eq (show n ≤ c - 2 by omega) a]
      exact ⟨b, rfl⟩
    obtain ⟨t, ht⟩ := hy
    have hyz : y ∈ cube z (c - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
    have H := Model.observationVectors_measurable M n c z y e' hc ⟨a, rfl⟩ ⟨t, ht.symm⟩ hyz
    cases obs with
    | none => exact H.1
    | some rv =>
      let _ : MeasurableSpace Ω := Model.localShellSigma M c (cube z c)
      let υ : cube (0 : Vec d) 0 := ⟨rv.val.2, rv.2.2.2⟩
      have hmap : Measurable (fun ω : Ω ↦ (ω, υ)) := measurable_id.prodMk measurable_const
      have H' := H.2 he' rv.val.1 rv.2.1 rv.2.2.1
      have H'' := H'.comp hmap
      exact H''
  have hs : (cellIndex d n (c - 2)).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex (by omega : n ≤ c - 2)]; positivity)
  have hFm : Measurable[sigmaLE M c] F := by
    let _ := sigmaLE M c
    unfold F latticeAverage
    simp_rw [finsum_mem_eq_finite_toFinset_sum _ hs]
    refine (Finset.measurable_sum _ fun b hb ↦ ?_).div_const _
    have H := (hV b (hs.mem_toFinset.1 hb)).mono hσ le_rfl
    exact ((MeasurableEquiv.toLp 2 (Vec d)).measurable.comp H).norm.pow_const p
  have hFae : AEMeasurable F μ :=
    (show NullMeasurable F μ from hFm.mono (sigmaLE_le_completed M c) le_rfl).aemeasurable
  have hSn : 0 < S.toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hFmean : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) = S :=
    (Induction.observationMoment_eq_at_lattice_center M hM hR n c hc p hp hpmax e' he' obs a).1
  have hZm : Measurable[sigmaLE M c] Z := hFm.div_const _
  have hZ₀ : ∀ ω, 0 ≤ Z ω := observationTilt_nonneg M n e' obs p z c
  have hZae : AEMeasurable Z μ := hFae.div_const _
  have hZmean : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1 := by
    change (∫⁻ ω, ENNReal.ofReal (F ω / S.toReal) ∂μ) = _
    have hdiv (ω : Ω) : ENNReal.ofReal (F ω / S.toReal) = ENNReal.ofReal (F ω) * S⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hSn, ENNReal.ofReal_toReal (show S ≠ ⊤ from hfin.ne), div_eq_mul_inv]
    simp_rw [hdiv]
    rw [lintegral_mul_const'' _ hFae.ennreal_ofReal, hFmean, ENNReal.mul_inv_cancel hpos.ne' hfin.ne]
  have hZi : Integrable Z μ :=
    ⟨hZae.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hZ₀)).2
      (by rw [hZmean]; exact ENNReal.one_lt_top)⟩
  refine ⟨hZ₀, hZm, hZi, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hZ₀) hZi.1, hZmean, ENNReal.toReal_one]
  · have H := Cutoff.indep_shellIndexSigma_of_disjoint M (I := Set.Iic c) (J := Set.Ioi c)
      (Set.disjoint_left.2 fun _ h₁ h₂ ↦ (not_lt_of_ge (Set.mem_Iic.1 h₁)) (Set.mem_Ioi.1 h₂))
    have H' := indep_ambientCompletion H
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left H' (show _ ≤ sigmaLE M c from hZm.comap_le)) le_sup_left

private theorem weighted_linear_moment_le (M : ABKModel d) (m L c : ℤ) (z z' : Vec d)
    [NeZero d] {Z : (ℤ → ShellField d) → ℝ}
    (hZ₀ : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z M.P.toMeasure)
    (hZ₁ : ∫ ω, Z ω ∂M.P.toMeasure = 1)
    (hInd : Indep (MeasurableSpace.comap Z inferInstance)
      (Cutoff.shellIndexSigma (Set.Ioi c)) M.P.toMeasure)
    (hlin : ∀ ω, twoLevelSigmaLin M m L c z z' ω =
      ∑ r ∈ Finset.Ioc c m, linearSlopeShell M m L c z z' r (ω r))
    (hS : ∀ r ∈ Finset.Ioc c m, Measurable (linearSlopeShell M m L c z z' r))
    {q : ℝ} (hq : 1 ≤ q) {B : ℝ}
    (hB : ∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω : ℤ → ShellField d ↦
      matrixOperatorNorm (linearSlopeShell M m L c z z' r (ω r))) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal B) :
    (∫⁻ ω, ENNReal.ofReal (1 + Z ω) *
      (ENNReal.ofReal (matrixOperatorNorm (twoLevelSigmaLin M m L c z z' ω))) ^ q
        ∂M.P.toMeasure) ^ (1 / q) ≤ ENNReal.ofReal (2 * B) := by
  let μ := M.P.toMeasure
  let W := fun ω ↦ ENNReal.ofReal (1 + Z ω)
  let X (r : ℤ) := fun ω : ℤ → ShellField d ↦ linearSlopeShell M m L c z z' r (ω r)
  have hWm : AEMeasurable W μ := (aemeasurable_const.add hZi.aemeasurable).ennreal_ofReal
  have hW₂ : ∫⁻ ω, W ω ∂μ = 2 := by
    have H : Integrable (fun ω ↦ 1 + Z ω) μ := (integrable_const (1 : ℝ)).add hZi
    have he : (∫ ω, 1 + Z ω ∂μ) = 2 := by
      have h := integral_add (f := fun _ : ℤ → ShellField d ↦ (1 : ℝ))
        (integrable_const _ (μ := μ)) hZi
      simp only [integral_const, smul_eq_mul, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_mul] at h
      rw [h, hZ₁]
      norm_num
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ 1 + Z ω := ae_of_all _ fun ω ↦ by linarith [hZ₀ ω]
    exact (ofReal_integral_eq_lintegral_ofReal H hnn).symm.trans (by rw [he, ENNReal.ofReal_ofNat])
  have hX r (hr : r ∈ Finset.Ioc c m) : Measurable (X r) :=
    (hS r hr).comp (ShellField.measurable_shellCoordinate r)
  have hXI r (hr : r ∈ Finset.Ioc c m) : IndepFun W (X r) μ := by
    have hXm : Measurable[Cutoff.shellIndexSigma (Set.Ioi c)] (X r) :=
      (hS r hr).comp (Cutoff.measurable_shellCoordinate_shellIndexSigma (Finset.mem_Ioc.1 hr).1)
    have hZX : IndepFun Z (X r) μ := indep_of_indep_of_le_right hInd hXm.comap_le
    exact hZX.comp (measurable_const.add measurable_id).ennreal_ofReal measurable_id
  simp_rw [hlin]
  refine (weightedMatrix_sum_moment_le hWm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    hq (Finset.Ioc c m) X (fun r hr ↦ (hX r hr).aemeasurable)).trans ?_
  calc
    _ ≤ ∑ r ∈ Finset.Ioc c m, 2 * eLpNorm (fun ω ↦ matrixOperatorNorm (X r ω)) (ENNReal.ofReal q) μ :=
      Finset.sum_le_sum fun r hr ↦ weightedMatrix_moment_le_two_mul_eLpNorm
        hWm hW₂ (hX r hr).aemeasurable (hXI r hr) hq
    _ = 2 * ∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω ↦ matrixOperatorNorm (X r ω)) (ENNReal.ofReal q) μ :=
      (Finset.mul_sum ..).symm
    _ ≤ ENNReal.ofReal (2 * B) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl hB

/-- Proposition 8.2. The linear slope splits into centred single-shell contributions with a summable
moment bound. Under the history assumption the observation weight preserves the slope bound and
controls the quadratic moment of the defect. -/
theorem conditional_slope_moments_of_inputs (d : ℕ) (hd : 2 ≤ d) [NeZero d]
    (fresh_tensor_eq_sum_one_shell_tensor : ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
        (fun x ↦ (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
      Continuous (freshTensorAt M z m g ω) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
      (∀ x : cube z m, freshTensorAt M z m g ω x =
        (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (p_two_level :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    AEMeasurable D M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))))
    (p_maximal_function : ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ , 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-(1 / 2 : ℝ)) →
      Real.sqrt (p * γ) ≤ (γ / blockLength γ) ^ (1 / 4 : ℝ) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ,
      let g := ladderScale g₀ (blockLength γ)
      let S := fun m ↦ observationMoment M n e' obs p m 0
      let R := maximalAverage M n e' obs p
      let μ := M.P.toMeasure.completion
      (∀ (m : ℤ) (y : Fin d → ℤ), n + 2 ≤ m → AEMeasurable (R m y) μ) ∧
      (⨆ a : Fin (k + 1), (∫⁻ ω, (R (g a) 0 ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p))) ≤
        ENNReal.ofReal C * max 1 (⨆ a : Fin (k + 1), (S (g a)) ^ (1 / p)) ∧
      (maximalHistory S n g₀ (blockLength γ) k →
        ∀ (y : Fin d → ℤ) (X : (ℤ → ShellField d) → ℝ), AEMeasurable X μ →
          (∀ᵐ ω ∂μ, 0 ≤ X ω) →
          (∫⁻ ω, (ENNReal.ofReal (X ω) * R (g k) y ω) ^ p ∂μ) ^ (1 / p) ≤
            (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ∧
          (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (∫⁻ ω, (R (g k) y ω) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal C * (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ (2 * p) ∂μ) ^ (1 / (2 * p)) *
              (S (g k)) ^ (1 / p))) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ m L c : ℤ,
    (∃ i : ℕ, scales[i]? = some m ∧ scales[i + 1]? = some L ∧ scales[i + 2]? = some c) →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let P := M.P.toMeasure
    let U := twoLevelSigmaLin M m L c z z'
    let X := twoLevelSigma M m L c z z'
    let W := fun ω ↦ ENNReal.ofReal (1 + observationTilt M n e' obs p z' c ω)
    let G := linearSlopeShell M m L c z z'
    (∀ ω, U ω = ∑ r ∈ Finset.Ioc c m, G r (ω r)) ∧
    (∀ r ∈ Finset.Ioc c m, Measurable (G r) ∧ Integrable (fun ω ↦ G r (ω r)) P ∧
      (∫ ω, G r (ω r) ∂P) = 0) ∧
    (∀ q : ℝ, 1 ≤ q →
      (∑ r ∈ Finset.Ioc c m, eLpNorm (fun ω ↦ matrixOperatorNorm (G r (ω r)))
        (ENNReal.ofReal q) P) ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
    (maximalHistory S n g₀ (blockLength γ) (k - 1) →
      (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        (∫⁻ ω, W ω * (ENNReal.ofReal (matrixOperatorNorm (X ω))) ^ q ∂P) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
      (∫⁻ ω, W ω * (ENNReal.ofReal (matrixOperatorNorm (X ω - U ω))) ^ (2 : ℝ) ∂P) ^
          (1 / (2 : ℝ)) ≤ ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p)) ∧
      C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) ≤ C * Real.sqrt (γ / blockLength γ)) := by
  have Haff (cstar : ℝ) := affine_data_bounds_of_inputs d homogenizationError_subcube_bounds cstar
    dirichlet_map_linear_measurable
  have Hmeans := affine_observation_average_bounds_of_inputs (d := d)
    (fun N n j z y e ξ hm hz hy hyz obs he ω ↦
      Model.observationVector_dot N n j hm z y e hz hy hyz obs
        (fun ho ↦ by rw [← vecNorm_sq_eq_vecNormSq, he ho, one_pow]) ω ξ)
  have e_mean_insert (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :=
    observationTilt_secondMoment_of_inputs d hd cstar Hmeans (Haff cstar) (p_maximal_function cstar hcstar)
      TwoLevel.maximalHistory_at_third_scale
  obtain ⟨Jw, hJw, Hw⟩ := observationTilt_slope_error_of_inputs d hd p_two_level e_mean_insert
  obtain ⟨Jm, hJm, Hm⟩ := p_two_level
  refine ⟨max Jw Jm, hJw.trans (le_max_left ..), ?_⟩
  intro J hJ cstar hcstar
  have hJ64 := hJw.trans ((le_max_left ..).trans hJ)
  obtain ⟨K, hK, C₁, hC₁, δ₁, hδ₁, _, H₁⟩ :=
    linearSlope_shell_moments_of_inputs fresh_tensor_eq_sum_one_shell_tensor hd J hJ64 cstar hcstar
  obtain ⟨C₂, hC₂, D, δ₂, hD, hδ₂, _, H₂⟩ := Hw J ((le_max_left ..).trans hJ) cstar hcstar
  obtain ⟨C₃, hC₃, H₃⟩ := Hm J ((le_max_right ..).trans hJ) cstar hcstar
  obtain ⟨_, δ₃, _, hδ₃, _, H₃⟩ := H₃ 1 le_rfl
  obtain ⟨δ, hδ, hδ₄, Hδ⟩ := exists_slope_error_absorption
  let C₀ := max C₁ (max C₂ C₃)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hC₁.trans (le_max_left ..)
  have hc₀' : 256 ≤ C₀ := (le_max_left ..).trans hC₀
  have hc₀ : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le hc₀'
  have hc₁ : 0 < C₁ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hC₁)
  have hc₂ : 0 < C₂ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hC₂)
  have hc₃ : 0 < C₃ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left ..).trans hC₃)
  let γ₀ := min (min δ₁ δ₂) (min δ₃ (min δ C₀⁻¹))
  let C := 2 * K + 2 * D
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C₀, hC₀, C, γ₀, hC,
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (lt_min hδ (inv_pos.mpr hc₀))),
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)), ?_⟩
  intro γ hγ hγmax p hp hpγ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk S scales m L c htriple a ha b hb z z' P U X W G
  have hγδ : γ ≤ δ := hγmax.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hγ₄ : γ ≤ 1 / 4 := hγδ.trans hδ₄
  have hh : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hh₁ : (1 : ℝ) ≤ blockLength γ := by exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have htriple' := htriple
  obtain ⟨i, hm, hL, hc⟩ := htriple'
  obtain ⟨hnc, hmL, hLc, hmc⟩ :=
    threeScaleLadder_triple_bounds hγ hγ₄ n g₀ hg₀ hg₁ J k hJ64 hk i hm hL hc
  have hLc' : c ≤ L := by
    have hJh : 0 ≤ (J : ℤ) * blockLength γ := mul_nonneg (by positivity) hh.le
    omega
  have hz : z ∈ cube (0 : Vec d) (m - 2) := latticeSlopeCenter_mem_cube (by omega) ha
  have hz' : z' ∈ cube z (L - 2) := by
    have hv := latticeSlopeCenter_mem_cube (show c - 2 ≤ L - 2 by omega) hb
    rw [cube, zero_vadd] at hv
    exact Set.mem_vadd_set.2 ⟨_, hv, rfl⟩
  have hγ₁ : γ ≤ δ₁ := hγmax.trans ((min_le_left ..).trans (min_le_left ..))
  have hp₁ := hpγ.trans (inv_anti₀ hc₁ (le_max_left _ _))
  obtain ⟨hU, hG, hsum⟩ := H₁ γ hγ hγ₁ p hp hp₁ M hM hR m L c hmL hLc hmc z z' hz hz'
  refine ⟨hU, hG, fun q hq ↦ (hsum q hq).trans (ENNReal.ofReal_le_ofReal (by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    dsimp only [C]
    linarith)), ?_⟩
  intro hhist
  let Z := observationTilt M n e' obs p z' c
  have hpmax : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hprod := mul_pos hγ (Int.cast_pos.2 hh)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hprod.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hprod)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hprod.le, ← mul_assoc, one_pow]
    exact hpγ.trans (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 256).trans hc₀'))
  have hza : z' ∈ Set.range (triadicLatticePoint (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq (show c - 2 ≤ L - 2 by omega) a]
    exact ⟨b, rfl⟩
  obtain ⟨az, haz⟩ := hza
  obtain ⟨_, hpos, hfin⟩ := threeScaleLadder_moment_pos_finite hh hg₁ hJ64 hc hhist
  have ht := normalized_observation_weight M hM hR n c hnc p hp hpmax e' he' obs az hpos hfin
  have ht' : (∀ ω, 0 ≤ Z ω) ∧ Measurable[sigmaLE M c] Z ∧ Integrable Z P ∧
      (∫ ω, Z ω ∂P) = 1 ∧ Indep (MeasurableSpace.comap Z inferInstance)
        (Cutoff.shellIndexSigma (Set.Ioi c)) P := by
    simpa only [haz, Z, P] using ht
  obtain ⟨hZ₀, hZm, hZi, hZ₁, hInd⟩ := ht'
  have hp₂ := hpγ.trans (inv_anti₀ hc₂ ((le_max_left ..).trans (le_max_right ..)))
  have hp₃ := hpγ.trans (inv_anti₀ hc₃ ((le_max_right ..).trans (le_max_right ..)))
  have hγ₂ : γ ≤ δ₂ := hγmax.trans ((min_le_left ..).trans (min_le_right ..))
  have hγ₃ : γ ≤ δ₃ := hγmax.trans ((min_le_right ..).trans (min_le_left ..))
  have htilt (_ : maximalHistory S n g₀ (blockLength γ) (k - 1)) :
      Measurable[sigmaLE M c] Z ∧ Integrable Z P ∧ (∫ ω, Z ω ∂P) = 1 := ⟨hZm, hZi, hZ₁⟩
  have hErr := H₂ γ hγ hγ₂ p hp hp₂ M hM hR n e' he' obs g₀ hg₀ hg₁ k hk m L c htriple a ha b hb htilt hhist
  have hDmeas := (H₃ γ hγ hγ₃ p hp hp₃ M hM hR n m L c hnc hmL hLc hmc a ha b hb).1
  constructor
  · intro q hq hqp
    have hq₀ : 0 ≤ q := by linarith
    have hlin := weighted_linear_moment_le M m L c z z' hZ₀ hZi hZ₁ hInd hU
      (fun r hr ↦ (hG r hr).1) hq (hsum q hq)
    have hdef := (hErr q hq hqp).2.1.trans
      (ENNReal.ofReal_le_ofReal (hErr q hq hqp).2.2)
    let F (i : Fin 2) (ω : ℤ → ShellField d) := ![U ω, X ω - U ω] i
    have hF : ∀ i : Fin 2, AEMeasurable (F i) P := by
      have hUm : Measurable U := by
        rw [show U = (fun ω ↦ ∑ r ∈ Finset.Ioc c m, G r (ω r)) from funext hU]
        refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
        simp only [Matrix.sum_apply]
        exact Finset.measurable_sum _ fun r hr ↦ (measurable_pi_apply j).comp
          ((measurable_pi_apply i).comp ((hG r hr).1.comp (ShellField.measurable_shellCoordinate r)))
      intro i
      fin_cases i
      · exact hUm.aemeasurable
      · exact hDmeas
    have hsumF (ω : ℤ → ShellField d) : ∑ i : Fin 2, F i ω = X ω := by
      rw [Fin.sum_univ_two]
      change U ω + (X ω - U ω) = X ω
      abel
    have hW : AEMeasurable W P := (aemeasurable_const.add hZi.aemeasurable).ennreal_ofReal
    have htri := weightedMatrix_sum_moment_le hW (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
      hq Finset.univ F (fun a _ ↦ hF a)
    simp_rw [hsumF] at htri
    rw [Fin.sum_univ_two] at htri
    refine htri.trans ((add_le_add hlin hdef).trans ?_)
    have hN₁ : 0 ≤ 2 * (K * Real.sqrt (q * γ)) := by positivity
    have hN₂ : 0 ≤ D * Real.sqrt (q * γ / blockLength γ) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_add hN₁ hN₂]
    apply ENNReal.ofReal_le_ofReal
    have hb := Real.sqrt_le_sqrt (div_le_self (mul_nonneg hq₀ hγ.le) hh₁)
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ D by linarith),
      mul_nonneg (show 0 ≤ D by linarith) (Real.sqrt_nonneg (q * γ))]
  · have hq : (2 : ℝ) ≤ 4 * p := by linarith
    have hsqrt : Real.sqrt (p * 2) ≤ 2 * Real.sqrt p := by
      rw [Real.sqrt_mul (by linarith : 0 ≤ p)]
      calc
        _ ≤ Real.sqrt p * Real.sqrt 4 := by gcongr; norm_num
        _ = _ := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_comm]
    have hsmall := Hδ γ hγ hγδ p hp
      (hpγ.trans (by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 256) hc₀')) 1 le_rfl
    refine ⟨(hErr 2 (by norm_num) hq).2.1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
    · have hp0 : 0 ≤ p := by linarith
      have hpow : 0 ≤ (blockLength γ : ℝ) ^ 4 := by positivity
      have he : p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * 2) ≤
          2 * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) := by
        nlinarith only [mul_le_mul_of_nonneg_left hsqrt hpow, hp0]
      calc
        _ ≤ D * γ * (2 * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p)) := by gcongr
        _ = (2 * D) * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt p) := by ring
        _ ≤ _ := by dsimp only [C]; gcongr; linarith
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_one, one_mul] using hsmall) (by linarith)

end AZCondensed.Slopes
