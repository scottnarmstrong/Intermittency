module

public import AZCondensed.Maximal.FunctionB.AffineMeasurable
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Maximal.FunctionB.ForcedMoments
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.CubeCarrier
import Algsuperdiff.Section5.Support.SolutionScaling
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy

import AZCondensed.Maximal.FunctionB.ForcedMomentAssembly

/-! # Affine-data gradient moments at the interior and top scales. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem affine_sizeDelta_zero (M : ABKModel d) (i : ℤ) (Q : Set (Vec d)) :
    sizeDelta M i Q (0 : VectorL2 Q) = 0 := by
  have H : holderHalfSeminorm Q (0 : VectorL2 Q) = 0 := by
    unfold holderHalfSeminorm
    apply le_antisymm _ zero_le
    refine iInf_le_of_le 0 (iInf_le_of_le (Lp.coeFn_zero ..).symm ?_)
    simp only [Pi.zero_apply, sub_self, Book.Ch02.vecNorm, WithLp.toLp_zero,
      norm_zero, zero_div, ENNReal.ofReal_zero]
    exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl
  rw [sizeDelta, H, mul_zero]

private theorem affine_near_top_volume_le {z x : Vec d} {m i : ℤ}
    (hsub : cube x i ⊆ cube z m) (hi : m - i ≤ 2)
    (u : H1Function (cube z m)) :
    vectorNormalizedL2On (cube x i) u.grad ≤
      (3 ^ (2 * d) + 1 : ℝ) * vectorNormalizedL2On (cube z m) u.grad := by
  have hs : (0 : ℝ) < (volume (cube x i)).toReal := by rw [Prelim.volume_cube_toReal]; positivity
  have hw : (0 : ℝ) < (volume (cube z m)).toReal := by rw [Prelim.volume_cube_toReal]; positivity
  have h := vectorNormalizedL2On_le_of_subset hsub hw hs
    (memHilbertVectorL2_hilbertifyVecField u.grad_memVectorL2)
  have hc : Real.sqrt ((volume (cube z m)).toReal / (volume (cube x i)).toReal) ≤ 3 ^ (2 * d) + 1 := by
    have hr : (volume (cube z m)).toReal / (volume (cube x i)).toReal ≤ 3 ^ (2 * d) := by
      rw [Prelim.volume_cube_toReal, Prelim.volume_cube_toReal, ← div_pow,
        ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), pow_mul]
      exact pow_le_pow_left₀ (by positivity)
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hi) _
    have ht : 1 ≤ (3 : ℝ) ^ (2 * d) := one_le_pow₀ (by norm_num)
    exact (Real.sqrt_le_sqrt hr).trans ((Real.sqrt_le_iff.2
      ⟨by positivity, by nlinarith only [ht, sq_nonneg ((3 : ℝ) ^ (2 * d))]⟩))
  exact h.trans (mul_le_mul_of_nonneg_right hc (normalizedL2On_nonneg _ _))

/-- Section 7 (affine energy). The gradient moment of the affine solution is bounded by the slope
moment, including on the adjacent scales and the whole parent cube. -/
theorem affine_cube_gradient_moment_le_of_inputs
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_local_forced_energy :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∀ A : ℝ, 1 ≤ A →
      ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z₀ x : Vec d) (m₀ j : ℤ), x ∈ cube z₀ (m₀ - 2) →
      3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
      let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
      let μ := M.P.toMeasure.completion
      let W := cube z₀ m₀
      ∀ (u : Ω → H1Function W) (G : Ω → VectorL2 W),
      let U := fun ω : Ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) (u ω).grad)
      let N := fun ω : Ω ↦ normalizedSize M m₀ W (u ω) (G ω)
      AEMeasurable U μ → AEMeasurable N μ →
      (∀ᵐ ω ∂μ, IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) W (u ω) (G ω)) →
      lintegralRootMoment μ (4 * q / 3) U ≤ ENNReal.ofReal K * lintegralRootMoment μ (2 * q) N ∧
      lintegralRootMoment μ q U ≤ ENNReal.ofReal K * lintegralRootMoment μ (2 * q) N)
    (l_max_elementary :
      ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
        IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
        ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
        let W := cube y j
        let F := harmonicCubeFun M y j ω ξ
        ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
          ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
        oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
          C * Book.Ch02.vecNorm ξ *
            min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j)))
    (e_local_cell_energy :
      ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ ξ : Vec d,
        ∃ ha : IsUniformlyElliptic (cube y n) a,
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n)
          (solutionGrad (cube y n) ⟨(Model.cube_isDomain y n).1, (Model.cube_isDomain y n).2.1⟩ a ha ξ 0) ≤
          (1 + Real.sqrt (2 * homogenizationAtom (cube y n) a σ)) * Book.Ch02.vecNorm ξ)
    (e_diffusivity :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ l l' : ℤ, l ≤ l' →
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
          2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ ∧
        (1 / 2 : ℝ) * sigmaBar M l ≤ sigmaBar M l' ∧
        sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' - l : ℤ) : ℝ)) * sigmaBar M l)
    (e_errors_normalized :
      2 ≤ d → ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal
          (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))
    (e_local_inherit :
      ∀ (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
        (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
        (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
        (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
        (_hs : 0 < s) (_hst : s ≤ t)
        (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
        let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
        Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
          homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
          homogenizationError y l s a σ ≤
            (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), 0 ≤ m₀ - j →
    ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    (x ∈ cube z₀ (m₀ - 2) ∧ j < m₀ ∨ x = z₀ ∧ j = m₀) →
    ∀ (η : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → Vec d),
    AEMeasurable η M.P.toMeasure.completion →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    lintegralRootMoment M.P.toMeasure.completion (4 * q / 3) (fun ω ↦ ENNReal.ofReal
      (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) (harmonicCubeGrad M z₀ m₀ ω (η ω)))) ≤
      ENNReal.ofReal C * lintegralRootMoment M.P.toMeasure.completion (2 * q)
        (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) := by
  obtain ⟨C₀, hC₀, HF⟩ := e_local_forced_energy
  obtain ⟨_, _, δ₁, hδ₁, Haff⟩ := l_max_elementary
  obtain ⟨_, _, Hdiff⟩ := e_diffusivity
  obtain ⟨_, δ₂, _, hδ₂, hδ₂₄, Hdiff⟩ := Hdiff cstar hcstar.1 hcstar.2
  obtain ⟨_, _, Herror⟩ := e_errors_normalized hd
  obtain ⟨B, δ₃, hB, hδ₃, _, Herror⟩ := Herror cstar hcstar.1 hcstar.2
  refine ⟨C₀, hC₀, ?_⟩
  intro A hA
  obtain ⟨K, δ, hK, hδ, hδC, HF⟩ := HF A hA
  let L : ℝ := 2 * (3 ^ (2 * d) + 1)
  let C := max 1 (max (K * Real.sqrt d) (L * (1 + 8 * B)))
  let δ₄ := (4 * A)⁻¹ ^ 2
  have hδ₄ : 0 < δ₄ := by positivity
  refine ⟨C, min δ (min δ₁ (min δ₂ (min δ₃ δ₄))), le_max_left _ _,
    by positivity, (min_le_left _ _).trans hδC, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR z₀ x m₀ j hj hgap hx η hη q hq hqA
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let μ := M.P.toMeasure.completion
  let : IsProbabilityMeasure μ := ⟨(Measure.completion_apply M.P.toMeasure _).trans measure_univ⟩
  let u := fun ω : Ω ↦ harmonicCubeSobolev M z₀ m₀ ω (η ω)
  let H := fun ω : Ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))
  let U := fun ω : Ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
    vectorNormalizedL2On (cube x j) (u ω).grad)
  have hγ₂ := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ₃ := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hγ₄ := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hγ' := hγ₂.trans hδ₂₄
  have hsub := local_cube_subset_of_centre hx
  have ⟨hm₀, hmU, _, _⟩ := affine_cube_quantities_aemeasurable M z₀ m₀ (cube x j) (Model.cube_isDomain x j).1 hsub j η hη
  have hU : AEMeasurable U μ := (hmU.const_mul _).ennreal_ofReal
  have hH : AEMeasurable H μ :=
    (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp_aemeasurable hη).ennreal_ofReal
  by_cases hi : 3 ≤ m₀ - j
  · have hx' : x ∈ cube z₀ (m₀ - 2) := hx.elim And.left (fun h ↦ False.elim (by omega))
    let N := fun ω : Ω ↦ normalizedSize M m₀ (cube z₀ m₀) (u ω) 0
    have hN : AEMeasurable N μ := by
      simpa only [N, normalizedSize, affine_sizeDelta_zero, add_zero] using hm₀.ennreal_ofReal
    have hN' : N ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal (Real.sqrt d) * H ω := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have he := (Haff γ M hM hR hγ (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
        z₀ m₀ (η ω) ω).1
      have h' := (le_add_right le_rfl).trans he
      rw [ENNReal.ofReal_mul (by positivity)] at h'
      dsimp only [N, normalizedSize]
      rw [affine_sizeDelta_zero, add_zero]
      exact h'
    have H₀ := (HF γ hγ (hsmall.trans (min_le_left _ _)) p hp hpr M hM hR z₀ x m₀ j hx' hi hgap
      q hq hqA u 0 hU hN (Filter.Eventually.of_forall fun ω ↦
        (Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_ae
          (Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z₀ m₀)))).2
          (harmonicCubeSobolev_isDivFormWeakSolutionOn M z₀ m₀ ω (η ω)))).1
    refine H₀.trans ?_
    have hN'' := (lintegralRootMoment_mono (by positivity : 0 ≤ 2 * q) hN').trans_eq
      (lintegralRootMoment_scale hH (ENNReal.ofReal (Real.sqrt d)) (by positivity : 0 < 2 * q))
    refine (mul_le_mul' le_rfl hN'').trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) le_rfl
  · have hj' : m₀ - j ≤ 2 := by omega
    let E := fun ω : ℤ → ShellField d ↦ homogenizationError z₀ m₀ (1 / 16) (coeffField M.nu m₀ ω) (sigmaBar M m₀)
    let e := fun ω : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure ↦ ENNReal.ofReal (E ω)
    have hE (ω : ℤ → ShellField d) : 0 ≤ E ω := Real.sqrt_nonneg _
    have hshift (ω : ℤ → ShellField d) : coarseShellAverage z₀ m₀ m₀ ω = 0 := by
      ext k l
      change volumeAverage (cube z₀ m₀) (fun y ↦ Cutoff.finiteShellIncrement ω (min m₀ m₀) m₀ y k l) = 0
      simp only [min_self, Cutoff.finiteShellIncrement_apply_entry, Finset.Ioc_self, Finset.sum_empty,
        volumeAverage, integral_zero, mul_zero]
    have hC1 : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
    have hEorder : 4 * q ≤ 3 * γ⁻¹ := local_four_mul_order_le hγ hγ' hC1 hA hp hq hqA hpr hγ₄
    obtain ⟨hem, hEbound⟩ := Herror γ hγ hγ₃ M hM hR z₀ m₀ m₀ (4 * q) (by linarith) hEorder
    simp only [hshift, min_self, sub_self, max_self, Int.cast_zero, neg_zero, zero_div,
      Real.rpow_zero, sub_zero] at hem hEbound
    obtain ⟨he, heqE⟩ := lintegralRootMoment_completion M.P.toMeasure hem.ennreal_ofReal (4 * q)
    have heM : lintegralRootMoment μ (4 * q) e ≤ ENNReal.ofReal (4 * B) := by
      rw [heqE]
      refine hEbound.trans (ENNReal.ofReal_le_ofReal ?_)
      have h₁ : Real.sqrt (4 * q * γ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by
        rw [← div_eq_mul_inv] at hEorder
        linarith only [(le_div_iff₀ hγ).1 hEorder]⟩
      have h₂ : Real.sqrt γ ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
      calc
        _ ≤ B * 2 * 2 := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by linarith))
          (by linarith only [h₂]) (by positivity) (by positivity)
        _ = _ := by ring
    let F := fun ω ↦ 1 + 2 * e ω
    have hF : AEMeasurable F μ := (he.const_mul _).const_add _
    have hFM : lintegralRootMoment μ (4 * q) F ≤ ENNReal.ofReal (1 + 8 * B) := by
      have H' := ENNReal.lintegral_Lp_add_le (aemeasurable_const (b := (1 : ℝ≥0∞)))
        (he.const_mul (2 : ℝ≥0∞))
        (by linarith : 1 ≤ 4 * q)
      simp only [ENNReal.one_rpow, lintegral_one, measure_univ] at H'
      refine H'.trans ?_
      change 1 + lintegralRootMoment μ (4 * q) (fun ω : Ω ↦ 2 * e ω) ≤ _
      rw [lintegralRootMoment_scale (μ := μ) (f := e) he 2 (show 0 < 4 * q by positivity),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        show 8 * B = 2 * (4 * B) by ring, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
      exact add_le_add_right (mul_le_mul' le_rfl heM) _
    have hpointReal (ω : Ω) :
        Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x j) (u ω).grad ≤
          L * ((1 + 2 * E ω) * Book.Ch02.vecNorm (η ω)) := by
      -- The full-cube energy is used here, followed by the bounded volume and diffusivity ratios.
      let a := coeffField M.nu m₀ ω
      let σ := sigmaBar M m₀
      have hσ : 0 < σ := (Annealed.sigmaBar M m₀).2
      have hjσ : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
      have ha := coeffField_isUniformlyElliptic M.nu_pos m₀ ω (Model.cube_isDomain z₀ m₀).2.1
      have hs (y : Vec d) := (Model.shell_series_ae M).2 ω m₀ |>.2 y
      have hsym : ∀ᵐ y ∂volume.restrict (cube z₀ m₀), a y + matTranspose (a y) = (2 * M.nu) • (1 : Mat d) := by
        refine ae_of_all _ fun y ↦ ?_
        have H' := hs y
        rw [symmPart_eq_smul_add_transpose] at H'
        have H'' := congrArg (fun T : Mat d ↦ (2 : ℝ) • T) H'
        norm_num [smul_smul] at H''
        exact H''
      obtain ⟨_, hcell⟩ := e_local_cell_energy z₀ m₀ M.nu σ M.nu_pos hσ a ha.1 hsym (η ω)
      have hzero : (0 : Fin d → ℤ) ∈ cellIndex d m₀ m₀ := by
        change (3 : ℝ) ^ m₀ • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) ∈
          openCubeSet (originCube d m₀)
        rw [show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) from
          funext fun _ ↦ Int.cast_zero, smul_zero, mem_openCubeSet_originCube_iff]
        simp only [Pi.zero_apply]
        have hp : (0 : ℝ) < 3 ^ m₀ := by positivity
        exact fun _ ↦ ⟨by linarith only [hp], by linarith only [hp]⟩
      have hatom := (e_local_inherit z₀ m₀ m₀ le_rfl 0 hzero a ha M.nu σ (1 / 16) (1 / 16)
        M.nu_pos hσ (by norm_num) le_rfl (ae_of_all _ hs)).1
      have hz : (3 : ℝ) ^ m₀ • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
        rw [show (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) from
          funext fun _ ↦ Int.cast_zero, smul_zero]
      rw [hz, add_zero] at hatom
      have hatom' : Real.sqrt (2 * homogenizationAtom (cube z₀ m₀) a σ) ≤ 2 * E ω := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine (mul_le_mul_of_nonneg_left hatom (Real.sqrt_nonneg _)).trans ?_
        exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (hE ω)
      have hratio := (Hdiff γ hγ hγ₂ M hM hR j m₀ (by omega)).2.2
      have hσcomp : σ ≤ 4 * sigmaBar M j := by
        have he : (3 : ℝ) ^ (γ * ((m₀ - j : ℤ) : ℝ)) ≤ 2 := by
          refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (z := 1 / 2) ?_).trans ?_
          · have htwo : ((m₀ - j : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hj'
            nlinarith only [mul_le_mul_of_nonneg_left htwo hγ.le, hγ']
          · rw [← Real.sqrt_eq_rpow]
            exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
        exact hratio.trans (by linarith only [mul_le_mul_of_nonneg_right he hjσ.le])
      have hfrac : Real.sqrt (M.nu / sigmaBar M j) ≤ 2 * Real.sqrt (M.nu / σ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        rw [← mul_div_assoc, div_le_div_iff₀ hjσ hσ]
        linarith only [mul_le_mul_of_nonneg_left hσcomp M.nu_pos.le]
      calc
        _ ≤ (2 * Real.sqrt (M.nu / σ)) *
            ((3 ^ (2 * d) + 1) * vectorNormalizedL2On (cube z₀ m₀) (u ω).grad) :=
          mul_le_mul hfrac (affine_near_top_volume_le hsub hj' (u ω)) (Real.sqrt_nonneg _) (by positivity)
        _ = L * (Real.sqrt (M.nu / σ) * vectorNormalizedL2On (cube z₀ m₀) (u ω).grad) := by
          dsimp only [L]; ring
        _ ≤ L * ((1 + Real.sqrt (2 * homogenizationAtom (cube z₀ m₀) a σ)) *
            Book.Ch02.vecNorm (η ω)) := mul_le_mul_of_nonneg_left hcell (by positivity)
        _ ≤ L * ((1 + 2 * E ω) * Book.Ch02.vecNorm (η ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (add_le_add_right hatom' 1) (Book.Ch02.vecNorm_nonneg _)) (by positivity)
    have hpoint : U ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal L * (F ω * H ω) := by
      refine Filter.Eventually.of_forall fun ω ↦ (ENNReal.ofReal_le_ofReal (hpointReal ω)).trans_eq ?_
      have hE₀ := hE ω
      have hηE : 0 ≤ 1 + 2 * E ω := by positivity
      rw [ENNReal.ofReal_mul (show 0 ≤ L by positivity), ENNReal.ofReal_mul hηE]
      dsimp only [F, H, e]
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul (p := 2) (q := E ω) (by norm_num), ENNReal.ofReal_ofNat]
    have HP := lintegralRootMoment_mul_le hF hH (r := 4 * q / 3) (s := 4 * q) (t := 2 * q)
      (by positivity) (by positivity) (by positivity) (by field_simp; norm_num)
    refine (lintegralRootMoment_mono (by positivity) hpoint).trans ?_
    rw [lintegralRootMoment_scale (f := fun ω ↦ F ω * H ω) (by exact hF.mul hH) _ (by positivity)]
    refine (mul_le_mul' le_rfl (HP.trans (mul_le_mul' hFM le_rfl))).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) le_rfl

end AZCondensed.Maximal
