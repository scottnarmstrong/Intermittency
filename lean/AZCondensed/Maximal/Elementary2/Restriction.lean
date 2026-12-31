module

public import AZCondensed.Defs.Interface.RestrictionForcing
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.affineSlope
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import AZCondensed.Prelim.Fractional.Norms
public import AZCondensed.Local.OneCube.Partition
public import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderSlope
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Maximal.Recursion.Witness
import AZCondensed.Maximal.Recursion.Excess
import AZCondensed.Maximal.Recursion.Remainder
import AZCondensed.Local.Localized.Regularity
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Homogenization.Inputs.CenteredShells
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Homogenization.Inputs.FluxCutoff
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.LocalCube2.Pythagoras
import AZCondensed.Slopes.SecondRemainder.Expectation
import Algsuperdiff.Section3.Provider.Disorder.CstarUpperBound

/-! # The restriction and affine approximation lemma

All child estimates and the moment bound use the same parent regularity
witness and the same restriction error sum.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Provider.Schauder
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem child_mem_inner_parent {y z : Vec d} {j : ℤ}
    (hz : z ∈ cube y (j - 2)) : z ∈ cube y (j - 1) := by
  rw [Prelim.mem_cube_iff_coord] at hz ⊢
  intro k
  exact (hz k).trans_le (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

private theorem child_inner_parent_subset (y : Vec d) (j : ℤ) :
    cube y (j - 1) ⊆ cube y j := by
  apply (Prelim.cube_subset_cube_iff (by omega) y y).2
  rw [sub_self, norm_zero, mul_zero, sub_nonneg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem child_gap {γ : ℝ} (hγ : 0 < γ) (hsmall : γ ≤ 1 / 9) :
    2 ≤ blockLength γ := by
  have hlog : Real.logb 3 γ ≤ -2 := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hγ).2
    rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
    exact hsmall
  rw [blockLength, Int.le_ceil_iff, abs_of_nonpos (by linarith : Real.logb 3 γ ≤ 0)]
  norm_num
  linarith

private theorem child_slope_le (z : Vec d) (i : ℤ) (u : Vec d → ℝ)
    (hmem : MemLp u 2 (volume.restrict (cube z i))) {B : ℝ} (hB : 0 ≤ B)
    (hosc : oscillationScaled i (cube z i) u ≤ B) :
    vecNorm (affineSlope z i u) ≤ 4 * B := by
  have hfit : affineSlope z i u = (affineMinimizerPair (cube z i) u).2 := by
    funext k
    rw [(Prelim.affineMinimizerPair_cube_formula z i _ hmem).2.1 k]
    change 12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ x in cube z i, u x * (x k - z k)) =
      12 * (3 : ℝ) ^ (-2 * i) * (_ * ∫ x in cube z i, (x k - z k) * u x)
    simp only [mul_comm (u _) (_ - _)]
  obtain ⟨hs₁, hs₂⟩ := Prelim.oscillationScaled_sq_eq_excess_add_affine z i u hmem
  have hsquare := hs₁.trans hs₂
  change oscillationScaled i (cube z i) u ^ 2 = affineExcessScaled i (cube z i) u ^ 2 +
      vecNormSq (affineMinimizerPair (cube z i) u).2 / 12 at hsquare
  rw [← hfit, ← vecNorm_sq_eq_vecNormSq] at hsquare
  apply (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1
  have how := (sq_le_sq₀ (oscillationScaled_nonneg i (cube z i) u) hB).2 hosc
  nlinarith only [hsquare, how, sq_nonneg (affineExcessScaled i (cube z i) u), sq_nonneg B]

private theorem child_holder_le (z : Vec d) (i : ℤ)
    (u : Vec d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hpoint : ∀ x ∈ cube z i, ∀ x' ∈ cube z i,
      (3 : ℝ) ^ (-(i : ℝ) / 2) * |u x - u x'| ≤ ‖x - x'‖ ^ (1 / 2 : ℝ) * B) :
    ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2)) *
      holderSeminormOn (cube z i) (1 / 2) u ≤ ENNReal.ofReal B := by
  let R := (3 : ℝ) ^ ((i : ℝ) / 2)
  have hR : 0 < R := by positivity
  have hscale : (3 : ℝ) ^ (-(i : ℝ) / 2) = R⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have hholder : holderSeminormOn (cube z i) (1 / 2) (u) ≤
      ENNReal.ofReal (R * B) := by
    apply (holderSeminormOn_le_ofReal_iff (mul_nonneg hR.le hB)).2
    intro x hx x' hx'
    have h := hpoint x hx x' hx'
    rw [hscale, ← div_eq_inv_mul, div_le_iff₀ hR] at h
    simpa only [Real.norm_eq_abs, mul_left_comm, mul_comm, mul_assoc] using h
  refine (mul_le_mul' le_rfl hholder).trans_eq ?_
  rw [hscale, ← ENNReal.ofReal_mul (inv_nonneg.2 hR.le), ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]

private theorem child_regular_terms (z : Vec d) (j i : ℤ) (hi : i < j)
    (u : Vec d → ℝ) (hmem : MemLp u 2 (volume.restrict (cube z i))) {B : ℝ} (hB : 0 ≤ B)
    (hosc : ∀ l : ℤ, i ≤ l → l < j → oscillationScaled l (cube z l) u ≤ B)
    (hpoint : ∀ x ∈ cube z i, ∀ x' ∈ cube z i,
      (3 : ℝ) ^ (-(i : ℝ) / 2) *
        |shrinkingAverageLimit u x - shrinkingAverageLimit u x'| ≤
          ‖x - x'‖ ^ (1 / 2 : ℝ) * B) :
    ENNReal.ofReal (vecNorm (affineSlope z i u)) +
      (⨆ l : {l : ℤ // i ≤ l ∧ l < j},
        ENNReal.ofReal (oscillationScaled l.1 (cube z l.1) u)) +
      ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2)) *
        holderSeminormOn (cube z i) (1 / 2) (shrinkingAverageLimit u) ≤
      ENNReal.ofReal (6 * B) := by
  have hslope := child_slope_le z i u hmem hB (hosc i le_rfl hi)
  have hh := child_holder_le z i (shrinkingAverageLimit u) hB hpoint
  have hsup : (⨆ l : {l : ℤ // i ≤ l ∧ l < j},
      ENNReal.ofReal (oscillationScaled l.1 (cube z l.1) u)) ≤ ENNReal.ofReal B :=
    iSup_le fun l ↦ ENNReal.ofReal_le_ofReal (hosc l.1 l.2.1 l.2.2)
  have he : ENNReal.ofReal (4 * B) + ENNReal.ofReal B + ENNReal.ofReal B = ENNReal.ofReal (6 * B) := by
    have h₄ : 0 ≤ 4 * B := by positivity
    rw [← ENNReal.ofReal_add h₄ hB, ← ENNReal.ofReal_add (add_nonneg h₄ hB) hB,
      show 4 * B + B + B = 6 * B by ring]
  exact (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hslope) hsup) hh).trans_eq he

private theorem child_error_aemeasurable (M : ABKModel d) (z : Vec d) {i j : ℤ} :
    AEMeasurable (restrictionErrorSum M z i j) M.P.toMeasure := by
  unfold restrictionErrorSum
  have h₁ := (measurable_finiteShellIncrement_derivativeLInf z i j).aemeasurable
    (μ := M.P.toMeasure)
  have h₂ := (measurable_finiteShellIncrement_secondDerivativeLInf z i j).aemeasurable
    (μ := M.P.toMeasure)
  have hE (l L : ℤ) (hlL : l ≤ L) :=
    (aemeasurable_centered_cutoff_error M z l L hlL (by norm_num : (0 : ℝ) < 1 / 16)).ennreal_ofReal
  have hzero (ω : ℤ → ShellField d) : coarseShellAverage z i i ω = 0 := by
    ext a b
    simp [coarseShellAverage, volumeAverageMat, volumeAverage]
  have hEi := hE i i le_rfl
  simp only [hzero, sub_zero] at hEi
  have hsum : AEMeasurable (fun ω : ℤ → ShellField d ↦
      ∑ l ∈ Finset.Ioc i (j - 1), ENNReal.ofReal ((3 : ℝ) ^ (-(l - i))) *
        ENNReal.ofReal (homogenizationError z l (1 / 16)
          (fun x ↦ coeffField M.nu j ω x - coarseShellAverage z l j ω) (sigmaBar M l)))
      M.P.toMeasure := by
    refine Finset.aemeasurable_fun_sum (Finset.Ioc i (j - 1)) ?_
    intro l hl
    exact aemeasurable_const.mul (hE l j (by have := (Finset.mem_Ioc.mp hl).2; omega))
  exact ((aemeasurable_const.mul
    ((aemeasurable_const.mul h₁).add (aemeasurable_const.mul h₂))).add hEi).add hsum

private theorem child_envelope_mono {γ C C' D : ℝ} {i j : ℤ}
    (hij : i ≤ j) (hC : 0 ≤ C) (hCC' : C ≤ C') (hD : 0 ≤ D) :
    ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D) ≤
      ENNReal.ofReal (C' * (3 : ℝ) ^ (C' * Real.sqrt γ * ((j : ℝ) - i)) * D) := by
  have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  have hC' := hC.trans hCC'
  gcongr
  norm_num

/-- Lemma 6.2. The moment, forcing, slope and remainder estimates are simultaneous with a single
D_W,V ((6.10), (6.11), (6.13)). -/
theorem exists_restriction_affine_approximation_of_inputs (d : ℕ) (cstar : ℝ)
    (e_local_inherit : ∀ {d : ℕ} (z : Vec d) (m l : ℤ) (_hlm : l ≤ m)
      (i : Fin d → ℤ) (_hi : i ∈ cellIndex d l m)
    (a : CoeffField d) (_ha : IsUniformlyElliptic (cube z m) a)
    (ν σ s t : ℝ) (_hν : 0 < ν) (_hσ : 0 < σ)
    (_hs : 0 < s) (_hst : s ≤ t)
    (_haSym : ∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)),
    let y := z + (3 : ℝ) ^ l • fun j ↦ (i j : ℝ)
    Real.sqrt (homogenizationAtom (cube y l) a σ) ≤ homogenizationError y l t a σ ∧
      homogenizationError y l t a σ ≤ homogenizationError y l s a σ ∧
      homogenizationError y l s a σ ≤
        (3 : ℝ) ^ (s * ((m - l : ℤ) : ℝ)) * homogenizationError z m s a σ)
    (l_first_dirichlet : ∀ [NeZero d]
      (U : Set (Vec d)) (hU : IsOpen U ∧ Bornology.IsBounded U),
    (∀ (a : CoeffField d) (ha : IsUniformlyElliptic U a),
      IsLinearMap ℝ (fun t : Vec d × VectorL2 U ↦ solutionZeroTrace U hU a ha t.1 t.2)) ∧
    (let A := {a : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U a}
     @Measurable (Vec d × VectorL2 U × A) (ZeroTraceSobolev U) (borel _) (borel _)
       (fun t ↦ solutionZeroTrace U hU t.2.2.1 t.2.2.2 t.1 t.2.1)) ∧
    ∀ (a : CoeffField d) (_ha : IsUniformlyElliptic U a) (ξ : Vec d) (g : VectorL2 U),
      ∃! w : ZeroTraceSobolev U, IsWeakSolution U a ξ g w)
    (e_one_partition : ∀ (d : ℕ) [NeZero d], ∃ C : ℝ, 0 < C ∧
      ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := partitionErrorMax y n c hc a σ
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)))
    (e_errors_normalized : ∀ (_hd : 2 ≤ d), ∃ J : ℕ, 64 ≤ J ∧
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
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ))) :
    ∃ C > 0, ∀ A : ℝ, 1 ≤ A →
      ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (q : ℝ), 1 ≤ q → q ≤ A * p →
      ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) →
      blockLength γ ≤ j - i →
      let W := cube y j
      let V := cube z i
      ∃ D : (ℤ → ShellField d) → ℝ,
        Measurable D ∧ (∀ᵐ ω ∂M.P.toMeasure, 1 ≤ D ω) ∧
        (∫⁻ ω, ENNReal.ofReal (D ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M j W (coeffField M.nu j ω) u g →
          let ξ := affineSlope z i u.toFun
          let v := harmonicCubeFun M z i ω ξ
          let g' := restrictionForcing M i j V ω u.toFun g
          sizeDelta M i V (g' - (g : Vec d → Vec d)) ≤
            ENNReal.ofReal (Real.sqrt (q * γ) * D ω) ∧
          Book.Ch02.vecNorm ξ ≤ D ω ∧
          ENNReal.ofReal (oscillationScaled i V (u.toFun - v)) + sizeDelta M i V g' ≤
            ENNReal.ofReal (((3 : ℝ) ^ (-((j : ℝ) - i) / 4) + Real.sqrt (q * γ)) * D ω) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, one_pos, fun _ _ ↦ ⟨1, one_pos, fun _ M ↦ False.elim (hd M.shellPrefix.dimension)⟩⟩
  by_cases hcstar : 0 < cstar ∧ cstar ≤ 3 / 2
  swap
  · refine ⟨1, one_pos, fun _ _ ↦ ⟨1, one_pos, fun _ M hM ↦ ?_⟩⟩
    exact False.elim (hcstar (hM.2.1 ▸ ⟨(Disorder.cstar_characterization M).1,
      Algsuperdiff.Section3.Provider.Disorder.cstar_le_three_halves M⟩))
  let : NeZero d := ⟨by omega⟩
  have hσ := sigmaBar_approximation d hd
  have hδ := sizeDelta_le_of_cube_subset d hd
  have hfit := weighted_affine_excess_le_of_inputs d (forced_caccioppoli_on_cube d)
    e_local_inherit (e_one_partition d) (nested_rotCube_oscillation_excess_le d)
  obtain ⟨Creg, γreg, hCreg, hγreg, _, hreg⟩ := localized_regularity_of_inputs
    sigmaBar_approximation sizeDelta_le_of_cube_subset
    (fun d' _ ↦ oscillation_iteration_le_of_inputs d' (forced_caccioppoli_on_cube d')
      e_local_inherit (e_one_partition d') (nested_rotCube_oscillation_excess_le d'))
    d hd cstar hcstar
  obtain ⟨_, _, Cdr, hCdr, hdrift⟩ := Maximal.restriction_forcing_defect_le_of_inputs d hCreg
  obtain ⟨Cex, γex, hCex, hγex, hexcess⟩ := Maximal.restriction_affine_excess_le_of_inputs
    d hσ hδ hfit cstar hcstar.1 hcstar.2 Creg hCreg
  let C₁ := max (6 * Creg) (max Cdr Cex)
  have hC₁ : 0 < C₁ := (show 0 < 6 * Creg by positivity).trans_le (le_max_left _ _)
  have hCred : Creg ≤ C₁ := (by linarith : Creg ≤ 6 * Creg).trans (le_max_left _ _)
  have hCdr₁ : Cdr ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hCex₁ : Cex ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cb, γb, hCb, hγb, hbudget⟩ := Maximal.restriction_remainder_budget_le_of_inputs
    d cstar hcstar.1 hcstar.2 (affine_data_bounds_of_inputs d e_local_inherit cstar l_first_dirichlet)
    hδ C₁ hC₁
  let C₀ := max 1 (max C₁ Cb)
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hC₁₀ : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hCb₀ : Cb ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cx, hCx, hXmomt⟩ := restriction_error_sum_moment_le_of_inputs d
    (fun hd' c hc hc' ↦ by
      obtain ⟨C, hC, h⟩ := centered_shell_derivative_moments_le d hd' c hc hc'
      refine ⟨C, hC, ?_⟩
      intro γ hγ hsmall hγC M hM hR z m L q hmL hq
      exact (h γ hγ hsmall hγC M hM hR z m L hmL).2.2.2 q hq)
    e_errors_normalized hd cstar hcstar.1 hcstar.2
  obtain ⟨C, hC, hBmomt⟩ :=
    Maximal.restriction_witness_moment_of_inputs C₀ Cx Creg hC₀ hCx hCreg
  refine ⟨C, hC, ?_⟩
  intro A hA
  obtain ⟨γx, hγx, hXmomt⟩ := hXmomt A hA
  obtain ⟨γm, hγm, hBmomt⟩ := hBmomt A hA
  let γ₀ := min (1 / 9) (min γreg (min γex (min γb (min γx γm))))
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ M hM hR hγ hsmall p hp hpmax q hq hqmax y z j i hz hgap W V
  have ⟨hsmall9, hsmallreg, hsmallex, hsmallb, hsmallx, hsmallm⟩ :=
    (by simpa only [γ₀, le_min_iff] using hsmall :
      γ ≤ 1 / 9 ∧ γ ≤ γreg ∧ γ ≤ γex ∧ γ ≤ γb ∧ γ ≤ γx ∧ γ ≤ γm)
  have hi : i ≤ j - 2 := by have := child_gap hγ hsmall9; omega
  have hij : i ≤ j := by omega
  obtain ⟨K, rfl⟩ : ∃ K : ℤ, j = K + 1 := ⟨j - 1, by omega⟩
  let j := K + 1
  have hK : j - 1 = K := Int.add_sub_cancel K 1
  let μ := M.P.toMeasure
  let X := restrictionErrorSum M z i j
  have hXmeas : AEMeasurable X μ := child_error_aemeasurable M z
  have hXbound := hXmomt γ M hM hR hγ hsmallx p hp hpmax q hq hqmax y z j i hz hgap
  obtain ⟨D, hDm, hDmoment, hD⟩ := hreg γ hγ hsmallreg M hM hR y K
  rw [Measure.ae_completion] at hD
  have hDa : AEMeasurable (fun ω : ℤ → ShellField d ↦ D ω) μ :=
    (show NullMeasurable (fun ω : ℤ → ShellField d ↦ D ω) μ from fun s hs ↦ hDm hs).aemeasurable
  let D₀ : (ℤ → ShellField d) → ℝ := hDa.mk _
  have hDeq : (fun ω : ℤ → ShellField d ↦ D ω) =ᵐ[μ] D₀ := hDa.ae_eq_mk
  have hD₀ : ∀ᵐ ω ∂μ, 1 ≤ D₀ ω := by
    filter_upwards [hD, hDeq] with ω hω hEq
    exact hEq ▸ hω.1
  have hDmomt : (∫⁻ ω, (ENNReal.ofReal (D₀ ω)) ^ (1 / (Creg * Real.sqrt γ)) ∂μ) ≤ 2 := by
    calc
      _ = ∫⁻ ω : (ℤ → ShellField d), (ENNReal.ofReal (D ω)) ^ (1 / (Creg * Real.sqrt γ)) ∂μ :=
        lintegral_congr_ae (hDeq.symm.mono fun ω hEq ↦ by rw [hEq])
      _ ≤ 2 := by
        rw [← Slopes.remainder_lintegral_completion_eq]
        exact hDmoment
  have hXreal : (∫⁻ ω, ENNReal.ofReal ((X ω).toReal) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ≤
      ENNReal.ofReal (Cx * Real.sqrt (q * γ)) := by
    have hle (ω : ℤ → ShellField d) :
        ENNReal.ofReal ((X ω).toReal) ^ (2 * q) ≤ X ω ^ (2 * q) :=
      ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by positivity)
    exact (ENNReal.rpow_le_rpow (lintegral_mono hle) (by positivity)).trans hXbound
  have hmoment := hBmomt μ hγ hsmallm hp hpmax hq hqmax hij D₀ (fun ω ↦ (X ω).toReal)
    hDa.measurable_mk.aemeasurable hXmeas.ennreal_toReal hD₀
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hDmomt hXreal
  have hB := Maximal.restriction_joint_witness_of_inputs M y z j i hij C₀ Cx γ q
    hC₀ hγ hq D₀ hDa.measurable_mk hD₀ hXmeas hXbound (by
    filter_upwards [hD, hDeq, hdrift hγ hsmall9 M y z j i hz hgap] with ω hω heq hωdrift
    have hD1 : 1 ≤ D₀ ω := heq ▸ hω.1
    intro u g hu
    obtain ⟨_, hrep, hreg⟩ := hω.2 j (by omega) u g hu
    have hosc₀ (x : Vec d) (hx : x ∈ cube y (j - 1)) (l : ℤ) (hl : l ≤ j - 1) :=
      (hreg x (hK ▸ hx) x (hK ▸ hx) l (hK ▸ hl)).1
    have hpoint₀ (x : Vec d) (hx : x ∈ cube y (j - 1)) (x' : Vec d) (hx' : x' ∈ cube y (j - 1))
        (l : ℤ) (hl : l ≤ j - 1) := (hreg x (hK ▸ hx) x' (hK ▸ hx') l (hK ▸ hl)).2
    simp only [heq, ← hK] at hosc₀ hpoint₀
    let B₀ := Creg * (3 : ℝ) ^ (Creg * Real.sqrt γ * ((j : ℝ) - i)) * D₀ ω
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hbase (l : ℤ) (hl : i ≤ l) :
        Creg * (3 : ℝ) ^ (Creg * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D₀ ω ≤ B₀ := by
      dsimp [B₀]
      gcongr
      norm_cast
      omega
    have hoscV (l : ℤ) (hl : i ≤ l) (hl' : l < j) :=
      (hosc₀ z (child_mem_inner_parent hz) l (by omega)).trans (hbase l hl)
    have hV := Maximal.restriction_childCube_subset_inner hz hi
    have hpointV (x : Vec d) (hx : x ∈ V) (x' : Vec d) (hx' : x' ∈ V) :
        (3 : ℝ) ^ (-(i : ℝ) / 2) *
          |shrinkingAverageLimit u.toFun x - shrinkingAverageLimit u.toFun x'| ≤
          ‖x - x'‖ ^ (1 / 2 : ℝ) * B₀ := by
      have hh := hpoint₀ x (hV hx) x' (hV hx') i (by omega)
        (Maximal.restriction_norm_sub_le_child_scale hx hx')
      calc
        _ ≤ _ := hh
        _ = ‖x - x'‖ ^ (1 / 2 : ℝ) *
            (Creg * (3 : ℝ) ^ (Creg * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - i)) * D₀ ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbase i le_rfl) (by positivity)
    have hmem := u.memL2.mono_measure (Measure.restrict_mono
      (hV.trans (child_inner_parent_subset y j)) le_rfl)
    have hDnonneg : 0 ≤ D₀ ω := by linarith
    have hgapR : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
    have h6 : 6 * Creg ≤ C₁ := le_max_left ..
    have hexp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCred (Real.sqrt_nonneg γ)) hgapR
    have hterms := (child_regular_terms z j i (by omega) u.toFun hmem hB₀ hoscV hpointV).trans
      (ENNReal.ofReal_le_ofReal (show 6 * B₀ ≤ C₁ * (3 : ℝ) ^
        (C₁ * Real.sqrt γ * ((j : ℝ) - i)) * D₀ ω by
        dsimp only [B₀]
        simp only [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h6 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            (by positivity) hC₁.le) hDnonneg))
    have hh := hωdrift (D₀ ω) hD1 u g hu hrep hpoint₀
    have hdr := hh.1.trans hh.2
    have hexc := hexcess γ hγ hsmallex M hM hR y z j i hz hgap ω (D₀ ω) hD1 u g hu hosc₀
    have hdr₁ := hdr.trans (mul_le_mul' (child_envelope_mono (γ := γ) hij hCdr.le hCdr₁ hDnonneg) le_rfl)
    have hbgt := hbudget γ hγ hsmallb M hM hR y z j i hz hgap ω (D₀ ω) hD1 u g hu hterms hdr₁
      (hexc.trans (mul_le_mul' (child_envelope_mono (γ := γ) hij hCex.le hCex₁ hDnonneg) le_rfl))
    exact ⟨hterms.trans (child_envelope_mono (γ := γ) hij hC₁.le hC₁₀ hDnonneg),
      hdr₁.trans (mul_le_mul' (child_envelope_mono (γ := γ) hij hC₁.le hC₁₀ hDnonneg) le_rfl),
      hbgt.trans (mul_le_mul' (child_envelope_mono (γ := γ) hij hCb.le hCb₀ hDnonneg) le_rfl)⟩)
  obtain ⟨B, hBm, hB⟩ := hB
  refine ⟨B, hBm, hB.mono (fun _ hw ↦ hw.2.1), ?_, hB.mono (fun _ hw ↦ hw.2.2)⟩
  rw [lintegral_congr_ae (hB.mono fun ω hw ↦ by rw [hw.1])]
  exact hmoment

end AZCondensed
