module

public import AZCondensed.Homogenization.Inputs.CutoffMoments
public import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import AZCondensed.Homogenization.Inputs.CutoffAtomLaw
import AZCondensed.Homogenization.Inputs.SeparatedAtoms
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity
import Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverDepth
import Algsuperdiff.Section4.Provider.BoundsEaL.MinkowskiLp
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilityCap

/-! # Cutoff atom moments by partition and scale separation -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open Algsuperdiff.Section3.Provider.ErrorComparison
open Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverInternal
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

/-- A nonnegative finite scalar factors out of a rooted extended moment. -/
theorem cutoff_moment_mul_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, (c * f ω) ^ p ∂μ) ^ (1 / p) =
      c * (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.mul_rpow_of_nonneg _ _
    (by positivity), one_div, ENNReal.rpow_rpow_inv hp.ne']

private theorem cutoff_atom_moment_le_of_error (M : ABKModel d) {k L : ℤ} (hkL : k ≤ L)
    {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    (∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 k)
      (coeffField M.nu L ω) (sigmaBar M L)) ^ (q / 2) ∂M.P.toMeasure) ^ (2 / q) ≤
    ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((L : ℝ) - k))) *
      ((∫⁻ ω, ENNReal.ofReal (homogenizationError 0 L s
        (coeffField M.nu L ω) (sigmaBar M L)) ^ q ∂M.P.toMeasure) ^ (1 / q)) ^ (2 : ℕ) := by
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let σ := Annealed.sigmaBar M L
  let c := (3 : ℝ) ^ (2 * s * ((L : ℝ) - k))
  let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (homogenizationError 0 L s (coeffField M.nu L ω) (sigmaBar M L))
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal (homogenizationAtom (cube 0 k)
      (coeffField M.nu L ω) (sigmaBar M L)) ≤ ENNReal.ofReal c * (F ω) ^ (2 : ℕ) := by
    filter_upwards [ae_lowerTailGood M] with ω hω
    let a := coefficientCutoffTriadicCoeffFamily M L ⟨ω, hω⟩
    have hdesc : originCube d k ∈ descendantsAtScale (originCube d L) k :=
      originCube_mem_descendantsAtScale hkL
    have hb := normalizedBlockResponseMax_le_rpow_mul_homogenizationErrorOnCube_sq a
      (isotropicComparatorMatrix σ) hs (cubeSet_subset_of_mem_descendantsAtScale hkL hdesc) hkL
    have hcast : ((L - k).toNat : ℝ) = (L : ℝ) - k := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hkL)
    change normalizedBlockResponseMax (originCube d k) a (isotropicComparatorMatrix σ) ≤
      Real.rpow 3 (s * ((L - k).toNat : ℝ) * 2) *
        HomogenizationErrorOnCube (originCube d L) s .infinity (.finite 2) a
          (isotropicComparatorMatrix σ) ^ 2 at hb
    rw [hcast, show s * ((L : ℝ) - k) * 2 = 2 * s * ((L : ℝ) - k) by ring] at hb
    rw [← centered_cutoff_error M L L ⟨ω, hω⟩ hs σ] at hb
    have hF0 : 0 ≤ homogenizationError 0 L s (coeffField M.nu L ω) (sigmaBar M L) :=
      Real.sqrt_nonneg _
    change _ ≤ ENNReal.ofReal c *
      ENNReal.ofReal (homogenizationError 0 L s (coeffField M.nu L ω) (sigmaBar M L)) ^ 2
    rw [← ENNReal.ofReal_pow hF0, ← ENNReal.ofReal_mul (by positivity)]
    simp only [coeffField, dite_eq_left hω]
    rw [show cube (0 : Vec d) k = openCubeSet (originCube d k) by rw [cube, zero_vadd]]
    change ENNReal.ofReal (homogenizationAtom (openCubeSet (originCube d k))
      (coefficientCutoff M.nu L ⟨ω, hω⟩) (σ : ℝ)) ≤ _
    rw [cutoff_atom_block M L ⟨ω, hω⟩ (originCube d k) σ]
    exact ENNReal.ofReal_le_ofReal (show _ ≤ c * _ from hb)
  have he : (2 : ℝ) / q = 1 / (q / 2) := by ring
  refine (ENNReal.rpow_le_rpow
    (lintegral_mono_ae (hpt.mono fun ω h ↦ ENNReal.rpow_le_rpow h (by positivity)))
    (by positivity : 0 ≤ 2 / q)).trans_eq ?_
  rw [he, cutoff_moment_mul_const (ENNReal.ofReal c) ENNReal.ofReal_ne_top _ (by positivity : 0 < q / 2)]
  simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (q / 2) = q by push_cast; ring]
  congr 2
  push_cast
  ring

private theorem cutoff_atom_moment_le_coarse (M : ABKModel d) {k L : ℤ} (hLk : L ≤ k)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 k)
      (coeffField M.nu L ω) (sigmaBar M L)) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
    (∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 L)
      (coeffField M.nu L ω) (sigmaBar M L)) ^ p ∂M.P.toMeasure) ^ (1 / p) := by
  classical
  let : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  let Q := originCube d k
  let j := (k - L).toNat
  let D := descendantsAtDepth Q j
  let c : ℝ := ((D.card : ℝ)⁻¹)
  let σ := Annealed.sigmaBar M L
  let F (R : TriadicCube d) (ω : CutoffSample d) :=
    normalizedBlockResponseMax R (coefficientCutoffTriadicCoeffFamily M L ω)
      (isotropicComparatorMatrix σ)
  let G (R : TriadicCube d) (ω : CutoffSample d) := ENNReal.ofReal c * ENNReal.ofReal (F R ω)
  let μ := (cutoffSampleLaw M).toMeasure
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hG (R : TriadicCube d) : AEMeasurable (G R) μ :=
    aemeasurable_const.mul (ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_cutoff_block_atom M L R σ))
  have hpt (ω : CutoffSample d) : ENNReal.ofReal (F Q ω) ≤ ∑ R ∈ D, G R ω := by
    have h := normalizedBlockResponseMax_le_descendantsAverage Q j
      (coefficientCutoffTriadicCoeffFamily M L ω) (isotropicComparatorMatrix σ)
    apply (ENNReal.ofReal_le_ofReal h).trans_eq
    change ENNReal.ofReal (c * ∑ R ∈ D, F R ω) = _
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
    exact fun R _ ↦ normalizedBlockResponseMax_nonneg R _ _
  have hD (R : TriadicCube d) (hR : R ∈ D) : R.scale = L := by
    have h := scale_eq_sub_of_mem_descendantsAtDepth hR
    change R.scale = k - (j : ℤ) at h
    dsimp [j] at h
    rwa [Int.toNat_of_nonneg (sub_nonneg.mpr hLk), sub_sub_cancel] at h
  let A := (∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 L)
    (coeffField M.nu L ω) (sigmaBar M L)) ^ p ∂M.P.toMeasure) ^ (1 / p)
  have hQlaw : (∫⁻ ω, ENNReal.ofReal (F Q ω) ^ p ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 k)
        (coeffField M.nu L ω) (sigmaBar M L)) ^ p ∂M.P.toMeasure :=
    cutoff_block_atom_lintegral M L Q σ p
  rw [← hQlaw]
  calc
    _ ≤ (∫⁻ ω, (∑ R ∈ D, G R ω) ^ p ∂μ) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
        ENNReal.rpow_le_rpow (hpt ω) (zero_le_one.trans hp)) (by positivity)
    _ ≤ ∑ R ∈ D, (∫⁻ ω, G R ω ^ p ∂μ) ^ (1 / p) :=
      lintegral_rpow_finsetSum_le hp G hG D
    _ = ∑ _R ∈ D, ENNReal.ofReal c * A := by
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      dsimp only [G, F, μ, A]
      rw [cutoff_moment_mul_const (ENNReal.ofReal c) ENNReal.ofReal_ne_top _
        (zero_lt_one.trans_le hp), cutoff_block_atom_lintegral, hD R hR]
      rfl
    _ = A := by
      have hD0 : D.card ≠ 0 := Finset.card_ne_zero.mpr (descendantsAtDepth_nonempty Q j)
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      dsimp only [c]
      rw [ENNReal.ofReal_inv_of_pos
        (by exact_mod_cast Nat.pos_of_ne_zero hD0), ENNReal.ofReal_natCast,
        ENNReal.mul_inv_cancel (by exact_mod_cast hD0) (by finiteness), one_mul]

/-- Equation (3.20) (large epsilon). When the separation parameter exceeds one half, partitioning
and restriction give the cutoff atom bound from the matching-scale moment. -/
theorem cutoff_atom_moment_large_epsilon (d : ℕ) (hd : 2 ≤ d)
    (J : ℕ) (hJ : 64 ≤ J) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ (k L : ℤ) (q : ℝ) (B : ℝ), 32 * d ≤ q → q ≤ 3 * γ⁻¹ → 0 ≤ B →
      let ε := (3 : ℝ) ^ (-2 * ((k : ℝ) - L) / (J : ℝ)) + B * γ
      1 / 2 < ε →
      (∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 k)
        (coeffField M.nu L ω) (sigmaBar M L)) ^ (q / 2) ∂M.P.toMeasure) ^ (2 / q) ≤
        ENNReal.ofReal (C * q * γ * ε) := by
  obtain ⟨C, δ, hC, hδ, hδ4, hm⟩ := matching_cutoff_error_moment d J hJ hc
  refine ⟨2 * C ^ 2, δ, by nlinarith only [hC, sq_nonneg (C - 1)], hδ, hδ4, ?_⟩
  intro γ hγ hγδ M hM k L q B hq hqγ hB ε hε
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq2 : 2 ≤ q := by linarith only [hq, hd']
  have hq0 : 0 < q := by linarith only [hq2]
  have hqγ' : q ≤ 9 * γ⁻¹ := hqγ.trans (by linarith only [inv_pos.mpr hγ])
  have hmatch := (hm γ hγ hγδ M hM 0 L q (by linarith only [hq2]) hqγ').2
  have hcap (j : ℤ) (hj : j ≤ L) :
      (∫⁻ ω, ENNReal.ofReal (homogenizationAtom (cube 0 j)
        (coeffField M.nu L ω) (sigmaBar M L)) ^ (q / 2) ∂M.P.toMeasure) ^ (2 / q) ≤
        ENNReal.ofReal (C ^ 2 * q * γ * (3 : ℝ) ^ (-2 * ((j : ℝ) - L) / (J : ℝ))) := by
    refine (cutoff_atom_moment_le_of_error M hj
      (one_div_pos.mpr hJ0) hq0).trans ?_
    refine (mul_le_mul' le_rfl (pow_le_pow_left' hmatch 2)).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow,
      Real.sq_sqrt (by positivity),
      show 2 * (1 / (J : ℝ)) * ((L : ℝ) - j) = -2 * ((j : ℝ) - L) / J by ring]
    congr 1
    ring
  by_cases hkL : k ≤ L
  · refine (hcap k hkL).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb : (3 : ℝ) ^ (-2 * ((k : ℝ) - L) / (J : ℝ)) ≤ ε :=
      le_add_of_nonneg_right (mul_nonneg hB hγ.le)
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (by
      have h := mul_nonneg (show 0 ≤ C ^ 2 * q * γ by positivity)
        (show 0 ≤ ε from (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hε.le)
      nlinarith only [h])
  · have hb := cutoff_atom_moment_le_coarse M (le_of_not_ge hkL)
      (show 1 ≤ q / 2 by linarith only [hq2])
    rw [show 1 / (q / 2) = 2 / q by ring] at hb
    refine hb.trans ((hcap L le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
    simp only [sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one]
    have hm := mul_le_mul_of_nonneg_left hε.le (show 0 ≤ C ^ 2 * q * γ by positivity)
    linarith only [hm]

/-- Equation (3.20). The cutoff atom has the scale-separation moment bound in both regimes. -/
theorem cutoff_atom_moment_le (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3))
    {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ (k L : ℤ) (q : ℝ), 32 * d ≤ q → q ≤ 3 * γ⁻¹ →
      (∫⁻ ω, (ENNReal.ofReal (homogenizationAtom (cube 0 k)
        (coeffField M.nu L ω) (sigmaBar M L))) ^ (q / 2) ∂M.P.toMeasure) ^ (2 / q) ≤
          ENNReal.ofReal (C * q * γ * ((3 : ℝ) ^ (-2 * ((k : ℝ) - L) / (J : ℝ)) + γ)) := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hδ₁4, hlarge⟩ := cutoff_atom_moment_large_epsilon d hd J hJ hc
  obtain ⟨B, C₂, δ₂, hB, hC₂, hδ₂, _, hsmall⟩ := separated_cutoff_atom_moment d hd J hJ hsep hc
  let C := (max C₁ C₂) * max 1 B
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (hC₁.trans (le_max_left _ _)) (le_max_left _ _)
  refine ⟨C, min δ₁ δ₂, hC, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁4, ?_⟩
  intro γ hγ hδ M hM k L q hq hqγ
  let a := (3 : ℝ) ^ (-2 * ((k : ℝ) - L) / (J : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let ε := a + B * γ
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ 32 * (d : ℝ)).trans hq
  have hε' : ε ≤ max 1 B * (a + γ) := by
    dsimp [ε]
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left ha (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le)
  have hc' (b : ℝ) (hb : b ≤ max C₁ C₂) :
      b * q * γ * ε ≤ C * q * γ * (a + γ) := by
    calc
      _ ≤ max C₁ C₂ * q * γ * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hb hq0) hγ.le) hε
      _ ≤ max C₁ C₂ * q * γ * (max 1 B * (a + γ)) :=
        mul_le_mul_of_nonneg_left hε' (by positivity)
      _ = _ := by dsimp [C]; ring
  by_cases he : ε ≤ 1 / 2
  · exact (hsmall γ hγ (hδ.trans (min_le_right _ _)) M hM k L q hq hqγ he).trans
      (ENNReal.ofReal_le_ofReal (hc' C₂ (le_max_right _ _)))
  · exact (hlarge γ hγ (hδ.trans (min_le_left _ _)) M hM k L q B hq hqγ hB.le
      (lt_of_not_ge he)).trans (ENNReal.ofReal_le_ofReal (hc' C₁ (le_max_left _ _)))

end AZCondensed
