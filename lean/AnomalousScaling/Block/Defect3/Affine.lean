module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Basic.Homogeneity
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The affine correction on the outer cube

The `χ_V` part of AZ (e.blk.moments), using the affine energy and Laplacian comparison
on the entire translated cube (sections/10-block.tex:131,141).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Block
open AnomalousScaling.Weighted

private theorem blk_affine_pointwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Vec d) (m : ℤ)
      (a : CoeffField d) (ha : IsUniformlyElliptic (cube x m) a) (ν σ : ℝ),
      0 < ν → 0 < σ →
      (∀ᵐ y ∂volume.restrict (cube x m), symmPart (a y) = ν • (1 : Mat d)) →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let w := solutionZeroTrace (cube x m) (cube_isDomain x m) a ha ξ 0
      let E := homogErrorS (1 / 16) 1 x m a σ
      (3 : ℝ) ^ (-m) * normalizedL2On (cube x m) w.toL2 ≤ K * E * (1 + 2 * E) := by
  obtain ⟨K, hK, hcmp⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  refine ⟨K, hK, ?_⟩
  intro x m a ha ν σ hν hσ hsymm ξ hξ w E
  let V := cube x m
  have hdom := (compare_cube_domain x m).1
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    hdom.isBoundedDomain.isFiniteMeasure_restrict_volume
  obtain ⟨u, ⟨f, hf⟩, hufun, -, husol⟩ := exists_h1_of_isWeakSolution hdom
    ((eq_solution_iff _ (cube_isDomain x m) a ha ξ 0 w).1 rfl)
  have hu : IsDivFormWeakSolutionOn a V u 0 := fun φ ↦ by
    refine (husol φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V)] with y hy
    exact congrArg (fun F ↦ vecDot F (φ.toH1Function.grad y)) hy
  let v := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ
  have hv (y : Vec d) : v.toFun y = vecDot ξ y :=
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ y
  have hvsol : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) V v 0 := by
    intro φ
    have hg (y : Vec d) : v.grad y = ξ := H1Function.affineOnIsSobolevRegularDomain_grad _ _ _
    simp only [hg, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
    have hvol : (volume V).toReal ≠ 0 := by
      rw [(compare_cube_domain x m).2.2.2]
      positivity
    exact IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
      hdom.isSobolevRegularDomain hvol _ φ
  have hbc : f.toH1Function.toFun =ᵐ[volume.restrict V] fun y ↦ u.toFun y - vecDot ξ y :=
    .of_forall fun y ↦ by rw [hf]; ring
  have hbc' : f.toH1Function.toFun =ᵐ[volume.restrict V] fun y ↦ u.toFun y - v.toFun y :=
    hbc.mono fun y hy ↦ by simpa only [hv] using hy
  have hzero : fracSeminorm (1 / 8) V (0 : Vec d → Vec d) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have hcmp' := hcmp 1 (one_mem _) x m
  have henergy := @compare_energy_affine_le d _ 1 (one_mem _) x m
  rw [compare_rotCube_one] at hcmp' henergy
  have h := (hcmp' a ha ν hν hsymm σ hσ 0 MemLp.zero
    (hzero ▸ ENNReal.zero_ne_top) u v hu hvsol ⟨f, hbc'⟩ _ rfl).1
  rw [hzero, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero] at h
  have hw : w.toL2 =ᵐ[volume.restrict V] fun y ↦ u.toFun y - v.toFun y :=
    hufun.mono fun y hy ↦ by
      change u.toFun y = vecDot ξ y + w.toL2 y at hy
      change w.toL2 y = u.toFun y - v.toFun y
      rw [hy, hv]
      ring
  rw [← Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae hw] at h
  have hen := henergy ha hσ ξ u hu ⟨f, hbc⟩ (t := 1 / 16) (by norm_num)
  rw [compare_sqrt_energy hν.le hsymm, hξ, mul_one] at hen
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  calc
    _ ≤ K * (E * (Real.sqrt σ)⁻¹ *
        (Real.sqrt ν * Real.sqrt (volumeAverage V fun y ↦ vecNormSq (u.grad y)))) := h
    _ ≤ K * (E * (Real.sqrt σ)⁻¹ * ((1 + 2 * E) * Real.sqrt σ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hen (by positivity)) hK.le
    _ = K * E * (1 + 2 * E) := by field_simp [Real.sqrt_ne_zero'.2 hσ]

private theorem blk_affine_norm_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Ω → ℝ} (hE : AEStronglyMeasurable E μ) {q b K : ℝ}
    (hq : 1 ≤ q) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hbound : eLpNorm E (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ K * E ω * (1 + 2 * E ω)) (ENNReal.ofReal q) μ
      ≤ ENNReal.ofReal (K * b * (1 + 2 * b)) := by
  let r := ENNReal.ofReal q
  let p := ENNReal.ofReal (2 * q)
  have hqr : 0 < q := zero_lt_one.trans_le hq
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.2 (by linarith only [hq])
  have : ENNReal.HolderTriple p p r := by
    refine ⟨?_⟩
    dsimp only [p, r]
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < 2 * q by positivity),
      ← ENNReal.ofReal_inv_of_pos hqr,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have htwo : eLpNorm (fun ω ↦ 2 * E ω) p μ ≤ ENNReal.ofReal 2 * ENNReal.ofReal b := by
    change eLpNorm ((2 : ℝ) • E) p μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    gcongr
  have hone : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p μ = 1 := by
    rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp)) (IsProbabilityMeasure.ne_zero μ)]
    simp
  have hadd : eLpNorm (fun ω ↦ 1 + 2 * E ω) p μ ≤ ENNReal.ofReal (1 + 2 * b) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact (eLpNorm_add_le hp).trans (add_le_add (le_of_eq hone) htwo)
  have hm := (aestronglyMeasurable_const (b := (1 : ℝ))).add (hE.const_mul 2)
  have hmul := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p) (r := r)
    (f := fun ω ↦ 1 + 2 * E ω) (φ := E) hE hm
  have heq : (fun ω ↦ K * E ω * (1 + 2 * E ω)) = K • (E • fun ω ↦ 1 + 2 * E ω) := by
    funext ω
    change K * E ω * (1 + 2 * E ω) = K * (E ω * (1 + 2 * E ω))
    ring
  rw [heq, eLpNorm_const_smul, Real.enorm_of_nonneg hK,
    ENNReal.ofReal_mul (mul_nonneg hK hb), ENNReal.ofReal_mul hK, mul_assoc]
  gcongr
  exact hmul.trans (mul_le_mul' hbound hadd)

/-- The outer affine correction in AZ (e.blk.moments), on every translated cube.
The order range here is the matching-cutoff moment range needed at order `2 * q`. -/
theorem blk_exists_affine_correction_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (x : Vec d) (m : ℤ) (ξ : Vec d), vecNorm ξ = 1 →
      ∀ (q : ℝ), 1 ≤ q → 2 * q ≤ (C * γ)⁻¹ →
        let V := cube x m
        let f := fun ω ↦ solutionZeroTrace V (cube_isDomain x m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) ξ 0
        eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toL2)
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨H, δ, hH, hδ, hmoment⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  obtain ⟨K, hK, hpoint⟩ := blk_affine_pointwise d hd
  let C := max (256 * H ^ 2) (192 * K * H)
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hHC : H ≤ C := by
    refine le_trans ?_ (le_max_left _ _)
    nlinarith only [hH, mul_nonneg hH0.le (sub_nonneg.mpr hH)]
  refine ⟨C, min δ (1 / 128), hC0, lt_min hδ.1 (by norm_num), ?_⟩
  intro γ M hM hrot hγ hg x m ξ hξ q hq hq' V f
  let σ : ℝ := Annealed.sigmaBar M m
  have hσ : 0 < σ := (Annealed.sigmaBar M m).2
  let a := fun ω ↦ (coeffField M.nu m ω : CoeffField d)
  let E := fun ω ↦ homogErrorS (1 / 16) 1 x m (a ω) σ
  have hE0 ω : 0 ≤ E ω := homogErrorS_nonneg (by norm_num) ..
  have ha ω : IsUniformlyElliptic V (a ω) :=
    coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1
  have hac ω i j : Continuous fun y ↦ a ω y i j :=
    (continuous_coeffField M.nu m ω).matrix_elem i j
  have has ω y i j : a ω y i j + a ω y j i = 2 * M.nu * (1 : Mat d) i j :=
    coeffField_add_swap M.nu m ω y i j
  have ham y i j : Measurable fun ω ↦ a ω y i j :=
    (measurable_apply_entry y i j).comp (measurable_coeffField M.nu m)
  have hEm : Measurable E := by
    refine measurable_homogErrorS_of M.nu_pos (one_mem _) x m hac has
      (fun _ _ _ y _ i j ↦ ham y i j) (fun ω ↦ ?_) (by norm_num) hσ
    rw [compare_rotCube_one]
    exact ha ω
  have hf : StronglyMeasurable f :=
    stronglyMeasurable_solutionZeroTrace M.nu_pos (cube_isDomain x m) hac has
      (fun y _ i j ↦ ham y i j) ha ξ 0
  have hfm : AEStronglyMeasurable
      (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toL2) M.P.toMeasure := by
    simp only [normalizedL2On_eq_toReal_eLpNorm_div (Lp.memLp _), ← Lp.norm_def]
    have hm := ((ZeroTraceSobolev.toL2 (U := V)).continuous.comp_stronglyMeasurable hf).norm
    exact (hm.measurable.div_const _).const_mul _ |>.aestronglyMeasurable
  have hsI : (1 / 16 : ℝ) ∈ Set.Icc (8 * γ) 1 :=
    ⟨by linarith only [hg.trans (min_le_right _ _)], by norm_num⟩
  have hq0 : 0 < 2 * q := by linarith only [hq]
  have hqH : 2 * q ≤ (H * γ)⁻¹ :=
    hq'.trans (inv_anti₀ (mul_pos hH0 hγ) (mul_le_mul_of_nonneg_right hHC hγ.le))
  let b := 16 * H * Real.sqrt (2 * q * γ)
  have hb : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by
    have ht := (le_div_iff₀ (mul_pos hC0 hγ)).mp (by rwa [one_div] : 2 * q ≤ 1 / (C * γ))
    have hsq : b ^ 2 = (256 * H ^ 2) * (2 * q * γ) := by
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    refine (sq_le_sq₀ hb zero_le_one).1 ?_
    rw [hsq, one_pow]
    calc
      _ ≤ C * (2 * q * γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ 1 := by linarith only [ht, show C * (2 * q * γ) = 2 * q * (C * γ) by ring]
  have hEn : eLpNorm E (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤ ENNReal.ofReal b := by
    have h := (hmoment γ M hM hrot (hg.trans (min_le_left _ _)) m (1 / 16) hsI
      1 (one_mem _) x).2 (2 * q) (by linarith only [hq]) hqH
    rw [show H * (1 / 16)⁻¹ * Real.sqrt (2 * q * γ) = b by dsimp only [b]; ring] at h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top hEm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [Real.enorm_of_nonneg (hE0 _)]
    refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  refine (eLpNorm_mono_real hfm fun ω ↦ ?_).trans
    ((blk_affine_norm_product hEm.aestronglyMeasurable hq hb hK.le hEn).trans ?_)
  · rw [Real.norm_of_nonneg (by unfold normalizedL2On; positivity)]
    refine hpoint x m (a ω) (ha ω) M.nu σ M.nu_pos hσ (.of_forall fun y ↦ ?_) ξ hξ
    ext i j
    simp only [symmPart, has, Matrix.smul_apply, smul_eq_mul]
    ring
  · have hs : Real.sqrt (2 * q * γ) ≤ 2 * Real.sqrt (q * γ) := by
      rw [show 2 * q * γ = 2 * (q * γ) by ring, Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num)) (Real.sqrt_nonneg _)
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ K * b * 3 := by gcongr; linarith only [hb1]
      _ ≤ (192 * K * H) * Real.sqrt (q * γ) := by
        calc
          K * b * 3 = (48 * K * H) * Real.sqrt (2 * q * γ) := by dsimp only [b]; ring
          _ ≤ (48 * K * H) * (2 * Real.sqrt (q * γ)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
          _ ≤ (192 * K * H) * Real.sqrt (q * γ) := by
            have hz := mul_nonneg (show 0 ≤ K * H by positivity) (Real.sqrt_nonneg (q * γ))
            nlinarith only [hz]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end AnomalousScaling.Block
