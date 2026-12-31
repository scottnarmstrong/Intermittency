module

public import AnomalousScaling.Block.Defect3.AffineSolution
public import AnomalousScaling.TwoLevel.ChainB.Oscillation
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import AnomalousScaling.FirstOrder.Defs.Quantities
import AnomalousScaling.Block.Defect3.HarmonicOscillation
import AnomalousScaling.Block.Defect3.OscillationMeasurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Ellipticity
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Ellipticity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Oscillation moments of the full harmonic solution

The inverse coarse ellipticity and the gradient envelope give the moment at
every scale, including the small windows in the forcing sum.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

/-- Hölder's inequality with two identical input exponents, expressed using
real moment orders. -/
theorem blk_eLpNorm_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {q a b : ℝ} (hq : 0 < q)
    (hX : eLpNorm X (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal a)
    (hY : eLpNorm Y (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal b)
    (ha : 0 ≤ a) :
    eLpNorm (fun ω ↦ X ω * Y ω) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (a * b) := by
  let p := ENNReal.ofReal (2 * q)
  let r := ENNReal.ofReal q
  have : ENNReal.HolderTriple p p r := by
    refine ⟨?_⟩
    dsimp only [p, r]
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < 2 * q by positivity),
      ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hXm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)
  have hYm := aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hY)
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p) (r := r)
    (f := Y) (φ := X) hXm hYm).trans (mul_le_mul' hX hY)

private theorem blk_measurable_inverse_ellipticity (d : ℕ) [NeZero d] (M : ABKModel d)
    (y : Vec d) (l m : ℤ) :
    Measurable (fun ω ↦ (Annealed.sigmaBar M (l - 1) : ℝ) *
      (lowerEllipticity (1 / 4) (.finite 2) 1 y l (coeffField M.nu m ω))⁻¹) := by
  refine Measurable.const_mul (Measurable.inv ?_) _
  exact (measurable_ellipticity_of (A := fun ω ↦ (coeffField M.nu m ω).toFun)
    M.nu_pos (one_mem _)
    (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j)
    (fun ω y i j ↦ coeffField_add_swap M.nu m ω y i j)
    (fun z _ i j ↦ (measurable_apply_entry z i j).comp (measurable_coeffField M.nu m))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain (one_mem _) y l).2.1)
    (1 / 4) (.finite 2)).1

private theorem blk_full_oscillation_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {x : Vec d} {m : ℤ} {u : Ω → H1Function (cube x m)}
    (hu : StronglyMeasurable (fun ω ↦ (u ω).toScalarL2))
    {y : Vec d} (hy : y ∈ cube x m) (l : ℤ) :
    StronglyMeasurable fun ω ↦ chainOsc x m (u ω).toFun l y := by
  have h := (blk_stronglyMeasurable_clipped_oscillation x m l hu).comp_measurable
    (measurable_const.prodMk measurable_id (f := fun _ : Ω ↦ (⟨y, hy⟩ : cube x m)))
  have he (ω : Ω) := congrFun (congrFun
    (chain_osc_congr (z := x) (mΞ := m) (u ω).coeFn_toScalarL2) l) y
  convert h using 1
  funext ω
  exact (he ω).symm

private theorem blk_large_clipped_volume_ratio {d : ℕ} {x y : Vec d} {l m : ℤ}
    (hy : y ∈ cube x m) (hl : m ≤ l) :
    (volume (cube x m)).toReal / (volume (cube y l ∩ cube x m)).toReal ≤ 2 ^ d := by
  have hlow := chain_volume_cube_inter_ge hy l
  have h₀ : (3 : ℝ) ^ m / 2 ≤ (3 : ℝ) ^ l / 2 :=
    div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hl) zero_le_two
  have h₁ : (3 : ℝ) ^ m / 2 ≤ (3 : ℝ) ^ m := div_le_self (by positivity) (by norm_num)
  have hlow' : ((3 : ℝ) ^ m / 2) ^ d ≤ (volume (cube y l ∩ cube x m)).toReal :=
    (pow_le_pow_left₀ (by positivity) (le_min h₀ h₁) _).trans hlow
  have hpos : 0 < (volume (cube y l ∩ cube x m)).toReal :=
    (by positivity : 0 < ((3 : ℝ) ^ m / 2) ^ d).trans_le hlow'
  rw [div_le_iff₀ hpos, (compare_cube_domain x m).2.2.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow' (by positivity))
  rw [div_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]

private theorem blk_inside_oscillation_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C K γ₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      0 < γ → γ ≤ γ₀ → ∀ (x : Vec d) (m : ℤ),
      ∀ (u : (ℤ → ShellField d) → H1Function (cube x m)),
      (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x m) (u ω) 0) →
      StronglyMeasurable (fun ω ↦ (u ω).toScalarL2) →
      ∀ (β : ℝ) (Θ : (ℤ → ShellField d) → ℝ),
      (∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cube x m, ∀ l ≤ m,
        foEnergy (Annealed.sigmaBar M m) M.nu (cube y l ∩ cube x m) (u ω).grad ≤
          (3 : ℝ) ^ (β * ((m : ℝ) - l)) * Θ ω) →
      ∀ (y : Vec d), y ∈ cube x m → ∀ l ≤ m, cube y l ⊆ cube x m →
      ∀ q : ℝ, 2 ≤ q → q ≤ (K * γ)⁻¹ → ∀ B : ℝ, 0 ≤ B →
      eLpNorm Θ (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤ ENNReal.ofReal B →
      eLpNorm (fun ω ↦ chainOsc x m (u ω).toFun l y) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * B * (3 : ℝ) ^ ((β + γ) * ((m : ℝ) - l))) := by
  obtain ⟨Ce, δe, hCe, hδe, he⟩ := Prelim.homog_lowerEllipticity_sup_moment d cstar hcstar
  obtain ⟨_, _, hd⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨δd, hδd, hd⟩ := hd cstar hcstar
  obtain ⟨Cp, hCp, hp⟩ := blk_exists_harmonic_oscillation_le d
  let C := (2 * Cp) * Real.sqrt Ce
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, Ce, min δe δd, hC, hCe0, lt_min hδe.1 hδd.1, ?_⟩
  intro γ M hM hrot hγ hg x m u hu hum β Θ henv y hy l hl hly q hq hqC B hB hΘ
  let μ := M.P.toMeasure
  let Z := fun ω ↦ (Annealed.sigmaBar M (l - 1) : ℝ) *
    (lowerEllipticity (1 / 4) (.finite 2) 1 y l (coeffField M.nu m ω))⁻¹
  have hZm : Measurable Z := blk_measurable_inverse_ellipticity d M y l m
  have hZ0 (ω) : 0 ≤ Z ω := by
    let a := (coeffField M.nu m ω : CoeffField d)
    have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR
      (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain hR y l).2.1)
    dsimp only [Z]
    rw [lowerEllipticity_eq hF]
    exact mul_nonneg (Annealed.sigmaBar M (l - 1)).2.le (inv_nonneg.2
      (lambdaSq_pos _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])).le)
  have hγ4 : γ ≤ 1 / 4 := (hg.trans (min_le_left _ _)).trans hδe.2
  have hlin := he γ M hM hrot (hg.trans (min_le_left _ _)) l (1 / 4)
    ⟨hγ4, by norm_num⟩ q (by linarith) hqC 1 (one_mem _) y
  have hZq : eLpNorm Z (ENNReal.ofReal q) μ ≤ ENNReal.ofReal Ce := by
    have hq0 : 0 < q := by linarith
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hq0)
      ENNReal.ofReal_ne_top hZm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, one_div,
      ENNReal.rpow_inv_le_iff hq0]
    refine le_trans (lintegral_mono fun ω ↦ ?_) hlin
    rw [Real.enorm_of_nonneg (hZ0 ω)]
    exact ENNReal.rpow_le_rpow (le_iSup (fun L : {L : ℤ // l - 1 ≤ L} ↦
      ENNReal.ofReal ((Annealed.sigmaBar M (l - 1) : ℝ) *
        (lowerEllipticity (1 / 4) (.finite 2) 1 y l (coeffField M.nu L ω))⁻¹))
        ⟨m, by omega⟩) hq0.le
  let X := fun ω ↦ Real.sqrt (Z ω)
  have hX : eLpNorm X (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (Real.sqrt Ce) := by
    have hXeq : X = (fun ω ↦ ‖Z ω‖ ^ (1 / 2 : ℝ)) :=
      funext fun ω ↦ by simp only [X, Real.norm_of_nonneg (hZ0 _), Real.sqrt_eq_rpow]
    rw [hXeq]
    have hm : ENNReal.ofReal (2 * q) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * q)]
      ring_nf
    rw [eLpNorm_norm_rpow Z hZm.aestronglyMeasurable (show (0 : ℝ) < 1 / 2 by norm_num), hm, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hCe0.le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact ENNReal.rpow_le_rpow hZq (by norm_num)
  have hdiff := ((hd γ M hM).2 (hg.trans (min_le_right _ _)) (l - 1) m (by omega)).2.1
  let D := (3 : ℝ) ^ ((β + γ) * ((m : ℝ) - l))
  have hD : 0 < D := Real.rpow_pos_of_pos three_pos _
  have hpoint : ∀ᵐ ω ∂μ, chainOsc x m (u ω).toFun l y ≤ (2 * Cp * D) * (X ω * Θ ω) := by
    filter_upwards [henv] with ω hω
    let v := (u ω).restrict (cube_isDomain y l).1 hly
    have hv := isDivFormWeakSolutionOn_restrict (cube_isDomain y l).1 hly (hu ω)
    have h := hp M.nu M.nu_pos m l ω y (Annealed.sigmaBar M m) (Annealed.sigmaBar M m).2 v hv
    have henergy := hω y hy l hl
    rw [Set.inter_eq_left.2 hly] at henergy
    have hΘ0 : 0 ≤ Θ ω := nonneg_of_mul_nonneg_right
      ((foEnergy_nonneg _ _ _ _).trans henergy) (Real.rpow_pos_of_pos three_pos _)
    have hratio : Real.sqrt ((Annealed.sigmaBar M m : ℝ) *
        (lowerEllipticity (1 / 4) (.finite 2) 1 y l (coeffField M.nu m ω))⁻¹) ≤
          2 * (3 : ℝ) ^ (γ * ((m : ℝ) - l)) * X ω := by
      let z := (lowerEllipticity (1 / 4) (.finite 2) 1 y l (coeffField M.nu m ω))⁻¹
      let t := (3 : ℝ) ^ (γ * ((m : ℝ) - l))
      have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le (by exact_mod_cast sub_nonneg.2 hl))
      have hz : 0 ≤ z := nonneg_of_mul_nonneg_right (hZ0 ω) (Annealed.sigmaBar M (l - 1)).2
      have hδ : (3 : ℝ) ^ γ ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ4).trans
          (by
            have hh : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt 3 := by
              rw [Real.sqrt_eq_rpow]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact hh.trans (Real.sqrt_le_iff.2 (by norm_num)))
      have hh : (3 : ℝ) ^ (γ * ((m : ℝ) - (↑(l - 1 : ℤ) : ℝ))) = t * (3 : ℝ) ^ γ := by
        dsimp only [t]
        rw [← Real.rpow_add three_pos]
        congr 1
        push_cast
        ring
      rw [hh] at hdiff
      have hd' : (Annealed.sigmaBar M m : ℝ) ≤ 4 * (t * t) * (Annealed.sigmaBar M (l - 1) : ℝ) := by
        refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ (Annealed.sigmaBar M (l - 1)).2.le)
        calc
          _ ≤ 2 * (t * 2) := by gcongr
          _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (zero_le_one.trans ht)]
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hd' hz)).trans_eq ?_
      change Real.sqrt (4 * (t * t) * (Annealed.sigmaBar M (l - 1) : ℝ) * z) = 2 * t * X ω
      rw [show 4 * (t * t) * (Annealed.sigmaBar M (l - 1) : ℝ) * z =
        (2 * t) ^ 2 * ((Annealed.sigmaBar M (l - 1) : ℝ) * z) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * t)]
    change cubeOscillation (cube y l ∩ cube x m) (min l m) (u ω).toFun ≤ _
    rw [min_eq_left hl, Set.inter_eq_left.2 hly]
    change cubeOscillation (cube y l) l v.toFun ≤ _
    refine h.trans ?_
    have hprod : (3 : ℝ) ^ (γ * ((m : ℝ) - l)) * (3 : ℝ) ^ (β * ((m : ℝ) - l)) = D := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    calc
      _ ≤ Cp * (2 * (3 : ℝ) ^ (γ * ((m : ℝ) - l)) * X ω) *
          ((3 : ℝ) ^ (β * ((m : ℝ) - l)) * Θ ω) := by
        gcongr
        · exact foEnergy_nonneg ..
        · exact henergy
      _ = _ := by rw [← hprod]; ring
  refine (eLpNorm_mono_ae_real (g := fun ω ↦ (2 * Cp * D) * (X ω * Θ ω))
    (blk_full_oscillation_measurable hum hy l).aestronglyMeasurable ?_).trans ?_
  · simpa only [Real.norm_of_nonneg (chainOsc_nonneg x m (u _) l y)] using hpoint
  change eLpNorm ((2 * Cp * D) • fun ω ↦ X ω * Θ ω) (ENNReal.ofReal q) μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity)]
  have hprod := blk_eLpNorm_mul_le (by linarith : 0 < q) hX hΘ (Real.sqrt_nonneg _)
  refine (mul_le_mul' le_rfl hprod).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  ring

/-- Moment bound for the full solution on every clipped window used in the
partition forcing. -/
theorem blk_exists_full_oscillation_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C K γ₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      0 < γ → γ ≤ γ₀ → ∀ (x : Vec d) (m : ℤ),
      ∀ (u : (ℤ → ShellField d) → H1Function (cube x m)),
      (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x m) (u ω) 0) →
      StronglyMeasurable (fun ω ↦ (u ω).toScalarL2) →
      ∀ (β : ℝ) (Θ : (ℤ → ShellField d) → ℝ),
      (∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cube x m, ∀ l ≤ m,
        foEnergy (Annealed.sigmaBar M m) M.nu (cube y l ∩ cube x m) (u ω).grad ≤
          (3 : ℝ) ^ (β * ((m : ℝ) - l)) * Θ ω) →
      ∀ (y : Vec d), y ∈ cube x m → cube y (m - 1) ⊆ cube x m →
      ∀ (l : ℤ) (q : ℝ), 2 ≤ q → q ≤ (K * γ)⁻¹ → ∀ B : ℝ, 0 ≤ B →
      eLpNorm Θ (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤ ENNReal.ofReal B →
      eLpNorm (fun ω ↦ chainOsc x m (u ω).toFun l y) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * B * (3 : ℝ) ^ ((β + γ) * ((m : ℝ) - min l m))) := by
  obtain ⟨C, K, δ, hC, hK, hδ, h⟩ := blk_inside_oscillation_moment d cstar hcstar
  let D := Real.sqrt (2 ^ d)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨(1 + D) * C, K, δ, by positivity, hK, hδ, ?_⟩
  intro γ M hM hrot hγ hg x m u hu hum β Θ henv y hy hyV l q hq hqK B hB hΘ
  have h' := h γ M hM hrot hγ hg x m u hu hum β Θ henv
  rcases lt_or_ge l m with hl | hl
  · rw [min_eq_left hl.le]
    refine (h' y hy l hl.le ((chainA_cube_subset y (by omega)).trans hyV) q hq hqK B hB hΘ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC.le (by linarith only [hD])) hB) (by positivity)
  have hx : x ∈ cube x m := by
    rw [chain_mem_cube]
    simp only [sub_self, abs_zero]
    exact fun _ ↦ by positivity
  have he (ω) : chainOsc x m (u ω).toFun m x = cubeOscillation (cube x m) m (u ω).toFun := by
    simp [chainOsc]
  have htop := h' x hx m le_rfl subset_rfl q hq hqK B hB hΘ
  simp only [he, sub_self, mul_zero, Real.rpow_zero, mul_one] at htop
  have hp (ω) : chainOsc x m (u ω).toFun l y ≤ D * cubeOscillation (cube x m) m (u ω).toFun := by
    have h' := cubeOscillation_le_of_subset_box (isBox_cube x m) (isBox_cube_inter hy l)
      Set.inter_subset_right (u ω).memL2
    unfold chainOsc
    rw [min_eq_right hl]
    rw [min_eq_right hl, sub_self, zpow_zero, one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (blk_large_clipped_volume_ratio hy hl)) (by
        unfold cubeOscillation
        exact mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)))
  rw [min_eq_right hl, sub_self, mul_zero, Real.rpow_zero, mul_one]
  refine (eLpNorm_mono_ae_real (g := fun ω ↦ D * cubeOscillation (cube x m) m (u ω).toFun)
    (blk_full_oscillation_measurable hum hy l).aestronglyMeasurable (.of_forall fun ω ↦ ?_)).trans ?_
  · rw [Real.norm_of_nonneg (chainOsc_nonneg x m (u ω).toFun l y)]
    exact hp ω
  change eLpNorm (D • fun ω ↦ cubeOscillation (cube x m) m (u ω).toFun)
      (ENNReal.ofReal q) M.P.toMeasure ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hD.le]
  refine (mul_le_mul' le_rfl htop).trans ?_
  rw [← ENNReal.ofReal_mul hD.le]
  exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg hC.le hB])

end AnomalousScaling.Block
