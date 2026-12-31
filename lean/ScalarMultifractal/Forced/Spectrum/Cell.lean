module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Root.ExpA.Far
import IntermittentField.Exponents.Oscillation.Limit.Meas
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import ScalarMultifractal.Forced.Comparison.Load
import ScalarMultifractal.Forced.Comparison.Resolvent
import ScalarMultifractal.Forced.Cube.Cutoff
import ScalarMultifractal.Forced.Cube.Load
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Trunc.Main

/-!
# Energy and mean gradient of the viscous resolvent on one cube (proof of Proposition 13.6)

Source: `sections/14-forced.tex:191-197, 209-211`, with Lemma 13.2. On `V = x + □_r` let
`Z ≥ 1 + e(V; K)` for infinitely many `K`. Then the energy of `θ^ν` on `x + □_{r-2}` is at most
`C Z⁷ σ̄_r (M(V; θ^ν)² + Φ²)`, and `σ̄_r |(∇θ^ν)_V|²` is at most `C Z⁴ (⨍_V ν|∇θ^ν|² + σ̄_r Φ²)`,
where `Φ = √γ 3^{(1-γ)r} c` and `|f| ≤ c`. The bounds hold for the resolvents with the shells up to
`K`, and these converge.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder IntermittentField LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The first term of the negative Besov norm: `3^{r/2} |(F)_V|² ≤ [F]²_{B^{-1/4}(V)}`. -/
private theorem average_le_besovNegSeminorm (x : Vec d) (r : ℤ) (F : Vec d → Vec d) :
    ENNReal.ofReal ((3 : ℝ) ^ ((r : ℝ) / 2)) *
      ENNReal.ofReal (vecNormSq (volumeAverageVec (cube x r) F)) ≤
      besovNegSeminorm (1 / 4) 1 x r F ^ 2 := by
  rw [besovNegSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  have h : x + (3 : ℝ) ^ r • (fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = x := by ext; simp
  rw [show r - ((0 : ℕ) : ℤ) = r by simp, Fresh.cellIndex_self_eq_singleton, finsum_mem_singleton,
    Set.ncard_singleton,
    compare_rotCube_one, Nat.cast_one, div_one, h]
  congr 3
  ring

/-- The two bounds for the resolvent with the shells up to `K ≥ r`. -/
private theorem truncated_cell_bounds (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))), (∀ᵐ x, |f x| ≤ c) →
    ∀ (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (K : ℤ),
    isWholeSpaceWeakResolvent hγ
      ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ⟨M.nu, M.nu_pos⟩ lam f u →
    ∀ (x : Vec d) (r : ℤ) (Z : ℝ), 1 + cubeError M K x r (1 / 32) ω ≤ Z →
      volumeAverage (cube x (r - 2)) (fun y ↦ M.nu * ‖u.2 y‖ ^ 2) ≤ C * Z ^ 7 * (sigmaBar M r *
        (cubeOscillation (cube x r) r u.1 ^ 2 +
          (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) * c) ^ 2)) ∧
      sigmaBar M r * vecNormSq (volumeAverageVec (cube x r) fun y ↦ WithLp.ofLp (u.2 y)) ≤
        C * Z ^ 4 * (volumeAverage (cube x r) (fun y ↦ M.nu * ‖u.2 y‖ ^ 2) +
          sigmaBar M r * (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) * c) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨CF, γ₀, hCF, hγ₀, HF⟩ := viscousResolvent_load d hd hcstar
  obtain ⟨C₁, hC₁, H₁⟩ := foCube_load d
  obtain ⟨C₂, hC₂, H₂⟩ := loadedCube_gamma d
  set D : ℝ := 1 + C₂ * CF ^ 2 with hD
  have hD1 : 1 ≤ D := by rw [hD]; have : 0 ≤ C₂ * CF ^ 2 := by positivity
                         linarith only [this]
  refine ⟨C₁ * D, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ0 hγ ω hω lam c hlam hc f hf u K hu x r Z hZ
  obtain ⟨U, F, hU, hUg, hF, hw, hload⟩ := HF M hM hγ0 hγ _ hlam hc f u hu hf x r
  obtain ⟨S, hS, hcoeff⟩ := coeffField_eq_anchoredStream_truncateShells hγ M.nu K hω
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  set Φ : ℝ := Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) * c with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hQ := cube_isDomain x r
  have : IsFiniteMeasure (volume.restrict (cube x r)) :=
    isFiniteMeasure_restrict.2 hQ.2.1.measure_lt_top.ne
  -- the field and its symmetric part
  set a : CoeffField d := fun y ↦ M.nu • (1 : Mat d) +
    anchoredStream hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ y with ha
  have hS' : matTranspose (-S) = -(-S) := (Matrix.transpose_neg S).trans (congrArg Neg.neg hS)
  have hea (y : Vec d) : a y = coeffField M.nu K ω y + -S := by
    rw [show coeffField M.nu K ω y = _ from hcoeff y, add_neg_cancel_right]
  have hell : IsUniformlyElliptic (cube x r) a := by
    rw [show a = fun y ↦ coeffField M.nu K ω y + -S from funext hea]
    exact (coeffField_isUniformlyElliptic M.nu_pos K ω hQ.2.1).add_constant_skew hS'
  have hsym (y ζ : Vec d) : vecDot ζ (matVecMul (a y) ζ) = M.nu * vecNormSq ζ := by
    have hsp : symmPart (a y) = M.nu • (1 : Mat d) := by
      rw [hea, ← osa_symmPart_coeffField M.nu K ω y, ← sub_neg_eq_add, neg_neg, foSymmPart_sub hS]
    rw [← vecDot_matVecMul_symmPart, hsp]
    simp only [matVecMul, vecNormSq, vecDot, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- the shift
  set H : Mat d := Root.rootCutoffShift M.nu 1 x r K ω + -S with hH
  have hHs : matTranspose H = -H := by
    rw [hH, neg_add, ← hS', ← Root.rootCutoffShift_isSkew M.nu 1 x r K ω]
    exact Matrix.transpose_add _ _
  have hZ' : 1 + homogErrorS (1 / 32) 1 x r (fun y ↦ a y - H) (sigmaBar M r) ≤ Z := by
    refine le_of_eq_of_le ?_ hZ
    rw [cubeError]
    congr 2
    funext y
    rw [hea, hH, add_sub_add_right_eq_sub]
  obtain ⟨hfin, hΓ⟩ := H₂ M x r F (CF * Φ) (by positivity) (by
    simpa only [hΦ, mul_assoc] using hload x r le_rfl subset_rfl)
  obtain ⟨h₁, -, h₃⟩ := H₁ x r a M.nu _ Z H M.nu_pos hσ hell hsym hHs hZ' U F hF hfin hw
  have hZ1 : 1 ≤ Z := by
    refine le_trans ?_ hZ
    have h := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 x r
      (fun z ↦ coeffField M.nu K ω z - Root.rootCutoffShift M.nu 1 x r K ω) (sigmaBar M r)
    exact le_add_of_nonneg_right h
  have hsq (y : Vec d) : vecNormSq (U.grad y) = ‖u.2 y‖ ^ 2 := by
    rw [hUg, EuclideanSpace.norm_sq_eq, vecNormSq, vecDot]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [hsq, hU] at h₁ h₃
  rw [hUg] at h₁
  set E := volumeAverage (cube x r) fun y ↦ M.nu * ‖u.2 y‖ ^ 2
  have hE : 0 ≤ E := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (sq_nonneg _))
  set Γ := (sigmaBar M r)⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2) * (fracSeminorm (1 / 4) (cube x r) F).toReal ^
    2
  have hΓ' : Γ ≤ D * (sigmaBar M r * Φ ^ 2) := by
    have h0 : 0 ≤ sigmaBar M r * Φ ^ 2 := by positivity
    refine hΓ.trans ?_
    rw [hD]
    linarith only [h0]
  constructor
  · have h0 : 0 ≤ sigmaBar M r * cubeOscillation (cube x r) r u.1 ^ 2 := by positivity
    calc _ ≤ _ := h₃
      _ ≤ C₁ * Z ^ 7 * (D * (sigmaBar M r * cubeOscillation (cube x r) r u.1 ^ 2) + D *
        (sigmaBar M r * Φ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left h0 hD1) hΓ') (by positivity)
      _ = _ := by ring
  · have h3 : (0 : ℝ) < (3 : ℝ) ^ ((r : ℝ) / 2) := by positivity
    have h := (mul_le_mul' le_rfl (average_le_besovNegSeminorm x r _)).trans h₁
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add three_pos,
      neg_add_cancel,
      Real.rpow_zero, mul_one, ← ENNReal.ofReal_mul hσ.le, ENNReal.ofReal_le_ofReal_iff
        (by positivity)] at h
    calc _ ≤ _ := h
      _ ≤ C₁ * Z ^ 4 * (D * E + D * (sigmaBar M r * Φ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hE hD1) hΓ') (by positivity)
      _ = _ := by ring

/-- **The energy and the mean gradient of one cube.** `v` is the resolvent `θ^ν` for all shells and
`|f| ≤ c`. -/
theorem viscousResolvent_cell_bounds (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))), (∀ᵐ x, |f x| ≤ c) →
    ∀ (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ⟨M.nu, M.nu_pos⟩ lam f u →
    ∀ (x : Vec d) (r : ℤ) (Z : ℝ), (∃ᶠ K : ℤ in atTop, 1 + cubeError M K x r (1 / 32) ω ≤ Z) →
      volumeAverage (cube x (r - 2)) (fun y ↦ M.nu * ‖u.2 y‖ ^ 2) ≤ C * Z ^ 7 * (sigmaBar M r *
        (cubeOscillation (cube x r) r u.1 ^ 2 +
          (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) * c) ^ 2)) ∧
      sigmaBar M r * vecNormSq (volumeAverageVec (cube x r) fun y ↦ WithLp.ofLp (u.2 y)) ≤
        C * Z ^ 4 * (volumeAverage (cube x r) (fun y ↦ M.nu * ‖u.2 y‖ ^ 2) +
          sigmaBar M r * (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) * c) ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := truncated_cell_bounds d hd hcstar
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ M hM hγ0 hγ ω hω lam c hlam hc f hf u hu x r Z hZ
  choose w hw using fun K : ℤ ↦ (existsUnique_viscousResolvent hd hγ
    ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ⟨M.nu, M.nu_pos⟩ hlam f).exists
  have hlim := tendsto_viscousResolvent_truncateShells hd hγ hω ⟨M.nu, M.nu_pos⟩ hlam f u hu w hw
  have hgrad : Tendsto (fun K ↦ (w K).2) atTop (𝓝 u.2) := (continuous_snd.tendsto u).comp hlim
  have hQ := cube_isDomain x r
  have hen (r : ℤ) : Tendsto (fun K ↦ volumeAverage (cube x r) fun y ↦ M.nu * ‖(w K).2 y‖ ^ 2) atTop
      (𝓝 (volumeAverage (cube x r) fun y ↦ M.nu * ‖u.2 y‖ ^ 2)) := by
    simp only [volumeAverage, integral_const_mul]
    exact ((tendsto_setIntegral_norm_sq_of_tendsto_L2 hgrad (cube x r)).const_mul M.nu).const_mul _
  have hosc : Tendsto (fun K ↦ cubeOscillation (cube x r) r (w K).1) atTop
      (𝓝 (cubeOscillation (cube x r) r u.1)) := by
    have h := exosc_continuous_oscillation hQ.1.measurableSet hQ.2.1
      (ENNReal.toReal_pos (hQ.1.measure_pos volume hQ.2.2).ne' hQ.2.1.measure_lt_top.ne)
        (Set.subset_univ _) 0 r
    simp only [show ∀ x : Vec d, vecDot 0 x = 0 from fun x ↦ by simp [vecDot], zero_add] at h
    exact (h.tendsto _).comp ((continuous_fst.tendsto u).comp hlim)
  have havg := tendsto_volumeAverageVec_of_tendsto_L2 hgrad hQ.1.measurableSet
    hQ.2.1.measure_lt_top.ne
  have hnorm : Continuous fun v : Vec d ↦ vecNormSq v := by unfold vecNormSq vecDot; fun_prop
  constructor
  · exact le_of_tendsto_of_tendsto_of_frequently (hen _)
      ((((hosc.pow 2).add_const _).const_mul _).const_mul _)
      (hZ.mono fun K hK ↦ (H M hM hγ0 hγ hω hlam hc f hf (w K) K (hw K) x r Z hK).1)
  · exact le_of_tendsto_of_tendsto_of_frequently (((hnorm.tendsto _).comp havg).const_mul _)
      (((hen r).add_const _).const_mul _)
      (hZ.mono fun K hK ↦ (H M hM hγ0 hγ hω hlam hc f hf (w K) K (hw K) x r Z hK).2)

end ScalarMultifractal.Forced
