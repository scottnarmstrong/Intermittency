module

public import ScalarMultifractal.Thin.Block.Comparison
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Ext.Increment.CellSlope
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Projections.Coefficients
import IntermittentField.Local.Base.Comparison
import IntermittentField.Exponents.Oscillation.Limit.Meas
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Setting.Affine
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Dimension.Local.Solution

/-! # Mean gradients on balanced cells (Lemma 9.16)

Source: `sections/09-thin.tex:201-213`. Let the cell `I = x + □_l` pass the tests `(b, t)` and let `w` be a
finite family of solutions on `V_I` with `D_{V_I} ≤ K D_I` and with the affine minimizers `c_a + ζ_a · y` on
`W_I`. For `b` large and `t`, `γ` small, the means of the gradients on `I` and the affine excesses on `W_I` are
close to the slopes: `|⨍_I ∇w_a - ζ_a| ≤ η |ζ|` and `E(w_a, W_I) ≤ η |ζ|`, and `c_P D_I ≤ σ̄_{l+2} |ζ|²`. The mean
gradient is compared with the slope by the weak norms of *Quenched intermittency* instead of the slabs of Step 3. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open ScalarMultifractal.Dimension.Local ScalarMultifractal.Thin.Block

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The coefficient field minus a constant skew matrix is elliptic. -/
private theorem elliptic_sub_skew (M : ABKModel d) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    {S : Mat d} (hS : matTranspose S = -S) : IsUniformlyElliptic U fun p ↦ coeffField M.nu 0 ω p - S := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  simpa only [sub_eq_add_neg] using AnomalousScaling.IsUniformlyElliptic.add_constant_skew
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω hU) ((Matrix.transpose_neg S).trans (congrArg Neg.neg hS))

/-- The normalized `L²` norm on the central subcube. -/
private theorem normalizedL2On_central_le (x : Vec d) (k : ℤ) {f : Vec d → ℝ}
    (hf : Integrable (fun y ↦ f y ^ 2) (volume.restrict (cube x (k + 2)))) :
    normalizedL2On (cube x (k + 1)) f ≤ Real.sqrt ((3 : ℝ) ^ d) * normalizedL2On (cube x (k + 2)) f := by
  have h := volumeAverage_cube_le_add_nat x (k + 1) 1 (f := fun y ↦ f y ^ 2) (fun y ↦ sq_nonneg _)
    (by rwa [show k + 1 + ((1 : ℕ) : ℤ) = k + 2 by push_cast; ring])
  rw [show k + 1 + ((1 : ℕ) : ℤ) = k + 2 by push_cast; ring, mul_one] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul (by positivity) _)

/-- The normalized energy as the root of an average. -/
private theorem foEnergy_eq_sqrt {σ ν : ℝ} (hσ : 0 ≤ σ) (hν : 0 ≤ ν) (U : Set (Vec d)) (g : Vec d → Vec d) :
    FirstOrder.foEnergy σ ν U g = Real.sqrt (σ⁻¹ * volumeAverage U fun y ↦ ν * vecNormSq (g y)) := by
  have h : volumeAverage U (fun y ↦ ν * vecNormSq (g y)) = ν * volumeAverage U fun y ↦ vecNorm (g y) ^ 2 := by
    simp only [volumeAverage, integral_const_mul, vecNorm_sq_eq_vecNormSq]
    ring
  rw [h, Real.sqrt_mul (inv_nonneg.2 hσ), Real.sqrt_mul hν, Real.sqrt_inv]
  rfl

/-- The error on the central subcube, with the shift and the diffusivity of the larger cube. -/
private theorem error_central_le [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (k : ℤ) :
    homogErrorS (1 / 16) 1 x (k + 1)
        (fun p ↦ coeffField M.nu 0 ω p - Root.rootCutoffShift M.nu 1 x (k + 2) 0 ω) (sigmaBar M (k + 2)) ≤
      3 * cubeError M 0 x (k + 2) (1 / 32) ω := by
  have hS := Root.rootCutoffShift_isSkew M.nu 1 x (k + 2) 0 ω
  have hU := cube_isDomain x (k + 2)
  have hell : IsUniformlyElliptic (rotCube 1 x (k + 2))
      (fun p ↦ coeffField M.nu 0 ω p - Root.rootCutoffShift M.nu 1 x (k + 2) 0 ω) := by
    rw [compare_rotCube_one]
    exact elliptic_sub_skew M ω hU.2.1 hS
  have h := homogErrorS_subcube_le (one_mem _) hell (s := 1 / 32) (by norm_num)
    (Annealed.sigmaBar M (k + 2)).2 1 (z := 0) (Proof.recurrence_zero_mem_cellIndex d _ _)
  have e : x + (3 : ℝ) ^ (k + 2 - ((1 : ℕ) : ℤ)) • (fun i ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = x := by
    ext i
    simp
  rw [e, show k + 2 - ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at h
  have h3 : (3 : ℝ) ^ ((1 / 32 : ℝ) * ((1 : ℕ) : ℝ)) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num :
      (1 / 32 : ℝ) * ((1 : ℕ) : ℝ) ≤ 1)).trans_eq (Real.rpow_one 3)
  exact (homogErrorS_antitone (by norm_num) (by norm_num) 1 x (k + 1) _ _).trans
    (h.trans (mul_le_mul_of_nonneg_right h3 (homogErrorS_nonneg (by norm_num) _ _ _ _ _)))

/-- **The mean gradient of one solution**: `|⨍_I ∇w - ζ| ≤ C (E(w, W) + e(W; 0) (σ̄⁻¹ ⨍_W ν|∇w|²)^{1/2})`. -/
private theorem exists_mean_gradient_component (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (k : ℤ),
      ∀ u : H1Function (cube x (k + 2)), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x (k + 2)) u 0 →
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (k + 2)) u.toFun c ζ →
      vecNorm (volumeAverageVec (cube x k) u.grad - ζ) ≤
        C * (affineExcessScaled (k + 2) (cube x (k + 2)) u.toFun +
          cubeError M 0 x (k + 2) (1 / 32) ω * Real.sqrt ((sigmaBar M (k + 2))⁻¹ *
            volumeAverage (cube x (k + 2)) fun y ↦ M.nu * vecNormSq (u.grad y))) := by
  obtain ⟨C₂, hC₂, H₂⟩ := inc_cell_slope_comparison d hd
  set A : ℝ := 3 * Real.sqrt ((3 : ℝ) ^ d) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨C₂ * A, mul_pos hC₂ hA0, fun M ω x k u hu c ζ hζ ↦ ?_⟩
  have hσ : 0 < sigmaBar M (k + 2) := (Annealed.sigmaBar M (k + 2)).2
  have h₁₂ : cube x (k + 1) ⊆ cube x (k + 2) := chainA_cube_subset x (by omega)
  let v := u.restrict (cube_isDomain x (k + 1)).1 h₁₂
  have hv := isDivFormWeakSolutionOn_restrict (cube_isDomain x (k + 1)).1 h₁₂ hu
  let S := Root.rootCutoffShift M.nu 1 x (k + 2) 0 ω
  have hS : matTranspose S = -S := Root.rootCutoffShift_isSkew M.nu 1 x (k + 2) 0 ω
  refine (H₂ x k _ (elliptic_sub_skew M ω (cube_isDomain x (k + 1)).2.1 hS) M.nu M.nu_pos
    (.of_forall fun p ↦ (Algsuperdiff.Section4.Provider.ExcessDecay.symmPart_sub_const_of_skew hS _).trans
      (FirstOrder.osa_symmPart_coeffField M.nu 0 ω p)) _ hσ v ((localBase_solution_sub_skew hS v).2 hv) c ζ).trans ?_
  have hz : (3 : ℝ) ^ (-(k + 1)) = 3 * (3 : ℝ) ^ (-(k + 2)) := by
    rw [show -(k + 1) = 1 + -(k + 2) by ring, zpow_one_add₀ three_ne_zero]
  rw [mul_assoc C₂, mul_add A]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₂.le
  · have h := normalizedL2On_central_le x k (u.memL2.sub (memLp_affineEval c ζ x (k + 2))).integrable_sq
    have hE : normalizedL2On (cube x (k + 2)) (u.toFun - affineEval c ζ) = affineExcessRaw (cube x (k + 2)) u.toFun := hζ
    rw [hE] at h
    calc _ ≤ (3 : ℝ) ^ (-(k + 1)) * (Real.sqrt ((3 : ℝ) ^ d) * affineExcessRaw (cube x (k + 2)) u.toFun) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
          rw [hz, affineExcessScaled, hA]
          ring
  · have hgi : Integrable (fun y ↦ vecNorm (u.grad y) ^ 2) (volume.restrict (cube x (k + 2))) := by
      simp only [vecNorm_sq_eq_vecNormSq]
      exact compare_integrable_vecNormSq u.grad_memVectorL2
    have hen : FirstOrder.foEnergy (sigmaBar M (k + 2)) M.nu (cube x (k + 1)) v.grad ≤
        Real.sqrt ((3 : ℝ) ^ d) * FirstOrder.foEnergy (sigmaBar M (k + 2)) M.nu (cube x (k + 2)) u.grad := by
      have h := mul_le_mul_of_nonneg_left (normalizedL2On_central_le x k hgi)
        (show 0 ≤ (Real.sqrt (sigmaBar M (k + 2)))⁻¹ * Real.sqrt M.nu by positivity)
      refine le_trans (le_of_eq ?_) (h.trans_eq ?_) <;> unfold FirstOrder.foEnergy <;> ring_nf
      rfl
    rw [foEnergy_eq_sqrt hσ.le M.nu_pos.le (cube x (k + 2))] at hen
    refine (mul_le_mul (error_central_le M ω x k) hen (FirstOrder.foEnergy_nonneg _ _ _ _)
      (mul_nonneg zero_le_three (homogErrorS_nonneg (by norm_num) _ _ _ _ _))).trans_eq ?_
    rw [hA]
    ring

/-- **Lemma 9.16, the slopes.** If the cell `I = x + □_l` passes the tests `(b, t)` and the family `w` of
solutions on `V_I` has `D_{V_I} ≤ K D_I`, then the mean gradients on `I` and the affine excesses on `W_I` are
within `η |ζ|` of the slopes and of zero, and `c_P D_I ≤ σ̄_{l+2} |ζ|²`. -/
theorem exists_mean_gradient (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cexc : ℝ, 0 < Cexc ∧ ∀ K η : ℝ, 1 ≤ K → 0 < η →
    ∃ (b₂ : ℕ) (t₂ γ₇ : ℝ), 2 ≤ b₂ ∧ t₂ ∈ Set.Ioc 0 1 ∧ γ₇ ∈ Set.Ioc 0 1 ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₇ →
    ∀ (b : ℕ) (t : ℝ), b₂ ≤ b → t ∈ Set.Ioc 0 t₂ → Cexc * b * t ≤ 1 →
    ∀ (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d), PassesTests γ M b t x l ω →
    ∀ (ι : Type) [Fintype ι] (w : ι → H1Function (cube x (l + 2 + b))),
      (∀ a, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x (l + 2 + b)) (w a) 0) →
    ∀ (c : ι → ℝ) (ζ : ι → Vec d),
      (∀ a, IsAffineMinimizer (cube x (l + 2)) (w a).toFun (c a) (ζ a)) →
      energyOn M.nu (cube x (l + 2 + b)) (fun a ↦ (w a).grad) ≤
        K * energyOn M.nu (cube x l) (fun a ↦ (w a).grad) →
      (∀ a, vecNorm (volumeAverageVec (cube x l) (w a).grad - ζ a) ≤ η * Real.sqrt (slopeSq ζ)) ∧
      (∀ a, affineExcessScaled (l + 2) (cube x (l + 2)) (w a).toFun ≤ η * Real.sqrt (slopeSq ζ)) ∧
      cP d * energyOn M.nu (cube x l) (fun a ↦ (w a).grad) ≤ sigmaBar M (l + 2) * slopeSq ζ := by
  obtain ⟨-, εs, C', Cch, -, hεs, hC', hCch, H⟩ := exists_localComparison_solution d hd
  obtain ⟨Cc, γ₁, hCc, hγ₁, H⟩ := H cstar hc
  obtain ⟨CP, Ce, hCP, hCe, HP⟩ := exists_cell_comparison d hd cstar hc
  obtain ⟨Cg, hCg, HG⟩ := exists_mean_gradient_component d hd
  have hcP := cP_pos d
  refine ⟨Ce + 2 * C' * Cch, by positivity, fun K η hK hη ↦ ?_⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨b₀, t₀, γ₂, hb₀, ht₀, hγ₂, HP⟩ := HP K (1 / 4) hK ⟨by norm_num, le_rfl⟩
  set A₁ : ℝ := Real.sqrt (Cc * K * (cP d)⁻¹) with hA₁
  set A₂ : ℝ := Real.sqrt (CP * K) with hA₂
  set B : ℝ := (1 + Cg) * (Cc * A₁ + A₂ + 1) with hB
  have hB0 : 0 < B := by positivity
  set ρ : ℝ := η / B with hρ
  have hρ0 : 0 < ρ := div_pos hη hB0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hρ0) (by norm_num : (3 : ℝ)⁻¹ < 1)
  refine ⟨max b₀ (4 * m), min (min t₀ εs) (ρ / 2), min γ₁ γ₂, hb₀.trans (le_max_left _ _),
    ⟨lt_min (lt_min ht₀.1 hεs.1) (half_pos hρ0), (min_le_left _ _).trans ((min_le_left _ _).trans ht₀.2)⟩,
    ⟨lt_min hγ₁.1 hγ₂.1, (min_le_right _ _).trans hγ₂.2⟩, ?_⟩
  intro γ M hM hγ b t hb ht hbt x l ω hT ι _ w hw c ζ hcζ hbal
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have g1 : t ≤ t₀ := ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : t ≤ εs := ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : t ≤ ρ / 2 := ht.2.trans (min_le_right _ _)
  have hbt0 : 0 ≤ (b : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.1.le
  have hbt1 : Ce * b * t ≤ 1 := by
    have : 0 ≤ 2 * C' * Cch * (b * t) := by positivity
    linarith only [hbt, this]
  have hbt2 : 2 * C' * Cch * b * t ≤ 1 := by
    have : 0 ≤ Ce * (b * t) := by positivity
    linarith only [hbt, this]
  obtain ⟨hV, hl0, he1, he2, hZ⟩ := id hT
  obtain ⟨h1, h2, -, h4⟩ := HP γ M hM (hγ.trans (min_le_right _ _)) b t
    ((le_max_left _ _).trans hb) ⟨ht.1, g1⟩ hbt1 x l ω hT ι w hw c ζ hcζ hbal
  set EV := energyOn M.nu (cube x (l + 2 + b)) fun a ↦ (w a).grad with hEV
  set EI := energyOn M.nu (cube x l) fun a ↦ (w a).grad
  set R := Real.sqrt (slopeSq ζ) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = slopeSq ζ := Real.sq_sqrt (slopeSq_nonneg ζ)
  set τ : ℝ := (3 : ℝ) ^ (-((b : ℝ) / 4)) + t with hτ
  have hτ0 : 0 ≤ τ := add_nonneg (by positivity) ht.1.le
  have htτ : t ≤ τ := le_add_of_nonneg_left (by positivity)
  have hτρ : τ ≤ ρ := by
    have h3 : (3 : ℝ) ^ (-((b : ℝ) / 4)) ≤ ρ / 2 := by
      refine le_trans ?_ hm.le
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      have : ((4 * m : ℕ) : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
      push_cast at this
      linarith only [this]
    linarith only [h3, g3]
  -- one component
  have hle (T : Set (Vec d)) (a : ι) : volumeAverage T (fun y ↦ M.nu * vecNormSq ((w a).grad y)) ≤
      energyOn M.nu T fun a ↦ (w a).grad :=
    Finset.single_le_sum (f := fun a ↦ volumeAverage T fun y ↦ M.nu * vecNormSq ((w a).grad y))
      (fun a _ ↦ volumeAverage_energy_nonneg M.nu_pos.le T _) (Finset.mem_univ a)
  have hexc (a : ι) : affineExcessScaled (l + 2) (cube x (l + 2)) (w a).toFun ≤ Cc * A₁ * τ * R := by
    obtain ⟨h5, -, h6, -⟩ := H γ M hM (hγ.trans (min_le_left _ _)) b l (by lia) x t ⟨ht.1, g2⟩ hbt2 ω
      he1 he2 (w a) (hw a) (c a) (ζ a) (hcζ a)
    set N := cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) (w a).toFun
    have h7 : N ≤ A₁ * R := by
      have h8 : sigmaBar M (l + 2) * N ^ 2 ≤ sigmaBar M (l + 2) * (Cc * K * (cP d)⁻¹ * R ^ 2) := by
        have h9 : EI ≤ (cP d)⁻¹ * (sigmaBar M (l + 2) * slopeSq ζ) := by
          rwa [inv_mul_eq_div, le_div_iff₀' hcP]
        calc sigmaBar M (l + 2) * N ^ 2 ≤ Cc * EV := h5.trans (by gcongr; exact hle _ a)
          _ ≤ Cc * (K * ((cP d)⁻¹ * (sigmaBar M (l + 2) * slopeSq ζ))) := by
            have := hbal.trans (mul_le_mul_of_nonneg_left h9 hK0.le)
            gcongr
          _ = _ := by rw [hR2]; ring
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hA₁, Real.sq_sqrt (by positivity)]
      exact le_of_mul_le_mul_left h8 hσ
    refine h6.trans ((mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by ring))
  have hfin {X : ℝ} (hX : 0 ≤ X) (hXB : X ≤ B) : X * τ * R ≤ η * R := by
    refine mul_le_mul_of_nonneg_right ?_ hR0
    calc X * τ ≤ B * ρ := mul_le_mul hXB hτρ hτ0 hB0.le
      _ = η := by rw [hρ]; field_simp
  have hA10 : 0 ≤ Cc * A₁ := by positivity
  have hA20 : 0 ≤ A₂ := Real.sqrt_nonneg _
  refine ⟨fun a ↦ ?_, fun a ↦ (hexc a).trans (hfin hA10 ?_), h1⟩
  · have hWV : cube x (l + 2) ⊆ cube x (l + 2 + b) := chainA_cube_subset x (by lia)
    have h5 := HG M ω x l ((w a).restrict (cube_isDomain x (l + 2)).1 hWV)
      (isDivFormWeakSolutionOn_restrict (cube_isDomain x (l + 2)).1 hWV (hw a)) (c a) (ζ a) (hcζ a)
    have h6 : Real.sqrt ((sigmaBar M (l + 2))⁻¹ *
        volumeAverage (cube x (l + 2)) fun y ↦ M.nu * vecNormSq ((w a).grad y)) ≤ A₂ * R := by
      rw [hA₂, hR, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_mul_le_iff₀ hσ]
      exact (hle _ a).trans (h4.trans_eq (by ring))
    have h7 : cubeError M 0 x (l + 2) (1 / 32) ω ≤ τ :=
      (he1 _ (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)).trans htτ
    refine h5.trans ((mul_le_mul_of_nonneg_left (add_le_add (hexc a)
      (mul_le_mul h7 h6 (Real.sqrt_nonneg _) hτ0)) hCg.le).trans ?_)
    refine le_trans (le_of_eq ?_) (hfin (X := Cg * (Cc * A₁ + A₂)) (by positivity) ?_)
    · ring
    · rw [hB]
      linarith only [mul_nonneg hCg.le hA10, mul_nonneg hCg.le hA20, hCg, hA10, hA20]
  · rw [hB]
    linarith only [mul_nonneg hCg.le hA10, mul_nonneg hCg.le hA20, hCg, hA10, hA20]

end ScalarMultifractal.Thin.Rates
