module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import ScalarMultifractal.Forced.Comparison.Stream
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShell4.DriftProduct
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Projections.ShellBudget
import IntermittentField.Frozen.pathError_eq_cubeError
import IntermittentField.Inviscid.Cell.Div
import ScalarMultifractal.Forced.Cube.Cutoff

/-! # The forcing of the omitted shells (Lemma 13.7, Step 3)

Source: `sections/14-forced.tex:232`. `loadedCube_shellForcing` bounds the forcing
`g₂ = (φ - (φ)_W) ∇·(k_m - k_{l+2})` on `W = x + □_{l+2}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
  Algsuperdiff.Section5.Support
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `M(W; φ) + 3^{-3r/4} 𝔥_{1/4}(φ; W) ≤ C (σ̄_r⁻¹ (E + Γ))^{1/2}` on a cube `W = x + □_r` with
`e(W; m) ≤ 1`. -/
private theorem loadedCube_foOsc (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) {r m : ℤ}, r ≤ m →
      pathError M.nu (sigmaBar M) ∅ 1 ω x r m ≤ 1 →
      ∀ (φ : H1Function (cube x r)) (g : Vec d → Vec d), MemVectorL2 (cube x r) g →
      ∀ Φ : ℝ, 0 ≤ Φ → sizeDelta (sigmaBar M) r (cube x r) g ≤ ENNReal.ofReal Φ →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x r) φ g →
      foOsc (1 / 4) x r φ.toFun ≤ ENNReal.ofReal (C * Real.sqrt ((sigmaBar M r)⁻¹ *
        (volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (φ.grad y)) + sigmaBar M r * Φ ^ 2))) :=
          by
  obtain ⟨C₁, hC₁, H₁⟩ := loadedCube_bounds d
  obtain ⟨C₂, hC₂, H₂⟩ := loadedCube_gamma d
  obtain ⟨K, hK, HK⟩ := exists_fracSeminorm_le_besovNegSeminorm_grad d (t := 1 / 4) (σ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(1 + K) * Real.sqrt (C₁ * C₂), one_le_mul_of_one_le_of_one_le (by linarith only [hK])
    (Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le hC₁ hC₂)), ?_⟩
  intro M ω x r m hrm he φ g hg Φ hΦ hload hφ
  obtain ⟨hfin, hΓ⟩ := H₂ M x r g Φ hΦ hload
  obtain ⟨h₁, h₂, -⟩ := H₁ M ω x hrm he φ g hg hfin hφ
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  set E := volumeAverage (cube x r) fun y ↦ M.nu * vecNormSq (φ.grad y)
  have hE : 0 ≤ E := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  set T := Real.sqrt (C₁ * C₂) * Real.sqrt ((sigmaBar M r)⁻¹ * (E + sigmaBar M r * Φ ^ 2)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hle : C₁ * (E + (sigmaBar M r)⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2) *
    (fracSeminorm (1 / 4) (cube x r) g).toReal ^ 2) ≤
      sigmaBar M r * T ^ 2 := by
    rw [hT, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hE hC₂) hΓ)
      (zero_le_one.trans hC₁)
    refine h.trans_eq ?_
    field_simp
  have hosc : cubeOscillation (cube x r) r φ.toFun ≤ T :=
    le_of_sq_le_sq (le_of_mul_le_mul_left (h₂.trans hle) hσ) hT0
  set q : ℝ := (3 : ℝ) ^ ((r : ℝ) / 4) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos three_pos _
  have hbes : besovNegSeminorm (1 / 4) 1 x r φ.grad ≤ ENNReal.ofReal (q * T) := by
    have hp : 0 < sigmaBar M r * (3 : ℝ) ^ (-((r : ℝ) / 2)) := by positivity
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1
        ((h₁.trans (ENNReal.ofReal_le_ofReal hle)).trans_eq ?_))
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hp.le]
    have : (3 : ℝ) ^ (-((r : ℝ) / 2)) * q ^ 2 = 1 := by
      rw [hq, ← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
      convert Real.rpow_zero (3 : ℝ) using 2
      push_cast
      ring
    congr 1
    linear_combination -(sigmaBar M r * T ^ 2) * this
  have hfrac := HK 1 (one_mem _) x r
  rw [compare_rotCube_one, show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num] at hfrac
  have hf := (hfrac φ).trans (mul_le_mul' le_rfl hbes)
  rw [← ENNReal.ofReal_mul (by positivity)] at hf
  refine (add_le_add (ENNReal.ofReal_le_ofReal hosc) (mul_le_mul' le_rfl hf)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hT0 (by positivity)]
  have hexp : (3 : ℝ) ^ ((1 / 4 - 1 : ℝ) * r) * (3 : ℝ) ^ ((3 / 4 - 1 / 4 : ℝ) * r) * q = 1 := by
    rw [hq, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    convert Real.rpow_zero (3 : ℝ) using 2
    ring
  congr 1
  linear_combination K * T * hexp

/-- `∇·(k_m - k_{l+2})` on `W = x + □_{l+2}`: its size and its Lipschitz constant. -/
private theorem bandForcing_bounds [NeZero d] (γ : ℝ) (x : Vec d) {l m : ℤ} (hm : l + 2 ≤ m)
    (ω : ℤ → ShellField d) :
    let A :=
      (d : ℝ) ^ 5 * ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
      shellFieldSize γ x l (shellBand ω (l + 2) m))
    (∀ y ∈ cube x (l + 2), vecNorm (bandForcing ω m (l + 2) y) ≤ A * (3 : ℝ) ^ (-(l + 2))) ∧
      ∀ y ∈ cube x (l + 2), ∀ z ∈ cube x (l + 2),
        vecNorm (bandForcing ω m (l + 2) y - bandForcing ω m (l + 2) z) ≤
        A * (3 : ℝ) ^ (-(2 * (l + 2))) * vecNorm (y - z) := by
  intro A
  have hD := cube_isDomain x (l + 2)
  have hc := (compare_cube_domain x (l + 2)).1.convex
  have hs : 0 < (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) := by positivity
  have hfin :=
    ((exproj_skewSize_shellBand_le hs hm hD.1.measurableSet hD.2.1 hc ω).trans_lt
    ENNReal.ofReal_lt_top).ne
  obtain ⟨h₁, h₂⟩ := ivcell_div_bounds (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
    contDiff_shellBand ω (l + 2) m i j)
    hs (l + 2) hD.1 hc hfin
  have hdiv (y : Vec d) : matFieldDiv (shellBand ω (l + 2) m) y = bandForcing ω m (l + 2) y := by
    funext j
    rw [matFieldDiv_apply, bandForcing, skewFieldDiv_apply]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hS : (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
    (skewSize ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ))) (l + 2)
      (cube x (l + 2)) (shellBand ω (l + 2) m)).toReal ≤
      (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * shellFieldSize γ x l (shellBand ω (l + 2) m) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ENNReal.toReal_nonneg
      (Real.one_le_rpow hd1 (by norm_num))) hs.le
  refine ⟨fun y hy ↦ ?_, fun y hy z hz ↦ ?_⟩
  · have h := h₁ y hy
    rw [hdiv] at h
    refine h.trans ?_
    calc _ ≤ (d : ℝ) ^ 5 * (3 : ℝ) ^ (-(l + 2)) *
          ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * shellFieldSize γ x l (shellBand ω (l + 2) m)) := by
          gcongr
          norm_num
      _ = _ := by ring
  · have h := h₂ y hy z hz
    rw [hdiv, hdiv, ivcell_euclideanDist_eq] at h
    refine h.trans ?_
    calc _ ≤ (d : ℝ) ^ 5 * (3 : ℝ) ^ (-(2 * (l + 2))) *
          ((3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * shellFieldSize γ x l (shellBand ω (l + 2) m)) *
            vecNorm (y - z) := by
          gcongr
          exact vecNorm_nonneg _
      _ = _ := by ring

/-- **The forcing of the omitted shells.** For a solution `φ` of `-∇·a_m∇φ = ∇·F` on
`W = x + □_{l+2}` with `e(W; m) ≤ 1` and `δ_{l+2}(W; F) ≤ Φ`, the field
`g₂ = (φ - (φ)_W) ∇·(k_m - k_{l+2})` lies in `L²(W)` and `σ̄⁻¹ 3^{(l+2)/4} 𝔥_{1/4}(g₂; W) ≤ C σ̄⁻¹
3^{γ(l+2)} Z (σ̄⁻¹ (⨍_W ν|∇φ|² + σ̄ Φ²))^{1/2}`, `σ̄ = σ̄_{l+2}`. -/
theorem loadedCube_shellForcing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (γ : ℝ) (x : Vec d) {l m : ℤ},
      l + 2 ≤ m →
      pathError M.nu (sigmaBar M) ∅ 1 ω x (l + 2) m ≤ 1 →
      ∀ (φ : H1Function (cube x (l + 2))) (g : Vec d → Vec d), MemVectorL2 (cube x (l + 2)) g →
      ∀ Φ : ℝ, 0 ≤ Φ → sizeDelta (sigmaBar M) (l + 2) (cube x (l + 2)) g ≤ ENNReal.ofReal Φ →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x (l + 2)) φ g →
      let g₂ := fun y ↦ (φ.toFun y - volumeAverage (cube x (l + 2)) φ.toFun) • bandForcing ω
        m (l + 2) y
      MemVectorL2 (cube x (l + 2)) g₂ ∧ fracSeminorm (1 / 4) (cube x (l + 2)) g₂ ≠ ∞ ∧
        foForcing (sigmaBar M (l + 2)) (1 / 4) x (l + 2) g₂ ≤
          C * ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
            shellFieldSize γ x l (shellBand ω (l + 2) m)) *
          Real.sqrt ((sigmaBar M (l + 2))⁻¹ * (volumeAverage (cube x (l + 2))
            (fun y ↦ M.nu * vecNormSq (φ.grad y)) + sigmaBar M (l + 2) * Φ ^ 2)) := by
  obtain ⟨C, hC, H⟩ := loadedCube_foOsc d
  obtain ⟨K, hK, HK⟩ := exists_band_drift_forcing_le d (s := 1 / 4) (by norm_num)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hd5 : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ hd1
  refine ⟨(1 + K) * (d : ℝ) ^ 5 * C, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith only [hK]) hd5) hC, ?_⟩
  intro M ω γ x l m hm he φ g hg Φ hΦ hload hφ g₂
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hZ := shellFieldSize_nonneg γ x l (shellBand ω (l + 2) m)
  have hosc := H M ω x hm he φ g hg Φ hΦ hload hφ
  obtain ⟨hsup, hlip⟩ := bandForcing_bounds γ x hm ω
  -- a measurable representative of `φ`
  obtain ⟨f, hf, hae⟩ : ∃ f, Measurable f ∧ φ.toFun =ᵐ[volume.restrict (cube x (l + 2))] f :=
    φ.memL2.aestronglyMeasurable.aemeasurable
  rw [(foShell_foOsc_congr (1 / 4) hae).2] at hosc
  obtain ⟨hmem, hfin, hbd⟩ := HK x (l + 2) (l + 2) le_rfl (sigmaBar M (l + 2)) _ hσ
    (by positivity) f (bandForcing ω m (l + 2)) hf (continuous_bandForcing ω m (l + 2))
    (φ.memL2.ae_eq hae)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hosc) hsup hlip
  have hg₂ : g₂ =ᵐ[volume.restrict (cube x (l + 2))]
      fun y ↦ (f y - volumeAverage (cube x (l + 2)) f) • bandForcing ω m (l + 2) y := by
    have hm : volumeAverage (cube x (l + 2)) φ.toFun = volumeAverage (cube x (l + 2)) f :=
      congrArg (_ * ·) (integral_congr_ae hae)
    exact hae.mono fun p hp ↦ by simp only [g₂, hp, hm]
  have hcongr := foShell_fracSeminorm_congr (1 / 4) hg₂
  refine ⟨hmem.ae_eq hg₂.symm, hcongr ▸ hfin, ?_⟩
  rw [foForcing, hcongr]
  refine ((le_add_of_nonneg_left (by unfold foNegForcing; positivity)).trans hbd).trans ?_
  rw [sub_self, zpow_zero, mul_one]
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hosc) (by
    positivity)).trans ?_
  have hK1 : K ≤ 1 + K := by linarith only
  calc _ = K * ((d : ℝ) ^ 5 * C * ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) *
        shellFieldSize γ x l (shellBand ω (l + 2) m)) * Real.sqrt ((sigmaBar M (l + 2))⁻¹ *
          (volumeAverage (cube x (l + 2)) (fun y ↦ M.nu * vecNormSq (φ.grad y)) +
            sigmaBar M (l + 2) * Φ ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (by positivity)
    _ = _ := by ring

end ScalarMultifractal.Forced
