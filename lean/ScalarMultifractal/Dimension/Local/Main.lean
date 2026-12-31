module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Second.Sol
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Dimension.Local.Solution
import ScalarMultifractal.Dimension.Local.Summation

/-! # The local comparison (Lemma 5.3)

Source: `sections/05-dimension.tex:109-176`. The bounds (e.dm.cmp.w) for one solution are
`exists_localComparison_solution`; here they are applied to the restrictions to `V_I` of the
solutions `u_a` with the affine data `e_a`, and summed over `a` and over the cells of `I` (Step 4),
which gives (e.dm.cmp). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField

namespace ScalarMultifractal.Dimension.Local

variable {d : ℕ}

/-- The constants of (e.dm.cmp): `T` is the average for the window, `Y = tr 𝕐_V`, and
`s + e² + D g z²` is the factor of the energy of the remainder. -/
private theorem summation_arith {C T Y s e D D' g z q : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hD : 0 ≤ D) (hD' : D ^ q ≤ D') (hg : 0 ≤ g) (hz : 0 ≤ z)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * (C ^ 3 * Y)) ^ q * T + (2 * (C * (s + e ^ 2 + D * g * z ^ 2) * Y)) ^ q ≤
      2 * C ^ 3 * (T + s ^ q + e ^ (2 * q) + D' * g ^ q * z ^ (2 * q)) * Y ^ q := by
  have hq0 := hq.1.le
  have hsq {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ q = a ^ (2 * q) := by
    rw [← Real.rpow_natCast_mul ha, Nat.cast_two]
  have hK : 1 ≤ 2 * C ^ 3 := by linarith only [one_le_pow₀ (n := 3) hC]
  have hCK : 2 * C ≤ 2 * C ^ 3 := by linarith only [le_self_pow₀ hC three_ne_zero]
  have hKq : (2 * C ^ 3) ^ q ≤ 2 * C ^ 3 := Real.rpow_le_self_of_one_le hK hq.2.le
  have hCq : (2 * C) ^ q ≤ 2 * C ^ 3 :=
    (Real.rpow_le_rpow (by positivity) hCK hq0).trans hKq
  have hS : (s + e ^ 2 + D * g * z ^ 2) ^ q ≤
      s ^ q + e ^ (2 * q) + D' * g ^ q * z ^ (2 * q) := by
    refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hq0 hq.2.le).trans
      (add_le_add ((Real.rpow_add_le_add_rpow hs (by positivity) hq0 hq.2.le).trans_eq
        (by rw [hsq he])) ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hD hg, hsq hz]
    gcongr
  have hYq : 0 ≤ Y ^ q := Real.rpow_nonneg hY q
  have h₁ : (2 * (C ^ 3 * Y)) ^ q ≤ 2 * C ^ 3 * Y ^ q := by
    rw [← mul_assoc, Real.mul_rpow (by positivity) hY]
    exact mul_le_mul_of_nonneg_right hKq hYq
  have h₂ : (2 * (C * (s + e ^ 2 + D * g * z ^ 2) * Y)) ^ q ≤
      2 * C ^ 3 * (s ^ q + e ^ (2 * q) + D' * g ^ q * z ^ (2 * q)) * Y ^ q := by
    rw [← mul_assoc, ← mul_assoc, Real.mul_rpow (by positivity) hY,
      Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hCq hS (by positivity) (by positivity)) hYq
  have h₃ := mul_le_mul_of_nonneg_right h₁ hT
  linarith only [h₂, h₃]

/-- **Lemma 5.3 (local comparison).** The bound (e.dm.cmp) for the energy tensor on the cells of
`I = x + □_l`, and the bounds (e.dm.cmp.w) for every solution `w` on `V_I = x + □_{l+2+b}`. The
constants `k_*`, `ε_*`, `C'`, `C_ch` depend on `d`, and `C_cmp`, `γ₀` on `d` and `c_*`. -/
theorem localComparison (d : ℕ) (hd : 2 ≤ d) : haveI : NeZero d := ⟨by omega⟩
    ∃ (k : ℕ) (εs C' Cch : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ C' ∧ 1 ≤ Cch ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ Ccmp γ₀ : ℝ, 1 ≤ Ccmp ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (l n : ℤ), k + 4 ≤ b → l ≤ -2 - b → ∀ (hn : n ≤ l) (z : Fin d → ℤ),
    let x := latticePt l z; let W := cube x (l + 2); let V := cube x (l + 2 + b); V ⊆ cube 0 0 →
    ∀ ε₂ q : ℝ, ε₂ ∈ Set.Ioc 0 εs → 2 * C' * Cch * b * ε₂ ≤ 1 → q ∈ Set.Ioo 0 1 →
    ∀ ω : ℤ → ShellField d,
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), cubeError M 0 x r (1 / 32) ω ≤ ε₂) →
    cubeError M (l + 2) x (l + 2) (1 / 32) ω ≤ ε₂ →
    (((cubeCells z l n hn).card : ℝ)⁻¹ *
        ∑ Q ∈ cubeCells z l n hn, Matrix.trace (energyTensor M 0 Q ω) ^ q ≤
      Ccmp * (((cubeCells z l n hn).card : ℝ)⁻¹ *
          ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M x (l + 2) Q ω) ^ q +
        (3 : ℝ) ^ (-((b : ℝ) * q / 2)) + ε₂ ^ (2 * q) +
        (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ q * upperShellSize γ x l ω ^ (2 * q)) *
        Matrix.trace (energyTensor M 0 V ω) ^ q) ∧
    ∀ w : H1Function V, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun V w 0 →
    ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer W w.toFun c ζ →
    let GF := solutionGrad W (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0
    sigmaBar M (l + 2) * cubeOscillation V (l + 2 + b) w.toFun ^ 2 ≤
      Ccmp * volumeAverage V (fun y ↦ M.nu * vecNormSq (w.grad y)) ∧
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), vecNorm ζ + cubeOscillation (cube x r) r w.toFun ≤
      Ccmp * cubeOscillation V (l + 2 + b) w.toFun) ∧
    affineExcessScaled (l + 2) W w.toFun ≤
      Ccmp * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * cubeOscillation V (l + 2 + b) w.toFun ∧
    volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - GF y)) ≤
      Ccmp * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2) *
          volumeAverage V (fun y ↦ M.nu * vecNormSq (w.grad y)) +
        Ccmp * γ * upperShellSize γ x l ω ^ 2 *
          volumeAverage W (fun y ↦ M.nu * vecNormSq (w.grad y)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, εs, C', Cch, hk, hεs, hC', hCch, H⟩ := exists_localComparison_solution d hd
  refine ⟨k, εs, C', Cch, hk, hεs, hC', hCch, fun cstar hc ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := H cstar hc
  have hCK : C ≤ 2 * C ^ 3 := by
    linarith only [hC, le_self_pow₀ hC three_ne_zero, one_le_pow₀ (n := 3) hC]
  refine ⟨2 * C ^ 3, γ₀, hC.trans hCK, hγ₀, ?_⟩
  intro γ M hM hγ b l n _ hl hn z x W V hV ε₂ q hε hsmall hq ω he he'
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hosc (i : ℤ) (f : Vec d → ℝ) : 0 ≤ cubeOscillation (cube x i) i f :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have H := H γ M hM hγ b l hl x ε₂ hε hsmall ω he he'
  have hWV : W ⊆ V := TwoLevel.chainA_cube_subset x (by lia)
  refine ⟨?_, fun w hw c ζ hζ ↦ ?_⟩
  · -- the solutions `u_a` on `V`, with the affine functions closest to them on `W`
    have hu (a : Fin d) : ∃ (w : H1Function V) (c : ℝ) (ζ : Vec d),
        IsDivFormWeakSolutionOn (coeffField M.nu 0 ω).toFun V w 0 ∧
        w.grad =ᵐ[volume.restrict V] solutionGrad (cube 0 0) (cube_isDomain 0 0)
          (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
          (Pi.single a 1) 0 ∧ IsAffineMinimizer W w.toFun c ζ := by
      obtain ⟨u, hu, -, hgr⟩ := extwo_solution (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (Pi.single a 1)
      have hVo : IsOpen V := (cube_isDomain x (l + 2 + b)).1
      obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (cube_isDomain x (l + 2))
        ((u.restrict hVo hV).restrict (cube_isDomain x (l + 2)).1 hWV).memL2
      exact ⟨u.restrict hVo hV, c, _,
        Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hVo hV hu,
        ae_restrict_of_ae_restrict_of_subset hV hgr, hc⟩
    choose w c ζ hw hgr hζ using hu
    let E (a : Fin d) : ℝ := volumeAverage V fun y ↦ M.nu * vecNormSq ((w a).grad y)
    have hY : Matrix.trace (energyTensor M 0 V ω) = (sigmaBar M 0)⁻¹ * ∑ a, E a := by
      rw [← windowEnergyTensor_zero, trace_windowEnergyTensor]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) (integral_congr_ae ?_))
      filter_upwards [hgr a] with y hy
      rw [hy]
    set Z := upperShellSize γ x l ω
    -- the slopes, by (e.dm.cmp.slope) and (e.dm.cmp.osc)
    have hslope (a : Fin d) : sigmaBar M (l + 2) * vecNormSq (ζ a) ≤ C ^ 3 * E a := by
      obtain ⟨h₁, h₂, -⟩ := H (w a) (hw a) (c a) (ζ a) (hζ a)
      have h₃ := h₂ (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
      have h₄ : vecNorm (ζ a) ≤ C * cubeOscillation V (l + 2 + b) (w a).toFun := by
        linarith only [h₃, hosc (l + 2) (w a).toFun]
      have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg _) h₄ 2) (hσ (l + 2)).le
      have h₆ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)
      rw [← vecNorm_sq_eq_vecNormSq]
      change _ ≤ C ^ 2 * (C * E a) at h₆
      linarith only [h₅, h₆]
    -- the remainders, by (e.dm.cmp.energy)
    have hrem (a : Fin d) : volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq ((w a).grad y -
        solutionGrad W (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
          (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1)
          (ζ a) 0 y)) ≤
        C * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2 + (3 : ℝ) ^ (d * b) * γ * Z ^ 2) * E a := by
      have h₁ := (H (w a) (hw a) (c a) (ζ a) (hζ a)).2.2.2
      have h₂ := volumeAverage_cube_le_add_nat x (l + 2) b
        (f := fun y ↦ M.nu * vecNormSq ((w a).grad y))
        (fun y ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
        ((compare_integrable_vecNormSq (w a).grad_memVectorL2).const_mul M.nu)
      have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C * γ * Z ^ 2)
      refine h₁.trans ((add_le_add le_rfl h₃).trans_eq ?_)
      simp only [E, V]
      ring
    have hσ₀ := inv_nonneg.2 (hσ 0).le
    have hsum := average_trace_energyTensor_rpow_le M ω hn (by lia : l ≤ l + 2) z (hWV.trans hV)
      (fun a ↦ ae_restrict_of_ae_restrict_of_subset hWV (hgr a)) ζ
      (A := C ^ 3 * Matrix.trace (energyTensor M 0 V ω))
      (B := C * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + ε₂ ^ 2 + (3 : ℝ) ^ (d * b) * γ * Z ^ 2) *
        Matrix.trace (energyTensor M 0 V ω)) hq
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hslope a) hσ₀).trans_eq
        (by rw [hY, ← Finset.mul_sum, mul_left_comm]))
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hrem a) hσ₀).trans_eq
        (by rw [hY, ← Finset.mul_sum, mul_left_comm]))
    have hD : ((3 : ℝ) ^ (d * b)) ^ q ≤ (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three, Nat.cast_mul]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only) (Nat.cast_nonneg d)) hq.1.le)
    have hs : ((3 : ℝ) ^ (-((b : ℝ) / 2))) ^ q = (3 : ℝ) ^ (-((b : ℝ) * q / 2)) := by
      rw [← Real.rpow_mul zero_le_three]
      congr 1
      ring
    rw [← hs]
    refine hsum.trans (summation_arith hC ?_ ?_ (by positivity) hε.1.le (by positivity) hD hγ0.le
      (upperShellSize_nonneg γ x l ω) hq)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ ↦
        Real.rpow_nonneg (trace_windowEnergyTensor_nonneg M x (l + 2) Q ω) q)
    · rw [← windowEnergyTensor_zero]
      exact trace_windowEnergyTensor_nonneg M 0 0 V ω
  · -- (e.dm.cmp.w), with the larger constant
    obtain ⟨h₁, h₂, h₃, h₄⟩ := H w hw c ζ hζ
    have hN := hosc (l + 2 + b) w.toFun
    have hDV := volumeAverage_energy_nonneg M.nu_pos.le V w.grad
    have hDW := volumeAverage_energy_nonneg M.nu_pos.le W w.grad
    have hε0 := hε.1.le
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hCK hDV),
      fun r hr ↦ (h₂ r hr).trans (mul_le_mul_of_nonneg_right hCK hN),
      h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (by positivity)) hN),
      h₄.trans (add_le_add ?_ ?_)⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (by positivity)) hDV
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCK hγ0.le) (sq_nonneg _)) hDW

end ScalarMultifractal.Dimension.Local
