module

public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Prelim.Fractional.Besov
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
import AZCondensed.Local.OneCube.HarmonicFlux
import AZCondensed.Local.OneCube.PoissonDefect
import AZCondensed.Local.OneCube.Rescale
import Homogenization.Ambient.BlockMatrix

/-! # Comparison of a harmonic function with its Laplace replacement -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed

/-- Equation (3.35). The zero-trace harmonic replacement defect has normalized L² size bounded by
the multiscale coefficient error times the normalized gradient energy. -/
theorem harmonic_replacement_comparison_of_inputs (d : ℕ) [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (e_app_error : ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a →
      ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
      (∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) →
      HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
        (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
            homogenizationAtom
              (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
                (n - (j : ℤ))) a σ)
        (homogenizationError y n t a σ ^ 2))
    (e_dual_osc : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k : ℤ)
      (F : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal ((3 : ℝ)^(-k) * normalizedL2On (cube z k) v.toFun) ≤
          ENNReal.ofReal C * ENNReal.ofReal ((3 : ℝ)^(-(k : ℝ) / 4)) *
            Prelim.besovNegNorm (1 / 4) z k F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)),
      IsDivFormWeakSolutionOn a (cube y n) u 0 →
      IsWeaklyHarmonicOn (cube y n) v →
      HasZeroTraceDifferenceOn (cube y n) u v →
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad := by
  obtain ⟨C, hC, hflux⟩ := harmonic_flux_besov_bound_of_inputs d e_J_var e_app_error
  obtain ⟨D, hD, hdual⟩ := e_dual_osc
  refine ⟨D * Real.sqrt C, by positivity, ?_⟩
  intro y n ν σ hν hσ a hb hs u v hu hv ht
  let Q := cube y n
  let a₁ : CoeffField d := σ⁻¹ • a
  let F : Vec d → Vec d := fun x ↦ matVecMul (a₁ x - 1) (u.grad x)
  obtain ⟨_, herr, hsol⟩ := Local.OneCube.homogenizationAtom_error_normalize a hσ
  have hb₁ (i j : Fin d) : MemLp (fun x ↦ a₁ x i j) ⊤ (volume.restrict Q) :=
    (hb i j).const_smul (σ⁻¹ : ℝ)
  have hs₁ : ∀ᵐ x ∂volume.restrict Q,
      a₁ x + matTranspose (a₁ x) = (2 * (ν / σ)) • (1 : Mat d) := by
    filter_upwards [hs] with x hx
    change σ⁻¹ • a x + σ⁻¹ • matTranspose (a x) = _
    rw [← smul_add, hx, smul_smul]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have ha₁ : IsUniformlyElliptic Q a₁ := by
    refine ⟨hb₁, ν / σ, div_pos hν hσ, ?_⟩
    filter_upwards [hs₁] with x hx e
    rw [← vecDot_matVecMul_symmPart, symmPart_eq_smul_add_transpose, hx,
      smul_smul, show (1 / 2 : ℝ) * (2 * (ν / σ)) = ν / σ by ring,
      smul_matVecMul, show matVecMul (1 : Mat d) e = e from Matrix.one_mulVec e,
      vecDot_smul_right]
    rfl
  have hu₁ : IsDivFormWeakSolutionOn a₁ Q u 0 := by
    simpa only [smul_zero] using (hsol Q u 0).1 hu
  have hv₁ : IsDivFormWeakSolutionOn (fun _ ↦ (1 : ℝ) • (1 : Mat d)) Q v 0 := by
    intro w
    simpa only [one_smul, show ∀ e : Vec d, matVecMul (1 : Mat d) e = e from Matrix.one_mulVec,
      Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hv w
  obtain ⟨hF, p, hp, _, hP⟩ :=
    Local.OneCube.exists_poisson_replacement_defect ha₁ one_pos u v 0 0
      (MemLp.zero) (MemLp.zero) hu₁ hv₁ ht
  simp only [inv_one, one_smul, sub_zero, Pi.zero_apply, add_zero] at hF hP
  have hh := hdual y n F p hF hP
  have hnorm : normalizedL2On Q p.toFun = normalizedL2On Q (fun x ↦ u x - v x) := by
    unfold normalizedL2On
    congr 2
    funext x
    rw [hp x]
    ring
  have hsq := (hflux y n (ν / σ) (div_pos hν hσ) a₁ a₁ hb₁ hs₁ (Or.inl rfl) u hu₁)
  have hbound := hsq.1.trans hsq.2
  rw [herr y n (1 / 16)] at hbound
  let A := homogenizationError y n (1 / 16) a σ
  let E := vectorNormalizedL2On Q u.grad
  let k := (3 : ℝ) ^ (-(n : ℝ) / 4)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hE : 0 ≤ E := normalizedL2On_nonneg _ _
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk2 : k ^ 2 = (3 : ℝ) ^ (-(n : ℝ) / 2) := by
    dsimp [k]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  have hsquared : (ENNReal.ofReal k * Prelim.besovNegNorm (1 / 4) y n F) ^ (2 : ℕ) ≤
      ENNReal.ofReal ((Real.sqrt C * A * Real.sqrt (ν / σ) * E) ^ 2) := by
    rw [mul_pow, ← ENNReal.ofReal_pow hk, hk2]
    simpa only [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt (div_nonneg hν.le hσ.le)] using hbound
  have hres : ENNReal.ofReal k * Prelim.besovNegNorm (1 / 4) y n F ≤
      ENNReal.ofReal (Real.sqrt C * A * Real.sqrt (ν / σ) * E) := by
    apply (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1
    norm_num only [ENNReal.rpow_two]
    rwa [← ENNReal.ofReal_pow (by positivity)]
  have hprod : ENNReal.ofReal D * ENNReal.ofReal k * Prelim.besovNegNorm (1 / 4) y n F ≤
      ENNReal.ofReal D * ENNReal.ofReal (Real.sqrt C * A * Real.sqrt (ν / σ) * E) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl hres
  have hfinal := hh.trans hprod
  rw [hnorm, ← ENNReal.ofReal_mul hD.le] at hfinal
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal
  convert hreal using 1
  ring

end AZCondensed
