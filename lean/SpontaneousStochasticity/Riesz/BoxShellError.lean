module

public import SpontaneousStochasticity.Riesz.BoxOrbit
public import SpontaneousStochasticity.Riesz.RealCoordinates
public import SpontaneousStochasticity.TranslationSpectral.ShellResolution
import SpontaneousStochasticity.Riesz.BoxCenteredError
import SpontaneousStochasticity.Riesz.BoxConstantError
import SpontaneousStochasticity.Riesz.CenteredBoxFrequency
import SpontaneousStochasticity.Shell.Actions

/-! # The normalized window error for stationary vector fields -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Homogenization EuclideanProjection TranslationSpectral Filter
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal RealInnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem exists_unit_perp (hd : 2 ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    ∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧ ⟪n, v⟫ = 0 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let e (i : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have he (k : Fin d) : ⟪e k, v⟫ = v k := by
    simp [e, EuclideanSpace.inner_single_left]
  by_cases hi : v i = 0
  · exact ⟨e i, by simp [e], (he i).trans hi⟩
  · let w := v j • e i - v i • e j
    have hw : w ≠ 0 := by
      intro h
      have hh := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) h
      change (v j • e i - v i • e j) j = 0 at hh
      simp only [PiLp.sub_apply, PiLp.smul_apply, e, PiLp.single_apply, hij.symm, ite_false,
        ite_true, smul_eq_mul, mul_zero, mul_one, zero_sub, neg_eq_zero] at hh
      exact hi hh
    have hp : ⟪w, v⟫ = 0 := by
      simp only [w, inner_sub_left, real_inner_smul_left, he, mul_comm (v j) (v i), sub_self]
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [real_inner_smul_left, hp, mul_zero]

private theorem rieszBoxEntryError_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (i j : Fin d) (f g : H) :
    rieszBoxEntryError U hzero hadd hcont R hR n hn i j (f + g) =
      rieszBoxEntryError U hzero hadd hcont R hR n hn i j f +
      rieszBoxEntryError U hzero hadd hcont R hR n hn i j g := by
  simp only [rieszBoxEntryError, map_add, rieszBoxOrbit_add U hcont R hR n hn]
  abel

private theorem tendsto_volume_normalized_smul_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} {l : Filter ι} {V : ι → ℝ} {f : ι → H}
    (hf : Tendsto (fun k => ‖f k‖ ^ 2 / V k) l (𝓝 0)) :
    Tendsto (fun k => (Real.sqrt (V k))⁻¹ • f k) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h (k : ι) : ‖(Real.sqrt (V k))⁻¹ • f k‖ = Real.sqrt (‖f k‖ ^ 2 / V k) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv, mul_comm]
  simpa only [Function.comp_def, Real.sqrt_zero, h] using
    (Real.continuous_sqrt.tendsto 0).comp hf

private theorem integral_rieszComplexCoordinate
    (F : Lp (HilbertVec d) 2 P.toMeasure) (i : Fin d) :
    (∫ ω, rieszComplexCoordinate i F ω ∂P.toMeasure) =
      (((∫ ω, F ω ∂P.toMeasure) : HilbertVec d) i : ℂ) := by
  let L : HilbertVec d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  have hF : Integrable (⇑F) P.toMeasure := (Lp.memLp F).integrable (by norm_num)
  rw [integral_congr_ae (ae_rieszComplexCoordinate i F)]
  exact L.integral_comp_comm hF

private theorem shell_const_eq_smul_one (a : ℂ) :
    Lp.const (2 : ℝ≥0∞) P.toMeasure a = a • Lp.const 2 P.toMeasure (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := a),
    Lp.coeFn_smul a (Lp.const 2 P.toMeasure (1 : ℂ)),
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := (1 : ℂ))] with ω h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, Function.const_apply, Function.const_apply, mul_one]

private theorem shellEuclideanTranslation_const_one (hP : ShellLaw d gamma cstar P)
    (x : EuclideanSpace ℝ (Fin d)) :
    shellEuclideanTranslation hP x (Lp.const 2 P.toMeasure (1 : ℂ)) =
      Lp.const 2 P.toMeasure (1 : ℂ) := by
  let u := Lp.const 2 P.toMeasure (1 : ℂ)
  have hu : (u : ShellSequence d → ℂ) =ᵐ[P.toMeasure] fun _ => 1 := Lp.coeFn_const 2 _ _
  have hx := (Shell.measurePreserving_translate hP x.ofLp).quasiMeasurePreserving
  exact Lp.ext ((ae_shellTranslation hP x.ofLp u).trans ((hx.ae_eq_comp hu).trans hu.symm))

/-- The window error for a stationary vector field, with determinant
normalization for the anisotropic boxes. The chosen axis is perpendicular
to the mean of the input vector. -/
theorem tendsto_rieszBoxEntryError_sum_shell (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (F : Lp (HilbertVec d) 2 P.toMeasure) :
    ∃ n : EuclideanSpace ℝ (Fin d), ∃ hn : ‖n‖ = 1,
      ⟪n, ∫ ω, F ω ∂P.toMeasure⟫ = 0 ∧
      ∀ {ι : Type*} {l : Filter ι} (R : ι → ℝ) (hR : ∀ a, R a ≠ 0),
        Tendsto R l atTop → ∀ i : Fin d, Tendsto (fun a =>
          (Real.sqrt (volume (rieszAnisotropicBox (R a) (hR a) n hn)).toReal)⁻¹ •
            (∑ j : Fin d, rieszBoxEntryError (shellEuclideanTranslation hP)
              (shellEuclideanTranslation_zero hP) (shellEuclideanTranslation_add hP)
              (continuous_shellEuclideanTranslation hP) (R a) (hR a) n hn i j
                (rieszComplexCoordinate j F))) l (𝓝 0) := by
  let m : EuclideanSpace ℝ (Fin d) := ∫ ω, F ω ∂P.toMeasure
  obtain ⟨n, hn, hnm⟩ := exists_unit_perp hd m
  let c (j : Fin d) := rieszComplexCoordinate j F - Lp.const 2 P.toMeasure (m j : ℂ)
  have hc (j : Fin d) : (∫ ω, c j ω ∂P.toMeasure) = 0 := by
    let a := rieszComplexCoordinate j F
    let b := Lp.const 2 P.toMeasure (m j : ℂ)
    have h₁ : Integrable (⇑a) P.toMeasure := (Lp.memLp a).integrable (by norm_num)
    have h₂ : Integrable (⇑b) P.toMeasure := (Lp.memLp b).integrable (by norm_num)
    change (∫ ω, (a - b) ω ∂P.toMeasure) = 0
    rw [integral_congr_ae (Lp.coeFn_sub a b)]
    change (∫ ω, a ω - b ω ∂P.toMeasure) = 0
    rw [integral_sub h₁ h₂,
      integral_rieszComplexCoordinate F j, integral_congr_ae (Lp.coeFn_const 2 P.toMeasure (m j : ℂ))]
    simp [m]
  refine ⟨n, hn, hnm, ?_⟩
  intro ι l R hR hlim i
  let V (k : ι) := (volume (rieszAnisotropicBox (R k) (hR k) n hn)).toReal
  let error (k : ι) (i j : Fin d) :=
    rieszBoxEntryError (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
      (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
      (R k) (hR k) n hn i j
  let u := Lp.const 2 P.toMeasure (1 : ℂ)
  have hcenter (j : Fin d) :
      Tendsto (fun k => (Real.sqrt (V k))⁻¹ • error k i j (c j)) l (𝓝 0) :=
    tendsto_volume_normalized_smul_zero (tendsto_rieszBoxEntryError_centered
      (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
      (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
      n hn i j (c j) (shellSpectralMeasure_zero_of_mean_zero hP (c j) (hc j)) R hR hlim)
  have hsum : Tendsto (fun k => ∑ j : Fin d, (Real.sqrt (V k))⁻¹ • error k i j (c j))
      l (𝓝 0) := by
    have h := tendsto_finsetSum (s := Finset.univ) (fun j _ => hcenter j)
    simpa only [Finset.sum_const_zero] using h
  have hconst : Tendsto (fun k => (Real.sqrt (V k))⁻¹ •
      (∑ j : Fin d, error k i j ((m j : ℂ) • u))) l (𝓝 0) :=
    tendsto_volume_normalized_smul_zero (tendsto_rieszBoxEntryError_sum_of_fixed
      (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
      (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
      n m hn hnm i u (shellEuclideanTranslation_const_one hP) R hR hlim)
  have he (k : ι) (j : Fin d) :
      error k i j (rieszComplexCoordinate j F) =
        error k i j (c j) + error k i j ((m j : ℂ) • u) := by
    have h := rieszBoxEntryError_add (shellEuclideanTranslation hP) (shellEuclideanTranslation_zero hP)
      (shellEuclideanTranslation_add hP) (continuous_shellEuclideanTranslation hP)
      (R k) (hR k) n hn i j (c j) (Lp.const 2 P.toMeasure (m j : ℂ))
    change error k i j (c j + Lp.const 2 P.toMeasure (m j : ℂ)) = _ at h
    rw [show c j + Lp.const 2 P.toMeasure (m j : ℂ) = rieszComplexCoordinate j F from
      sub_add_cancel _ _, shell_const_eq_smul_one (P := P) (m j : ℂ)] at h
    exact h
  change Tendsto (fun k => (Real.sqrt (V k))⁻¹ • ∑ j : Fin d, error k i j (rieszComplexCoordinate j F))
    l (𝓝 0)
  simp_rw [he, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
  have h := hsum.add hconst
  simpa only [zero_add, Finset.smul_sum] using h

end SpontaneousStochasticity.Riesz
