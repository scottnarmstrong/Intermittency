module

public import IntermittentField.Second.Spectrum.Constant

import IntermittentField.Second.Spectrum.Divergence
import IntermittentField.Second.Spectrum.Positive
import IntermittentField.Second.Spectrum.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# `f_* ≢ 0` and `I₀₁ > 0` (`sections/10-second.tex:99`)

If `f_* ≡ 0` then `Σ_j ∂_j 𝖪_{ic,jc} = 0`, so the difference quotients
`t⁻¹ Σ_i (J_{ic}(-t e_i) - J_{ic}(0))` of `-∇·(J e_c)(0)` tend to zero in `L²`. By stationarity
`J(0) e_c` is then orthogonal to all stationary gradients, so its potential part vanishes, against
the non-degeneracy `c_* > 0` of (J4).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix Filter Asymptotics
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open Algsuperdiff.Probability.Stationary
open scoped Matrix.Norms.Elementwise Topology RealInnerProductSpace

namespace IntermittentField

variable {d : ℕ}

private theorem sospec_hasDerivAt_ray {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) (v : Vec d) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (t • v)) (fderiv ℝ f (t • v) v) t ∧
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • v) v)
        (fderiv ℝ (fderiv ℝ f) (t • v) v v) t := by
  have hl : HasDerivAt (fun t : ℝ ↦ t • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  refine ⟨((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t hl, ?_⟩
  have := ((h1.differentiable one_ne_zero) (t • v)).hasFDerivAt.comp_hasDerivAt t hl
  simpa using this.clm_apply (hasDerivAt_const t v)

/-- Second differences of a divergence-free family of `C²` functions are `o(t²)`. -/
private theorem sospec_second_difference (K : Fin d → Fin d → Vec d → ℝ)
    (hK : ∀ i j, ContDiff ℝ 2 (K i j))
    (hdiv : ∀ i v, ∑ j, fderiv ℝ (fderiv ℝ (K i j)) 0 v (Pi.single j 1) = 0) :
    (fun t : ℝ ↦ ∑ i, ∑ j, (K i j (t • (Pi.single j 1 - Pi.single i 1)) -
      K i j (t • -Pi.single i 1) - K i j (t • Pi.single j 1) + K i j 0)) =o[𝓝 0]
      fun t ↦ t ^ 2 := by
  set Φ : ℝ → ℝ := fun t ↦ ∑ i, ∑ j, (K i j (t • (Pi.single j 1 - Pi.single i 1)) -
    K i j (t • -Pi.single i 1) - K i j (t • Pi.single j 1) + K i j 0) with hΦ
  have hray : ∀ i j (v : Vec d), ContDiff ℝ 2 fun t : ℝ ↦ K i j (t • v) := fun i j v ↦
    (hK i j).comp (contDiff_id.smul contDiff_const)
  have hC : ContDiff ℝ 2 Φ := ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((hray i j _).sub (hray i j _)).sub (hray i j _)).add contDiff_const
  have hd1 : deriv Φ = fun t ↦ ∑ i, ∑ j,
      (fderiv ℝ (K i j) (t • (Pi.single j 1 - Pi.single i 1)) (Pi.single j 1 - Pi.single i 1) -
        fderiv ℝ (K i j) (t • -Pi.single i 1) (-Pi.single i 1) -
        fderiv ℝ (K i j) (t • Pi.single j 1) (Pi.single j 1)) := by
    funext t
    exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (((sospec_hasDerivAt_ray (hK i j) _ t).1.sub
        (sospec_hasDerivAt_ray (hK i j) _ t).1).sub
        (sospec_hasDerivAt_ray (hK i j) _ t).1).add_const _).deriv
  have h1 : deriv Φ 0 = 0 := by
    rw [hd1]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [zero_smul, map_sub, map_neg]
    ring
  have h2 : deriv (deriv Φ) 0 = 0 := by
    have h : HasDerivAt (deriv Φ) (∑ i, ∑ j,
        (fderiv ℝ (fderiv ℝ (K i j)) 0 (Pi.single j 1 - Pi.single i 1)
            (Pi.single j 1 - Pi.single i 1) -
          fderiv ℝ (fderiv ℝ (K i j)) 0 (-Pi.single i 1) (-Pi.single i 1) -
          fderiv ℝ (fderiv ℝ (K i j)) 0 (Pi.single j 1) (Pi.single j 1))) 0 := by
      rw [hd1]
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      have h := fun v : Vec d ↦ (sospec_hasDerivAt_ray (hK i j) v 0).2
      simp only [zero_smul] at h ⊢
      exact ((h _).sub (h _)).sub (h _)
    have hterm : ∀ i j,
        fderiv ℝ (fderiv ℝ (K i j)) 0 (Pi.single j 1 - Pi.single i 1)
            (Pi.single j 1 - Pi.single i 1) -
          fderiv ℝ (fderiv ℝ (K i j)) 0 (-Pi.single i 1) (-Pi.single i 1) -
          fderiv ℝ (fderiv ℝ (K i j)) 0 (Pi.single j 1) (Pi.single j 1) =
        -2 * fderiv ℝ (fderiv ℝ (K i j)) 0 (Pi.single i 1) (Pi.single j 1) := by
      intro i j
      have hc : ContDiffAt ℝ 2 (K i j) 0 := (hK i j).contDiffAt
      have hsym := hc.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)
      simp only [map_sub, map_neg, _root_.sub_apply, _root_.neg_apply]
      rw [hsym]
      ring
    rw [h.deriv]
    simp only [hterm, ← Finset.mul_sum, hdiv, Finset.sum_const_zero, mul_zero]
  have h0 : Φ 0 = 0 := by simp [hΦ]
  refine (taylor_isLittleO_univ (x₀ := 0) (n := 2) hC).congr (fun t ↦ ?_) (fun t ↦ by simp)
  simp [taylor_within_apply, iteratedDerivWithin_univ,
    iteratedDeriv_succ, h0, h1, h2]

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- `f_* ≢ 0` (`sections/10-second.tex:99`). -/
theorem sospec_F_ne_zero (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) : ∃ t, sospecF μ₀ hd t ≠ 0 := by
  by_contra! h0
  set c : Fin d := ⟨0, by omega⟩
  set e : Vec d := Pi.single c 1 with he
  have hunit : Book.Ch02.vecNorm e = 1 := by
    unfold Book.Ch02.vecNorm
    simp [he]
  have hstat := ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary
    M.P M.J1.stationary
  have hmem := ShellField.memLp_originForcing_of_j2_tail M.P M.J2.gaussian_tail e hunit
  have := ShellField.zeroShellRegLaw_vaddInvariant M.P hstat
  have hν : (ShellField.zeroShellRegLaw M.P).toMeasure = μ₀.map ShellField.forgetShell := by
    rw [ShellField.zeroShellRegLaw_toMeasure_eq_map_forgetShell, ← hlaw]
    simp [ShellField.zeroShellLaw, ProbabilityMeasure.toMeasure_map]
  set ν : Measure (RegCoeffField d) := (ShellField.zeroShellRegLaw M.P).toMeasure with hνdef
  -- the entries `J_{ic}(x)` as elements of `L²(ν)`, and their translates and covariance
  have hm : ∀ (x : Vec d) (i : Fin d), MemLp (fun a : RegCoeffField d ↦ a x i c) 2 ν := by
    intro x i
    rw [hν]
    exact (memLp_map_measure_iff (measurable_apply_entry x i c).aestronglyMeasurable
      ShellField.measurable_forgetShell.aemeasurable).2 (sospec_memLp_entry hlaw x i c)
  set u : Vec d → Fin d → Lp ℝ 2 ν := fun x i ↦ (hm x i).toLp _ with hu
  have hco : ∀ x i, u x i =ᵐ[ν] fun a ↦ a x i c := fun x i ↦ (hm x i).coeFn_toLp
  have hcov : ∀ x y i j, ⟪u x i, u y j⟫ = sospecK μ₀ i c j c (x - y) := by
    intro x y i j
    rw [L2.inner_def, ← sospec_cov_translate hlaw]
    have : ∫ a, ⟪u x i a, u y j a⟫ ∂ν = ∫ a, a x i c * a y j c ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hco x i, hco y j] with a h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [this, hν]
    exact integral_map ShellField.measurable_forgetShell.aemeasurable
      ((measurable_apply_entry x i c).mul
        (measurable_apply_entry y j c)).aestronglyMeasurable
  have hshift : ∀ x y i, koopman (μ := ν) x (u y i) = u (y + x) i := by
    intro x y i
    have hp := measurePreserving_const_vadd (μ := ν) x
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving (u y i) hp).trans ?_
    exact (hp.quasiMeasurePreserving.ae_eq_comp (hco y i)).trans (hco (y + x) i).symm
  -- `J e_c` is orthogonal to the stationary gradients
  have horth : ShellField.zeroShellForcingL2 M.P e hmem ∈
      (horizontalGradientRange (μ := ν) (d := d))ᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro G ⟨φ, hφ⟩
    have hsplit : ⟪ShellField.zeroShellForcingL2 M.P e hmem, G⟫ =
        ∑ i, ⟪u 0 i, vectorL2Coord (μ := ν) i G⟫ := by
      simp only [L2.inner_def]
      rw [← integral_finsetSum _ fun i _ ↦ L2.integrable_inner _ _]
      refine integral_congr_ae ?_
      have hc : ∀ᵐ a ∂ν, ∀ i, vectorL2Coord (μ := ν) i G a = G a i := by
        rw [ae_all_iff]
        exact fun i ↦ ContinuousLinearMap.coeFn_compLpL _ G
      filter_upwards [ShellField.coeFn_zeroShellForcingL2 M.P e hmem, hc,
        ae_all_iff.2 fun i ↦ hco 0 i] with a h1 h2 h3
      rw [h1, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : ShellField.originForcing e a i = a 0 i c := by
        change matVecMul (a 0) e i = _
        simp [matVecMul, he, Pi.single_apply]
      rw [this, h2, h3]
    set D : ℝ → Lp ℝ 2 ν := fun t ↦
      t⁻¹ • ∑ i, (u (-(t • Pi.single i 1)) i - u 0 i) with hD
    have hD0 : Tendsto D (𝓝[≠] 0) (𝓝 0) := by
      have hΦ := (sospec_second_difference (fun i j ↦ sospecK μ₀ i c j c)
        (fun i j ↦ sospec_K_contDiff hlaw i c j c)
        (fun i v ↦ sospec_K_div_fderiv hlaw hs hR hd h0 i c c v)).tendsto_div_nhds_zero
      have hsq : ∀ t : ℝ, ‖D t‖ ^ 2 =
          (∑ i, ∑ j, (sospecK μ₀ i c j c (t • (Pi.single j 1 - Pi.single i 1)) -
            sospecK μ₀ i c j c (t • -Pi.single i 1) - sospecK μ₀ i c j c (t • Pi.single j 1) +
            sospecK μ₀ i c j c 0)) / t ^ 2 := by
        intro t
        rw [hD, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_eq_div,
          ← real_inner_self_eq_norm_sq, sum_inner]
        simp only [inner_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [inner_sub_left, inner_sub_right, hcov, sub_zero, zero_sub, neg_neg,
          smul_sub, smul_neg]
        rw [show -(t • Pi.single i 1) - -(t • Pi.single j 1) =
          t • Pi.single j (1 : ℝ) - t • (Pi.single i 1 : Vec d) by abel]
        ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := (hΦ.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr fun t ↦ ?_
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hlim : Tendsto (fun t : ℝ ↦ ∑ i, ⟪u 0 i, t⁻¹ •
        (koopman (μ := ν) (t • Pi.single i 1) φ - koopman (μ := ν) ((0 : ℝ) • Pi.single i 1) φ)⟫)
        (𝓝[≠] 0) (𝓝 (∑ i, ⟪u 0 i, vectorL2Coord (μ := ν) i G⟫)) := by
      refine tendsto_finsetSum _ fun i _ ↦ Tendsto.inner tendsto_const_nhds ?_
      simpa only [zero_add] using (hφ i).tendsto_slope_zero
    have hadj : ∀ (t : ℝ) i, ⟪u 0 i, koopman (μ := ν) (t • Pi.single i 1) φ⟫ =
        ⟪u (-(t • Pi.single i 1)) i, φ⟫ := by
      intro t i
      have h := (koopman (E := ℝ) (μ := ν) (t • Pi.single i 1)).inner_map_map
        (u (-(t • Pi.single i 1)) i) φ
      rwa [hshift, neg_add_cancel] at h
    have heq : ∀ t : ℝ, (∑ i, ⟪u 0 i, t⁻¹ • (koopman (μ := ν) (t • Pi.single i 1) φ -
        koopman (μ := ν) ((0 : ℝ) • Pi.single i 1) φ)⟫) = ⟪D t, φ⟫ := by
      intro t
      rw [hD, real_inner_smul_left, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, inner_sub_right, inner_sub_left, hadj, hadj, zero_smul, neg_zero]
    have hz : Tendsto (fun t ↦ ⟪D t, φ⟫) (𝓝[≠] 0) (𝓝 ⟪(0 : Lp ℝ 2 ν), φ⟫) :=
      hD0.inner tendsto_const_nhds
    rw [inner_zero_left] at hz
    rw [hsplit]
    exact tendsto_nhds_unique (hlim.congr heq) hz
  -- hence the potential part of `J(0) e_c` vanishes, against `c_* > 0`
  have hzero : ShellField.zeroShellPotentialCorrector M.P hstat e hmem = 0 := by
    change -(stationaryPotentialProjection (μ := ν)
      (ShellField.zeroShellForcingL2 M.P e hmem)) = 0
    rw [neg_eq_zero]
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    change _ ∈ (horizontalGradientRange (μ := ν) (d := d)).topologicalClosureᗮ
    rwa [Submodule.orthogonal_closure]
  have hchar := Disorder.cstar_characterization M
  have h := hchar.2.1 ⟨e, hunit⟩
  rw [hzero, norm_zero] at h
  have := mul_pos hchar.1 (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  rw [← h] at this
  norm_num at this

/-- `I₀₁ > 0` (`sections/10-second.tex:99`). -/
theorem sospec_I01_pos (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) : 0 < sospecI01 μ₀ hd :=
  sospec_I01_pos_of_F_ne_zero hlaw hs hR hd (sospec_F_ne_zero hlaw hs hR hd)

end IntermittentField
