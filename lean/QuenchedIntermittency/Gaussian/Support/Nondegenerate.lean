module

public import QuenchedIntermittency.Gaussian.Support.Covariance
public import IntermittentField.Second.Pathwise.Equation
import IntermittentField.Second.Spectrum.Density
import IntermittentField.Second.Spectrum.Nondegenerate
import IntermittentField.Second.Spectrum.Smooth
import IntermittentField.Second.Spectrum.Positive
import QuenchedIntermittency.Separation.CameronMartin.Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import QuenchedIntermittency.Separation.CameronMartin.Shells

/-!
# A nonzero divergence in the covariance support

The nonzero axial covariance spectrum of the shell gives a compactly supported covariance
field with nonzero divergence. This uses the already proved spectral nondegeneracy in
IntermittentField and one real integration by parts.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField
open QuenchedIntermittency.Separation
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

private theorem axial_covariance_div_ne_zero (M : ABKModel d) (hd : 2 ≤ d)
    (hs : PointRangeDependence M) (hR : IsRotationInvariant M) :
    let a : Fin d := ⟨0, by omega⟩
    let b : Fin d := ⟨1, by omega⟩
    ∃ x : Vec d, (∑ l, fderiv ℝ (sospecK (ShellField.zeroShellLaw M.P).toMeasure l b a b)
      x (Pi.single l 1)) ≠ 0 := by
  classical
  let μ := (ShellField.zeroShellLaw M.P).toMeasure
  have hμ : M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0) = μ := rfl
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  change ∃ x : Vec d, (∑ l, fderiv ℝ (sospecK μ l b a b) x (Pi.single l 1)) ≠ 0
  have hFc : Continuous (sospecF μ hd) :=
    continuousOn_univ.1 (sospec_F_analytic hμ hs hd).continuousOn
  have hF : ∃ t : ℝ, t ≠ 0 ∧ sospecF μ hd t ≠ 0 := by
    by_contra! h
    obtain ⟨t, ht⟩ := sospec_F_ne_zero hμ hs hR hd
    have he : closure ({(0 : ℝ)}ᶜ : Set ℝ) ⊆ {u | sospecF μ hd u = 0} :=
      closure_minimal (fun u hu ↦ h u hu) (isClosed_eq hFc continuous_const)
    exact ht (he (dense_compl_singleton (0 : ℝ) t))
  obtain ⟨t, ht, hFt⟩ := hF
  by_contra! hz
  let K (l : Fin d) := sospecK μ l b a b
  let L : Vec d →L[ℝ] ℝ := t • ContinuousLinearMap.proj a
  let φ (x : Vec d) := Real.sin (L x)
  let ψ (x : Vec d) := Real.cos (L x)
  have hφ : Continuous φ := Real.continuous_sin.comp L.continuous
  have hψ : Continuous ψ := Real.continuous_cos.comp L.continuous
  have hK (l : Fin d) : ContDiff ℝ 2 (K l) := sospec_K_contDiff hμ l b a b
  have hKs (l : Fin d) : HasCompactSupport (K l) := sospec_K_compactSupport hμ hs l b a b
  have hφ' (x : Vec d) : HasFDerivAt φ (ψ x • L) x := L.hasFDerivAt.sin
  have hD (l : Fin d) : Integrable fun x ↦ φ x * fderiv ℝ (K l) x (Pi.single l 1) := by
    have hc : Continuous (fun x ↦ φ x * fderiv ℝ (K l) x (Pi.single l 1)) :=
      hφ.mul (((hK l).continuous_fderiv (by norm_num)).clm_apply continuous_const)
    exact hc.integrable_of_hasCompactSupport ((hKs l).fderiv_apply ℝ _).mul_left
  have hIBP (l : Fin d) :
      ∫ x, φ x * fderiv ℝ (K l) x (Pi.single l 1) =
        -(L (Pi.single l 1) * ∫ x, ψ x * K l x) := by
    have hex (x : Vec d) : fderiv ℝ φ x (Pi.single l 1) = L (Pi.single l 1) * ψ x := by
      rw [(hφ' x).fderiv, smul_apply, smul_eq_mul, mul_comm]
    have hI : Integrable (fun x ↦ fderiv ℝ φ x (Pi.single l 1) * K l x) := by
      simp only [hex]
      have hc : Continuous (fun x ↦ L (Pi.single l 1) * ψ x * K l x) :=
        (continuous_const.mul hψ).mul (hK l).continuous
      exact hc.integrable_of_hasCompactSupport (hKs l).mul_left
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI (hD l)
      ((hφ.mul (hK l).continuous).integrable_of_hasCompactSupport (hKs l).mul_left)
      (fun x _ ↦ (hφ' x).differentiableAt) (fun x _ ↦ (hK l).differentiable (by norm_num) x)]
    simp only [hex, mul_assoc, integral_const_mul]
  have hsum : (∑ l, ∫ x, φ x * fderiv ℝ (K l) x (Pi.single l 1)) = 0 := by
    rw [← integral_finsetSum _ (fun l _ ↦ hD l)]
    have he (x : Vec d) : (∑ l, φ x * fderiv ℝ (K l) x (Pi.single l 1)) = 0 := by
      change (∑ l, φ x * fderiv ℝ (sospecK μ l b a b) x (Pi.single l 1)) = 0
      rw [← Finset.mul_sum, hz x, mul_zero]
    simp only [he, integral_zero]
  have hLa : L (Pi.single a 1) = t := by simp [L]
  have hLother (l : Fin d) (hl : l ≠ a) : L (Pi.single l 1) = 0 := by
    simp [L, Ne.symm hl]
  simp_rw [hIBP] at hsum
  rw [Finset.sum_eq_single a (fun l _ hl ↦ by rw [hLother l hl, zero_mul, neg_zero])
    (fun ha ↦ (ha (Finset.mem_univ _)).elim), hLa, neg_eq_zero] at hsum
  refine hFt ((mul_eq_zero.mp hsum).resolve_left ht |> Eq.trans ?_)
  unfold sospecF sospecKhat
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have he : (t • Pi.single a (1 : ℝ)) ⬝ᵥ x = L x := by
    rw [smul_dotProduct]
    simp [L, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
  change Real.cos ((t • Pi.single a 1) ⬝ᵥ x) * K a x = Real.cos (L x) * K a x
  rw [he]

/-- A point-coordinate covariance of the zero shell is a compactly supported point of the
Gaussian support whose divergence is nonzero. -/
theorem exists_shellZero_compact_covariance_nonzero_div (M : ABKModel d)
    (hR : IsRotationInvariant M) (hs : PointRangeDependence M)
    (hg : IsCentredGaussianProcess qicm_coord M.P.toMeasure) :
    ∃ f : ShellField d, f ∈ (ShellField.zeroShellLaw M.P).toMeasure.support ∧
      HasCompactSupport f.val.1 ∧ ∃ x : Vec d, sopathDiv f.val.1 x ≠ 0 := by
  let μ := (ShellField.zeroShellLaw M.P).toMeasure
  have hμ : M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω 0) = μ := rfl
  have hd := M.shellPrefix.dimension
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  let X := qicm_shellCoord (0, a, b)
  have hX : MemLp X 2 μ := sospec_memLp_entry hμ 0 a b
  obtain ⟨C, -, hcov⟩ := qicm_exists_field
  obtain ⟨f, hf, -⟩ := hcov d M X hX
  have hXg : hX.toLp X ∈ qicm_gaussianSpace qicm_shellCoord μ :=
    qicm_toLp_mem_gaussianSpace (g := qicm_shellCoord) (t := (0, a, b)) hX
  have hfS := shellZero_add_covariance_mem_support M hg hX hXg hf (shellZero_zero_mem_support M hg)
  have h0f : ShellField.add (ShellField.zero d) f = f := by
    apply ShellField.ext
    intro x
    simp
  rw [h0f] at hfS
  have hK (i j : Fin d) : (fun x ↦ f x i j) = sospecK μ i j a b :=
    funext fun x ↦ hf x i j
  refine ⟨f, hfS, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (Real.sqrt d)) fun x hx ↦ ?_
    have hdist : Real.sqrt d ≤ Book.Ch02.vecNorm x :=
      ((not_le.mp (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))).le).trans (sospec_norm_le_vecNorm x)
    exact Matrix.ext fun i j ↦ (congrFun (hK i j) x).trans (sospec_K_support hμ hdist hs i j a b)
  · obtain ⟨x, hx⟩ := axial_covariance_div_ne_zero M hd hs hR
    refine ⟨x, fun H ↦ hx ?_⟩
    simpa only [sopathDiv, hK, Pi.zero_apply] using congrFun H b

end QuenchedIntermittency.Gaussian
