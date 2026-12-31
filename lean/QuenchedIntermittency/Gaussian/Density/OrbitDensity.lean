module

public import QuenchedIntermittency.Gaussian.Density.OrbitSymbols
public import QuenchedIntermittency.Gaussian.Density.WeightedFourier
import QuenchedIntermittency.Gaussian.Density.Modulation
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weighted Fourier density of the shell orbit

The pointwise transverse span of the rotated symbols implies density after
translation in the weighted Fourier norm.
-/

public section

open MeasureTheory Set Homogenization IntermittentField FourierTransform
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped FourierTransform SchwartzMap Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Gaussian

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => EuclideanSpace ℂ (Fin d)
local notation "O" => E ≃ₗᵢ[ℝ] E

private noncomputable def densityRotatedSchwartz (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) (R : O) : 𝓢(E, H) :=
  let hr := densityRotateShell_smooth_compact R f hf hfc
  let hb := sopathDiv_smooth_compact hr.1 hr.2
  densitySchwartz hb.1 hb.2

/-- The Schwartz divergence of a rotated shell translated by the negative displacement. -/
@[expose] noncomputable def densityOrbitSchwartz (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) (p : O × E) : 𝓢(E, H) :=
  let hr := densityRotateShell_smooth_compact p.1 f hf hfc
  let ht := densityTranslateShell_smooth_compact (densityCoordinates (-p.2))
    (densityRotateShell p.1 f) hr.1 hr.2
  let hb := sopathDiv_smooth_compact ht.1 ht.2
  densitySchwartz hb.1 hb.2

private theorem densityOrbitSchwartz_weighted (s : ℝ) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1) (p : O × E) (ξ : E) :
    weightedFourier s (densityOrbitSchwartz f hf hfc p) ξ =
      Real.fourierChar (-(inner ℝ ξ p.2)) •
        weightedFourier s (densityRotatedSchwartz f hf hfc p.1) ξ := by
  let hr := densityRotateShell_smooth_compact p.1 f hf hfc
  have he := densityTranslateShell_fourier (-p.2) (densityRotateShell p.1 f) hr.1 hr.2 ξ
  rw [weightedFourier_apply, weightedFourier_apply]
  change ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • _ = _
  dsimp only at he
  unfold densityOrbitSchwartz densityRotatedSchwartz
  rw [he, inner_neg_right, smul_comm]

private theorem density_weightedRotation_continuous (s : ℝ) (F : 𝓢(E, H)) (ξ : E) :
    let T : O → E →L[ℝ] E := fun R ↦ R.toContinuousLinearEquiv.toContinuousLinearMap
    letI : TopologicalSpace O := TopologicalSpace.induced T inferInstance
    Continuous (fun R : O ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) •
      densityComplexRotation R (𝓕 (⇑F) (R.symm ξ))) := by
  dsimp only
  let T : O → E →L[ℝ] E := fun R ↦ R.toContinuousLinearEquiv.toContinuousLinearMap
  let : TopologicalSpace O := TopologicalSpace.induced T inferInstance
  have hT : Continuous T := continuous_induced_dom
  have hs : Continuous (fun R : O ↦ R.symm ξ) := by
    have hc : Continuous (fun A : E →L[ℝ] E ↦ A.adjoint) :=
      ContinuousLinearMap.adjoint.continuous
    have h := (hc.comp hT).clm_apply (continuous_const (y := ξ))
    simp only [Function.comp_apply, T, LinearIsometryEquiv.adjoint_eq_symm] at h
    exact h
  have hF := (𝓕 F : 𝓢(E, H)).continuous.comp hs
  simp only [densityComplexRotation_apply]
  have hr := euclideanOfReal.continuous.comp (hT.clm_apply (euclideanRe.continuous.comp hF))
  have hi := euclideanOfReal.continuous.comp (hT.clm_apply (euclideanIm.continuous.comp hF))
  exact (hr.add (hi.const_smul Complex.I)).const_smul ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ)

private theorem densityOrbit_mem_closure (s : ℝ) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1)
    (hv : ∃ ξ : E, ξ ≠ 0 ∧
      let bf := sopathDiv_smooth_compact hf hfc
      euclideanRe (𝓕 (⇑(densitySchwartz bf.1 bf.2)) ξ) ≠ 0)
    (h : Vec d → Mat d) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hskew : ∀ x, (h x).transpose = -h x) :
    let bh := sopathDiv_smooth_compact hh hhc
    let G := densitySchwartz bh.1 bh.2
    let T := (SchwartzMap.toLpCLM ℂ H 2 (volume : Measure E)).comp (weightedFourier s)
    T G ∈ (Submodule.span ℂ (range fun p ↦ T (densityOrbitSchwartz f hf hfc p))).topologicalClosure := by
  let W (ξ : E) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (s / 2)
  let bf := sopathDiv_smooth_compact hf hfc
  let F := densitySchwartz bf.1 bf.2
  let bh := sopathDiv_smooth_compact hh hhc
  let G := densitySchwartz bh.1 bh.2
  let T := (SchwartzMap.toLpCLM ℂ H 2 (volume : Measure E)).comp (weightedFourier s)
  let rot : O → E →L[ℝ] E := fun R ↦ R.toContinuousLinearEquiv.toContinuousLinearMap
  let : TopologicalSpace O := TopologicalSpace.induced rot inferInstance
  let : SecondCountableTopology O := TopologicalSpace.secondCountableTopology_induced O _ rot
  let a (R : O) (ξ : E) := weightedFourier s (densityRotatedSchwartz f hf hfc R) ξ
  let b (ξ : E) := weightedFourier s G ξ
  have ha (R : O) : MemLp (a R) 2 := (weightedFourier s _).memLp 2 volume
  have hb : MemLp b 2 := (weightedFourier s G).memLp 2 volume
  have hformula (R : O) (ξ : E) :
      a R ξ = W ξ • densityComplexRotation R (𝓕 (⇑F) (R.symm ξ)) := by
    rw [show a R ξ = weightedFourier s (densityRotatedSchwartz f hf hfc R) ξ from rfl,
      weightedFourier_apply]
    exact congrArg (W ξ • ·) (densityRotateShell_fourier R f hf hfc ξ)
  have hac (ξ : E) : Continuous (fun R ↦ a R ξ) := by
    simp_rw [hformula]
    exact density_weightedRotation_continuous s F ξ
  obtain ⟨v, hv, hfv⟩ := hv
  have hfs (x : Vec d) : (f.val.1 x).transpose = -f.val.1 x := by
    ext i j
    exact f.skew_entry x j i
  have hfT := densitySchwartz_fourier_transverse hf hfc hfs
  have hgT := densitySchwartz_fourier_transverse hh hhc hskew
  have hpoint : ∀ᵐ ξ ∂(volume : Measure E), ∀ w : H,
      (∀ R, inner ℂ w (a R ξ) = 0) → inner ℂ w (b ξ) = 0 := by
    filter_upwards [ae_inner_eq_zero_of_transverse_orbit
      (densitySchwartz_fourier_re_analytic bf.1 bf.2) hv hfv
      (fun ξ ↦ (hfT ξ).1) (fun ξ ↦ (hfT ξ).2)] with ξ hspan w hw
    have hW : W ξ ≠ 0 := ne_of_gt (by dsimp [W]; positivity)
    have hWc : (W ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW
    have hAnn (R : O) : inner ℂ w (densityComplexRotation R (𝓕 (⇑F) (R.symm ξ))) = 0 := by
      have hR := hw R
      rw [hformula, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right] at hR
      exact (mul_eq_zero.mp hR).resolve_left hWc
    have hzero := hspan w (𝓕 (⇑G) ξ) (hgT ξ).1 (hgT ξ).2
      (fun R ↦ by simpa only [densityComplexRotation_apply] using hAnn R)
    change inner ℂ w (weightedFourier s G ξ) = 0
    rw [weightedFourier_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      hzero, mul_zero]
  have hm := mem_closure_span_fourierModulation ha hac hb hpoint
  have he (p : O × E) : fourierModulation (ha p.1) p.2 = T (densityOrbitSchwartz f hf hfc p) := by
    apply Lp.ext
    filter_upwards [fourierModulation_ae (ha p.1) p.2,
      ((weightedFourier s (densityOrbitSchwartz f hf hfc p)).memLp 2 volume).coeFn_toLp]
      with ξ hξ hξ'
    change _ = _ at hξ'
    rw [hξ]
    exact (hξ'.trans (densityOrbitSchwartz_weighted s f hf hfc p ξ)).symm
  simp_rw [he] at hm
  exact hm

/-- In every weighted Fourier norm, a smooth compactly supported skew divergence is
approximable by finite complex linear combinations of the shell orbit. -/
theorem densityOrbit_approx (s : ℝ) (f : ShellField d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f.val.1) (hfc : HasCompactSupport f.val.1)
    (hv : ∃ ξ : E, ξ ≠ 0 ∧
      let bf := sopathDiv_smooth_compact hf hfc
      euclideanRe (𝓕 (⇑(densitySchwartz bf.1 bf.2)) ξ) ≠ 0)
    (h : Vec d → Mat d) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hhc : HasCompactSupport h)
    (hskew : ∀ x, (h x).transpose = -h x) (ε : ℝ) (hε : 0 < ε) :
    let bh := sopathDiv_smooth_compact hh hhc
    let G := densitySchwartz bh.1 bh.2
    ∃ g ∈ Submodule.span ℂ (range (densityOrbitSchwartz f hf hfc)),
      ‖(weightedFourier s (g - G)).toLp 2 volume‖ < ε := by
  let T := (SchwartzMap.toLpCLM ℂ H 2 (volume : Measure E)).comp (weightedFourier s)
  let K := Submodule.span ℂ (range (densityOrbitSchwartz f hf hfc))
  let bh := sopathDiv_smooth_compact hh hhc
  let G := densitySchwartz bh.1 bh.2
  have hc : T G ∈ (K.map T.toLinearMap).topologicalClosure := by
    rw [show K = Submodule.span ℂ (range (densityOrbitSchwartz f hf hfc)) from rfl,
      Submodule.map_span, ← range_comp]
    exact densityOrbit_mem_closure s f hf hfc hv h hh hhc hskew
  obtain ⟨_, ⟨g, hg, rfl⟩, hclose⟩ := Metric.mem_closure_iff.mp hc ε hε
  refine ⟨g, hg, ?_⟩
  rw [dist_comm, dist_eq_norm] at hclose
  change ‖T g - T G‖ < ε at hclose
  rw [← map_sub] at hclose
  exact hclose

end QuenchedIntermittency.Gaussian
