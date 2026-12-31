module

public import SpontaneousStochasticity.Endpoint.CommutatorKernel
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import SpontaneousStochasticity.Endpoint.DerivativeDensity
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap
import SpontaneousStochasticity.Endpoint.NegativeMultiplier

/-! # The fixed-scale distributional limit of the commutators -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function Filter MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal Convolution ContDiff SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

private theorem commutator_limit_of_tempered_tendsto (n : ℕ) (x m : E) {b : E → ℝ}
    (hb : Continuous b) (u : L²) (G W : ℕ → L²) (J : 𝓢'(E, ℂ))
    (hG : ∀ l, (G l : E → ℂ) =ᵐ[volume] fun y =>
      fderiv ℝ (dyadicSmooth l (u : E → ℂ)) y m)
    (hW : ∀ l, (W l : E → ℂ) =ᵐ[volume] fun y => b y • G l y)
    (hTl : Tendsto (fun l => ι₂ (W l)) atTop (𝓝 J))
    (hDl : Tendsto (fun l => ι₂ (G l)) atTop (𝓝 (lineDerivOp m (ι₂ u)))) :
    Tendsto (fun l : ℕ => dyadicCommutator n b
      (fun y => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) y m) x) atTop
      (𝓝 (dyadicSmoothDistribution n J x - b x • fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m)) := by
  have hEval : Continuous (fun F : 𝓢'(E, ℂ) => dyadicSmoothDistribution n F x) :=
    continuous_eval_const (dyadicMollifierTest n x)
  have hJl := hEval.continuousAt.tendsto.comp hTl
  have hGl := hEval.continuousAt.tendsto.comp hDl
  have he (l : ℕ) : dyadicCommutator n b
      (fun y => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) y m) x =
      dyadicSmoothDistribution n (ι₂ (W l)) x - b x • dyadicSmoothDistribution n (ι₂ (G l)) x := by
    rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistributionCLM_apply,
      dyadicSmoothDistribution_toTemperedDistribution, dyadicSmoothDistribution_toTemperedDistribution]
    let gl := fun y => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) y m
    have hCD : ContDiff ℝ 1 (dyadicSmooth l (u : E → ℂ)) :=
      (contDiff_dyadicSmooth_of_locallyIntegrable l
        ((Lp.memLp u).locallyIntegrable (by norm_num))).of_le (by simp)
    have hgC : Continuous gl := (hCD.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [dyadicCommutator_eq n hb hgC.locallyIntegrable, dyadicSmooth, dyadicSmooth,
      dyadicSmooth, dyadicSmooth]
    have hW' : (W l : E → ℂ) =ᵐ[volume] fun y => b y • gl y := (hW l).trans (by
      filter_upwards [hG l] with y hy
      exact congrArg (fun q : ℂ => b y • q) hy)
    rw [convolution_congr _ Filter.EventuallyEq.rfl hW',
      convolution_congr _ Filter.EventuallyEq.rfl (hG l)]
  simp_rw [he]
  rw [← dyadicSmoothDistribution_lineDerivOp_toTemperedDistribution n u x m]
  exact hJl.sub (tendsto_const_nhds.smul hGl)

private theorem memLp_real_smul_of_bound {b : E → ℝ} (hb : Continuous b) (M : ℝ)
    (hbs : ∀ x, ‖b x‖ ≤ M) (u : L²) : MemLp (fun x => b x • u x) 2 volume := by
  have hm : Measurable (fun x => b x • u x) :=
    hb.measurable.smul (Lp.stronglyMeasurable u).measurable
  apply MemLp.of_le_mul (c := M) (Lp.memLp u) hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖b x • u x‖ ≤ M * ‖u x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbs _) (norm_nonneg _)

/-- At each fixed smoothing scale, Sobolev convergence of the primitive
gives pointwise convergence to the commutator defined by the
distributional Hölder product. The order of the two product terms is the
one used in the local dissipation identity. -/
theorem exists_dyadicCommutator_distribution_limit {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β)
    (hβ' : β ≤ 1) (b : E → ℝ) (hb : Continuous b) (M : ℝ) (hM : 0 ≤ M)
    (hbs : ∀ x, ‖b x‖ ≤ M) (hbh : ∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β)
    (m : E) (u v : L²) (S G V : ℕ → L²)
    (hu : B (1 - θ) (ι₂ u) = ι₂ v)
    (hS : ∀ l, (S l : E → ℂ) =ᵐ[volume] dyadicSmooth l u)
    (hG : ∀ l, (G l : E → ℂ) =ᵐ[volume] fun x => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) x m)
    (hV : ∀ l, B (1 - θ) (ι₂ (S l)) = ι₂ (V l)) (hlim : Tendsto V atTop (𝓝 v)) :
    ∃ (T : L² →L[ℂ] L²) (J : 𝓢'(E, ℂ)) (z : L²),
      B (-θ) (lineDerivOp m (ι₂ u)) = ι₂ z ∧
      (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
        (∀ᵐ y ∂volume, g y = b y • f y) → B θ (ι₂ g) = ι₂ x → T t = x) ∧
      B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T z) ∧
      ∀ n : ℕ, ∀ x : E,
        Tendsto (fun l : ℕ => dyadicCommutator n b
          (fun y => fderiv ℝ (dyadicSmooth l (u : E → ℂ)) y m) x) atTop
          (𝓝 (dyadicSmoothDistribution n J x - b x •
            fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m)) := by
  obtain ⟨_, _, hT⟩ := exists_positive_bessel_multiplier_clm («E» := E) hθ hβ hβ'
  obtain ⟨T, _, hTapply, hTcompat⟩ := hT b M hM hbs hbh
  obtain ⟨D, hD⟩ := exists_bessel_derivative_clm (1 - θ) m
  have ho : (1 - θ) - 1 = -θ := by ring
  have hDu := hD v (ι₂ u) hu
  rw [ho] at hDu
  have hDG (l : ℕ) : B (-θ) (ι₂ (G l)) = ι₂ (D (V l)) := by
    have H := hD (V l) (ι₂ (S l)) (hV l)
    have Hder : lineDerivOp m (ι₂ (S l)) = ι₂ (G l) :=
      lineDerivOp_toTemperedDistribution_eq_of_contDiff
        ((contDiff_dyadicSmooth_of_locallyIntegrable l
          ((Lp.memLp u).locallyIntegrable (by norm_num))).of_le (by simp))
        (hS l) m (hG l)
    rw [ho, Hder] at H
    exact H
  let z := D v
  let J := B θ (ι₂ (ContinuousLinearMap.adjoint T z))
  have hJ : B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T z) :=
    (besselPotential_neg_apply_eq_iff θ J _).mpr rfl
  refine ⟨T, J, z, hDu, hTapply, hJ, fun n x => ?_⟩
  let g (l : ℕ) (y : E) := b y • G l y
  have hg (l : ℕ) : MemLp (g l) 2 volume := memLp_real_smul_of_bound hb M hbs (G l)
  let W (l : ℕ) := (hg l).toLp (g l)
  have hW (l : ℕ) : (W l : E → ℂ) =ᵐ[volume] g l := (hg l).coeFn_toLp
  have hJ₁ (l : ℕ) : ι₂ (W l) = B θ (ι₂ (ContinuousLinearMap.adjoint T (D (V l)))) :=
    ((besselPotential_neg_apply_eq_iff θ _ _).mp
      (hTcompat (G l) (W l) (D (V l)) (hW l) (hDG l))).symm
  have hG₁ (l : ℕ) : ι₂ (G l) = B θ (ι₂ (D (V l))) :=
    ((besselPotential_neg_apply_eq_iff θ _ _).mp (hDG l)).symm
  have hGu : lineDerivOp m (ι₂ u) = B θ (ι₂ (D v)) :=
    ((besselPotential_neg_apply_eq_iff θ _ _).mp hDu).symm
  have hTl : Tendsto (fun l => ι₂ (W l)) atTop (𝓝 J) := by
    let P : L² →L[ℂ] 𝓢'(E, ℂ) := B θ ∘L ι₂ ∘L ContinuousLinearMap.adjoint T ∘L D
    have H := P.continuous.continuousAt.tendsto.comp hlim
    change Tendsto (fun l => B θ (ι₂ (ContinuousLinearMap.adjoint T (D (V l))))) atTop (𝓝 J) at H
    simpa only [← hJ₁] using H
  have hDl : Tendsto (fun l => ι₂ (G l)) atTop (𝓝 (lineDerivOp m (ι₂ u))) := by
    let P : L² →L[ℂ] 𝓢'(E, ℂ) := B θ ∘L ι₂ ∘L D
    have H := P.continuous.continuousAt.tendsto.comp hlim
    change Tendsto (fun l => B θ (ι₂ (D (V l)))) atTop (𝓝 (B θ (ι₂ (D v)))) at H
    simpa only [← hG₁, ← hGu] using H
  exact commutator_limit_of_tempered_tendsto n x m hb u G W J hG hW hTl hDl

end SpontaneousStochasticity.Endpoint
