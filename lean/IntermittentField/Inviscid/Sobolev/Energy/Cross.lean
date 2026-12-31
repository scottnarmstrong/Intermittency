module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.Analysis.Distribution.Sobolev
public import SpontaneousStochasticity.Endpoint.DistributionMollifier
import IntermittentField.Inviscid.Sobolev.Energy.Eval
import SpontaneousStochasticity.Domain.Close.AdjointMollification
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedBalance
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Domain.Close.SmoothMultiplier

/-!
# The cross term of the second limit of (e.inv.balance)

`sections/07-inviscid.tex:219-225`. For `u ∈ H^θ` (with `θ = s₀`), `J ∈ H^{-θ}` and a smooth compactly supported `χ`,
`∫ S_ε J · (S_ε u ∇χ) dx` converges as `ε = 2^{-n} ↓ 0` to `⟨J, u ∇χ⟩`: the mollified distribution `S_n J` and the
mollified potential `S_n u` converge strongly in `H^{-θ}`, `H^θ`, and `∂_iχ` is a bounded multiplier of `H^θ`. This is
the generic part of SS's `domain_mollified_cross_tendsto` (there stated for SS's localized flux): here `J` is any
family of distributions of `H^{-θ}`, given by its `L²` representative.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology LineDeriv
open Homogenization SpontaneousStochasticity SpontaneousStochasticity.Endpoint SpontaneousStochasticity.Domain
open scoped SchwartzMap ComplexInnerProductSpace Convolution

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- **The cross term converges to the pairing `⟨J, u ∇χ⟩`** (07:222-225), `θ ∈ (0,1)`. The limit is
`Re ∑_i ∫ Z_i q_i`, where `Z_i = J^{-θ} J_i` and `q_i = J^θ (u ∂_iχ)`. -/
theorem ivsob_cross_tendsto {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (χ f : (Eucl d) → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (v p : L2 d)
    (hv : (v : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (f x))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 v) =
      Lp.toTemperedDistributionCLM ℂ volume 2 p)
    (J : Fin d → 𝓢'(Eucl d, ℂ)) (Z : Fin d → L2 d)
    (hJ : ∀ i, besselPotential _ ℂ (-θ) (J i) = Lp.toTemperedDistributionCLM ℂ volume 2 (Z i)) :
    ∃ q : Fin d → L2 d, (∀ i, ∃ w : L2 d, ((w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦
        Complex.ofReal (fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1) * f x)) ∧
        besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 w) =
          Lp.toTemperedDistributionCLM ℂ volume 2 (q i)) ∧
      Tendsto (fun n : ℕ ↦ ∫ x : Eucl d, vecDot (fun i ↦ (dyadicSmoothDistribution n (J i) x).re)
        (fun i ↦ dyadicSmooth n f x * fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1))) atTop
        (𝓝 (∑ i, ∫ x, Z i x * q i x).re) := by
  let b (i : Fin d) (x : Eucl d) := fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1)
  have hb (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (b i) := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hbc (i : Fin d) : HasCompactSupport (b i) := hχc.fderiv_apply ℝ (EuclideanSpace.single (𝕜 := ℝ) i 1)
  choose T hT using fun i ↦ domain_smooth_bessel_multiplier hθ hθ1 (b i) (hb i) (hbc i)
  obtain ⟨U, P, hU, hP, hlim⟩ := domain_exists_mollify_tendsto_bessel θ v p hp
  have hfl : LocallyIntegrable f volume := domain_real_density_locallyIntegrable v f hv
  let F (n : ℕ) (i : Fin d) (x : Eucl d) := dyadicSmooth n f x * b i x
  have hF (n : ℕ) (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (F n i) :=
    (contDiff_dyadicSmooth_of_locallyIntegrable n hfl).mul (hb i)
  have hFc (n : ℕ) (i : Fin d) : HasCompactSupport (F n i) := (hbc i).mul_left
  let φ (n : ℕ) (i : Fin d) : 𝓢(Eucl d, ℂ) :=
    ((hFc n i).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hF n i))
  choose V hV hVP using fun n i ↦ hT i (U n) (P n) (hP n)
  choose V₀ hV₀ hV₀P using fun i ↦ hT i v p hp
  have hUf (n : ℕ) (x : Eucl d) : dyadicSmooth n (fun y ↦ (v : (Eucl d) → ℂ) y) x =
      Complex.ofReal (dyadicSmooth n f x) := by
    rw [← domain_ofReal_dyadic_smooth]
    exact congrFun (convolution_congr _ Filter.EventuallyEq.rfl hv) x
  have hrep (n : ℕ) (i : Fin d) : (V n i : (Eucl d) → ℂ) =ᵐ[volume] φ n i := by
    filter_upwards [hV n i, hU n] with x hx hy
    rw [hx, hy]
    have := hUf n x
    rw [this, Complex.real_smul, ← Complex.ofReal_mul, mul_comm]
    rfl
  choose V' P' hV' hP' hlim' using fun i ↦ domain_adjoint_smooth_vary_bessel θ
    (fun n ↦ V n i) (fun n ↦ T i (P n)) (T i p) (fun n ↦ hVP n i)
    (((T i).continuous.tendsto p).comp hlim)
  let ψ (n : ℕ) (i : Fin d) := SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ))
    (dyadicMollifierTest n 0) (φ n i)
  have hψ (n : ℕ) (i : Fin d) : (V' i n : (Eucl d) → ℂ) =ᵐ[volume] ψ n i := by
    refine (hV' i n).trans (.of_forall fun x ↦ ?_)
    rw [show ψ n i x = _ from domain_schwartz_conv_adjoint n (φ n i) (F n i) (fun _ ↦ rfl) x,
      domain_adjoint_dyadic_smooth, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hrep n i] with y hy
    change dyadicMollifier n (y - x) • V n i y = _
    rw [hy, Complex.real_smul]
    exact (Complex.ofReal_mul _ _).symm
  have hψL (n : ℕ) (i : Fin d) : V' i n = (ψ n i).toLp 2 volume := by
    ext1
    exact (hψ n i).trans (SchwartzMap.coeFn_toLp (ψ n i) 2 volume).symm
  have hpair (n : ℕ) (i : Fin d) : J i (ψ n i) = ∫ x, Z i x * P' i n x :=
    ivsob_dist_eval (hJ i) (ψ n i) (P' i n) (by rw [← hψL]; exact hP' i n)
  refine ⟨fun i ↦ T i p, fun i ↦ ⟨V₀ i, ?_, hV₀P i⟩, ?_⟩
  · filter_upwards [hV₀ i, hv] with x hx hx'
    rw [hx, hx', Complex.real_smul, ← Complex.ofReal_mul, mul_comm]
  · have hlimit : Tendsto (fun n ↦ ∑ i, ∫ x, Z i x * P' i n x) atTop (𝓝 (∑ i, ∫ x, Z i x * T i p x)) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      simp only [ivsob_integral_eq_inner]
      exact tendsto_const_nhds.inner (hlim' i)
    have ht := (Complex.continuous_re.tendsto _).comp hlimit
    refine ht.congr fun n ↦ ?_
    have he (i : Fin d) :
        Integrable (fun x ↦ F n i x * (dyadicSmoothDistribution n (J i) x).re) volume ∧
          (∫ x, F n i x * (dyadicSmoothDistribution n (J i) x).re) = (J i (ψ n i)).re :=
      domain_mollified_dist_real_pairing n (hJ i) (φ n i) (F n i) (fun _ ↦ rfl)
    change (∑ i, ∫ x, Z i x * P' i n x).re = _
    have h1 : (∑ i, ∫ x, Z i x * P' i n x) = ∑ i, J i (ψ n i) :=
      Finset.sum_congr rfl fun i _ ↦ (hpair n i).symm
    have h2 : ∑ i, (J i (ψ n i)).re = ∑ i, ∫ x, F n i x * (dyadicSmoothDistribution n (J i) x).re :=
      Finset.sum_congr rfl fun i _ ↦ (he i).2.symm
    rw [h1, Complex.re_sum, h2, ← integral_finsetSum _ fun i _ ↦ (he i).1]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [vecDot, F]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end IntermittentField
