module

public import IntermittentField.Inviscid.Sobolev.Energy.Cross
import SpontaneousStochasticity.Domain.Close.MollifiedBalance
import SpontaneousStochasticity.Domain.Close.MollifiedLimits

/-!
# The second limit of (e.inv.balance): the commutator integral

`sections/07-inviscid.tex:219-225`. Let `κ` be a skew-symmetric matrix field (in the application `κ = χ' k₀`),
`f ∈ H^θ`, and `J = κ∇f ∈ H^{-θ}` a divergence free family of distributions near `supp χ`. With the dyadic mollifier
`S_n` of SS (`dyadicSmooth`, `dyadicSmoothDistribution`), `[S_n, κ]∇f = S_n J - κ ∇S_n f` and `κ ∇S_n f · ∇S_n f = 0`,
so testing the divergence equation of `S_n J` with `χ S_n f` gives the exact identity of SS's
`domain_mollified_energy_balance`, `∫ χ [S_n, κ]∇f · ∇S_n f = - ∫ S_n J · (S_n f ∇χ) → - ⟨J, f ∇χ⟩`.
The statement is generic in `(κ, J, f)`: the identification `J = κ∇f` is not used.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology LineDeriv
open Homogenization SpontaneousStochasticity SpontaneousStochasticity.Endpoint SpontaneousStochasticity.Domain
open scoped SchwartzMap

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- **The second limit of (e.inv.balance)** (07:219-225): `∫ χ [S_n, κ]∇f · ∇S_n f → -⟨J, f ∇χ⟩` as
`n → ∞`, for `κ` skew, `f ∈ H^θ` (`J^θ f = p ∈ L²`), `J^{-θ} J_i = Z_i ∈ L²` and `∑ J_i(∂_i ·) = 0` on tests
supported in an open set `O ⊇ supp χ`. -/
theorem ivsob_commutator_limit {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (κ : (Eucl d) → Mat d)
    (hκ : ∀ x, matTranspose (κ x) = -κ x) (χ f : (Eucl d) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (v p : L2 d)
    (hv : (v : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (f x))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 v) =
      Lp.toTemperedDistributionCLM ℂ volume 2 p)
    (J : Fin d → 𝓢'(Eucl d, ℂ)) (Z : Fin d → L2 d)
    (hJ : ∀ i, besselPotential _ ℂ (-θ) (J i) = Lp.toTemperedDistributionCLM ℂ volume 2 (Z i))
    (O : Set (Eucl d)) (hO : IsOpen O) (hχO : tsupport χ ⊆ O)
    (hdiv : ∀ (g : (Eucl d) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g), tsupport g ⊆ O →
      let φ := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
      (∑ i, J i (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ)).re = 0) :
    ∃ q : Fin d → L2 d, (∀ i, ∃ w : L2 d, ((w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦
        Complex.ofReal (fderiv ℝ χ x (EuclideanSpace.single (𝕜 := ℝ) i 1) * f x)) ∧
        besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 w) =
          Lp.toTemperedDistributionCLM ℂ volume 2 (q i)) ∧
      Tendsto (fun n : ℕ ↦ ∫ x : Eucl d, χ x * vecDot
        (fun i ↦ (dyadicSmoothDistribution n (J i) x).re -
          matVecMul (κ x) (fun j ↦ fderiv ℝ (dyadicSmooth n f) x (EuclideanSpace.single (𝕜 := ℝ) j 1)) i)
        (fun i ↦ fderiv ℝ (dyadicSmooth n f) x (EuclideanSpace.single (𝕜 := ℝ) i 1))) atTop
        (𝓝 (-(∑ i, ∫ x, Z i x * q i x).re)) := by
  obtain ⟨q, hq, hlim⟩ := ivsob_cross_tendsto hθ hθ1 χ f hχ hχc v p hv hp J Z hJ
  refine ⟨q, hq, ?_⟩
  have hfl : LocallyIntegrable f volume := domain_real_density_locallyIntegrable v f hv
  obtain ⟨δ, hδ, hbuf⟩ := hχc.isCompact.exists_cthickening_subset_open hO hχO
  have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine hlim.neg.congr' ?_
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  have hO' : Metric.cthickening ((2 : ℝ)⁻¹ ^ n) (tsupport χ) ⊆ O :=
    (Metric.cthickening_mono hn.le (tsupport χ)).trans hbuf
  have hz : (0 : L2 d) =ᵐ[volume] fun x ↦ Complex.ofReal ((fun _ ↦ (0 : ℝ)) x) :=
    by filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx; simp
  have hb := domain_mollified_energy_balance n κ hκ χ (dyadicSmooth n f) (fun _ ↦ 0) hχ hχc
    (contDiff_dyadicSmooth_of_locallyIntegrable n hfl) J Z hJ 0 hz O
    (fun g hg hgc hs ↦ by simpa using hdiv g hg hgc hs) hO'
  have h0 : dyadicSmooth n (fun _ : Eucl d ↦ (0 : ℝ)) = 0 := by
    funext x
    have h : (fun _ : Eucl d ↦ (0 : ℝ)) = 0 := rfl
    simp [dyadicSmooth, h, convolution_zero]
  simp only [h0, Pi.zero_apply, mul_zero, integral_zero, neg_zero, zero_sub] at hb
  rw [← hb]
  rfl

end IntermittentField
