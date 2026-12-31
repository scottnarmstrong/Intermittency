module

public import IntermittentField.Inviscid.Sobolev.Energy.Div
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
import IntermittentField.Inviscid.Sobolev.Energy.Commutator
import IntermittentField.Inviscid.Sobolev.Energy.RePair
import IntermittentField.Inviscid.Sobolev.Hr.Commutator
import IntermittentField.Inviscid.Sobolev.Modulus.Cutoff
import IntermittentField.Inviscid.Balance.Viscous
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Endpoint.Logarithmic
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import SpontaneousStochasticity.Endpoint.DistributionMollifier

/-!
# The energy flux vanishes below the critical exponent

`sections/07-inviscid.tex:238-246`. On `Ω₂`, if `u_ξ ∈ H^{1-γ/2}_loc(V)` and `χ ∈ C_c^∞(V)`, then `𝓘_ξ(χ) = 0`
(`ivsob_energy_zero`). With `χ' ∈ C_c^∞(V)` equal to one near `supp χ`, `κ = χ' 𝐤₀` and `w = χ' u_ξ`: SS's flux `J` of
`κ∇w` is divergence free near `supp χ` (`ivsob_hdiv`), the commutator integrals `I_n` converge to `-Re Σ_i ∫ Z_i q_i`
(`ivsob_commutator_limit`), which is `𝓘_ξ(χ)` by the identification of the flux (`ivsob_flux_eq`, `ivsob_re_pairing`);
and SS's harmonic summability (`ivsob_commutator_zero`) forces every limit of `I_n` to vanish.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology Homogenization AnomalousScaling LineDeriv
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity SpontaneousStochasticity.Endpoint
open SpontaneousStochasticity.Domain
open scoped ComplexInnerProductSpace SchwartzMap

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (Eucl d))
local notation "D" => cube (0 : Vec d) 0

omit [NeZero d] in
/-- SS's complex commutator integrand is the real one (the `L²` function `w` is `fE` a.e., so its mollification
is `fE`'s). -/
private theorem ivsob_ss_integrand {w : L2 d} {fE : (Eucl d) → ℝ} (hw : (w : (Eucl d) → ℂ) =ᵐ[volume]
    fun x ↦ Complex.ofReal (fE x)) (κ : (Eucl d) → Matrix (Fin d) (Fin d) ℝ) (J : Fin d → Fin d → 𝓢'(Eucl d, ℂ))
    (n : ℕ) (x : Eucl d) :
    let g := fun (n : ℕ) (x : Eucl d) (i : Fin d) =>
      fderiv ℝ (dyadicSmooth n (w : (Eucl d) → ℂ)) x (EuclideanSpace.single (𝕜 := ℝ) i 1)
    let F := fun (n : ℕ) (x : Eucl d) => (WithLp.toLp 2 fun i =>
      dyadicSmoothDistribution n (∑ j, J i j) x - ∑ j, κ x i j • g n x j : EuclideanSpace ℂ (Fin d))
    let G := fun (n : ℕ) (x : Eucl d) => (WithLp.toLp 2 (g n x) : EuclideanSpace ℂ (Fin d))
    vecDot (fun i ↦ (F n x i).re) (fun i ↦ (G n x i).re) = vecDot
      (fun i ↦ (dyadicSmoothDistribution n (∑ j, J i j) x).re -
        matVecMul (κ x) (fun j ↦ fderiv ℝ (dyadicSmooth n fE) x (EuclideanSpace.single (𝕜 := ℝ) j 1)) i)
      (fun i ↦ fderiv ℝ (dyadicSmooth n fE) x (EuclideanSpace.single (𝕜 := ℝ) i 1)) := by
  intro g F G
  have hfl : LocallyIntegrable fE volume := domain_real_density_locallyIntegrable w fE hw
  have hS : (dyadicSmooth n (w : (Eucl d) → ℂ)) = fun y ↦ Complex.ofReal (dyadicSmooth n fE y) := by
    funext y
    rw [← domain_ofReal_dyadic_smooth]
    exact congrFun (convolution_congr _ Filter.EventuallyEq.rfl hw) y
  have hg (y : Eucl d) (j : Fin d) : g n y j =
      Complex.ofReal (fderiv ℝ (dyadicSmooth n fE) y (EuclideanSpace.single (𝕜 := ℝ) j 1)) := by
    change fderiv ℝ (dyadicSmooth n (w : (Eucl d) → ℂ)) y _ = _
    rw [hS]
    have h3 := Complex.ofRealCLM.hasFDerivAt.comp y
      ((contDiff_dyadicSmooth_of_locallyIntegrable n hfl).differentiable (by simp)
        |>.differentiableAt (x := y)).hasFDerivAt
    exact congrFun (congrArg DFunLike.coe h3.fderiv) _
  simp only [vecDot, F, G, hg, Complex.ofReal_re, Complex.sub_re, Complex.re_sum, matVecMul,
    Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The core of `ivsob_energy_zero`: all the analytic data of SS's flux is given. -/
private theorem ivsob_zero_main (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    {O : Set (Vec d)} (hO : IsOpen O) (hOη : ∀ x ∈ O, η x = 1)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hKO : tsupport χ ⊆ O)
    (κ : (Eucl d) → Matrix (Fin d) (Fin d) ℝ)
    (hκ : ∀ y i j, κ y i j = η (WithLp.ofLp y) * coeffField 0 0 ω (WithLp.ofLp y) i j)
    {w p : L2 d} (hw : (w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.ofReal (η (WithLp.ofLp x) * inviscidSolution 0 ξ ω (WithLp.ofLp x)))
    (hp : besselPotential (Eucl d) ℂ (3 * M.gamma / 4) (Lp.toTemperedDistributionCLM ℂ volume 2 w) =
      Lp.toTemperedDistributionCLM ℂ volume 2 p)
    (T : Fin d → Fin d → ((L2 d) →L[ℂ] (L2 d))) (z : Fin d → Fin d → L2 d)
    (J : Fin d → Fin d → 𝓢'(Eucl d, ℂ))
    (hz : ∀ i j, besselPotential (Eucl d) ℂ (-(3 * M.gamma / 4)) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1)
      (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (z i j))
    (hT : ∀ i j (f t g x : L2 d), besselPotential (Eucl d) ℂ (3 * M.gamma / 4)
      (Lp.toTemperedDistributionCLM ℂ volume 2 f) = Lp.toTemperedDistributionCLM ℂ volume 2 t →
      (∀ᵐ y ∂volume, g y = κ y i j • f y) →
      besselPotential (Eucl d) ℂ (3 * M.gamma / 4) (Lp.toTemperedDistributionCLM ℂ volume 2 g) =
        Lp.toTemperedDistributionCLM ℂ volume 2 x → T i j t = x)
    (hJ : ∀ i j, besselPotential (Eucl d) ℂ (-(3 * M.gamma / 4)) (J i j) =
      Lp.toTemperedDistributionCLM ℂ volume 2 (ContinuousLinearMap.adjoint (T i j) (z i j)))
    (hlim : ∀ D₀ : ℝ, Tendsto (fun n : ℕ ↦ ∫ x : Eucl d, χ (WithLp.ofLp x) * vecDot
      (fun i ↦ (dyadicSmoothDistribution n (∑ j, J i j) x).re -
        matVecMul (κ x) (fun j ↦ fderiv ℝ (dyadicSmooth n (fun y : Eucl d ↦ η (WithLp.ofLp y) *
          inviscidSolution 0 ξ ω (WithLp.ofLp y))) x (EuclideanSpace.single (𝕜 := ℝ) j 1)) i)
      (fun i ↦ fderiv ℝ (dyadicSmooth n (fun y : Eucl d ↦ η (WithLp.ofLp y) *
          inviscidSolution 0 ξ ω (WithLp.ofLp y))) x (EuclideanSpace.single (𝕜 := ℝ) i 1))) atTop (𝓝 D₀) → D₀ = 0) :
    ivbalI M.gamma σ₀ ω ξ χ = 0 := by
  have hγ0 := hγ.1
  set θ := 3 * M.gamma / 4 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ]; linarith [hγ.2]
  have hOD : O ⊆ D := fun x hx ↦ hηD (subset_tsupport η (by simp [hOη x hx]))
  have hdiv := fun (g : (Eucl d) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ WithLp.ofLp ⁻¹' O) ↦ ivsob_hdiv M hγ σ₀ hω hu hη hηc hηD hO hOη κ hκ hw T z J hz hT hJ
    g hg hgc hgO
  have hskew : ∀ x, matTranspose (κ x) = -κ x := fun x ↦ by
    have h := ivbal_stream_skew ω (WithLp.ofLp x)
    have hκx : κ x = η (WithLp.ofLp x) • coeffField 0 0 ω (WithLp.ofLp x) := by
      ext i j; simp [hκ]
    rw [hκx]
    simp only [matTranspose] at h ⊢
    rw [Matrix.transpose_smul, h, smul_neg]
  let e : (Eucl d) ≃ₜ Vec d := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph
  have hcE : ContDiff ℝ (⊤ : ℕ∞) (fun x : Eucl d ↦ χ (WithLp.ofLp x)) :=
    hχ.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff
  have hccE : HasCompactSupport (fun x : Eucl d ↦ χ (WithLp.ofLp x)) := hc.comp_homeomorph e
  have htχ : tsupport (fun x : Eucl d ↦ χ (WithLp.ofLp x)) ⊆ WithLp.ofLp ⁻¹' O := by
    rw [tsupport, show (fun x : Eucl d ↦ χ (WithLp.ofLp x)) = χ ∘ e from rfl,
      Function.support_comp_eq_preimage, ← e.preimage_closure]
    exact fun x hx ↦ hKO hx
  have hJi : ∀ i, besselPotential (Eucl d) ℂ (-θ) (∑ j, J i j) = Lp.toTemperedDistributionCLM ℂ volume 2
      (∑ j, ContinuousLinearMap.adjoint (T i j) (z i j)) := fun i ↦ by
    simp only [map_sum, hJ]
  obtain ⟨q, hq, hconv⟩ := ivsob_commutator_limit hθ0 hθ1 κ hskew (fun x ↦ χ (WithLp.ofLp x))
    (fun x ↦ η (WithLp.ofLp x) * inviscidSolution 0 ξ ω (WithLp.ofLp x)) hcE hccE w p hw hp
    (fun i ↦ ∑ j, J i j) (fun i ↦ ∑ j, ContinuousLinearMap.adjoint (T i j) (z i j)) hJi
    (WithLp.ofLp ⁻¹' O) (hO.preimage (PiLp.continuous_ofLp 2 _)) htχ hdiv
  have hD0 := hlim _ hconv
  let ψ : Vec d → Vec d := fun x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i)
  have hsD : tsupport χ ⊆ D := hKO.trans hOD
  have hadm : ivbalAdmissible M.gamma ψ := ivbal_I_admissible M hγ σ₀ hω hu hχ hc hsD
  have hψO : tsupport ψ ⊆ O := by
    refine (closure_minimal (fun x hx ↦ support_fderiv_subset ℝ ?_) (isClosed_tsupport χ)).trans hKO
    intro h0
    exact hx (by ext i; simp [ψ, h0])
  choose wv hwv hwq using hq
  have hrep i : (wv i : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (ψ (WithLp.ofLp x) i) := by
    refine (hwv i).trans (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 := ivsob_fderiv_ofLp (hχ.differentiable (by simp)) x i
    simp only [ψ]
    rw [h1]
    by_cases h0 : fderiv ℝ χ (WithLp.ofLp x) (basisVec i) = 0
    · simp [h0]
    · rw [hOη _ (hKO (support_fderiv_subset ℝ (fun h ↦ h0 (by simp [h]))))]
      push_cast
      ring
  have hfl := ivsob_flux_eq M hγ σ₀ hω hu hη hηc hηD hO hOη κ hκ hw T z hz hT hadm hψO wv q hrep hwq
  have hψc i : HasCompactSupport fun x ↦ ψ x i := (hc.fderiv_apply ℝ _).mul_left
  have hre i := ivsob_re_pairing (θ := θ) (∑ j, ContinuousLinearMap.adjoint (T i j) (z i j)) (hψc i) (wv i) (q i)
    (hrep i) (hwq i)
  have hsum : (∑ i, (⟪∑ j, ContinuousLinearMap.adjoint (T i j) (z i j), q i⟫ : ℂ)).re =
      (∑ i, ∫ x, (∑ j, ContinuousLinearMap.adjoint (T i j) (z i j)) x * q i x).re := by
    simp only [Complex.re_sum, hre]
  unfold ivbalI
  rw [hfl, hsum]
  exact hD0

/-- **`𝓘_ξ(χ) = 0` below the critical exponent** (07:238-246): on `Ω₂`, if the inviscid limit is unique and
`u_ξ ∈ H^{1-γ/2}_loc(V)` for an open `V ⊆ □_0`, then `𝓘_ξ(χ) = 0` for every `χ ∈ C_c^∞(V)`. -/
theorem ivsob_energy_zero (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    (V : TopologicalSpace.Opens (Vec d)) (hVD : (V : Set (Vec d)) ⊆ D)
    (hmem : MemLocalSobolev (1 - M.gamma / 2) V (inviscidSolution 0 ξ ω))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) :
    ivbalI M.gamma σ₀ ω ξ χ = 0 := by
  have hγ0 := hγ.1
  have hγ1 : M.gamma ≤ 1 := by linarith [hγ.2]
  set u := inviscidSolution 0 ξ ω with hudef
  obtain ⟨ζ, hKO⟩ := domain_exists_supported_cutoff V hc hs
  obtain ⟨η, hη, hηc, hηV⟩ := ζ
  have hO : IsOpen (interior {x | η x = 1}) := isOpen_interior
  have hOη : ∀ x ∈ interior {x | η x = 1}, η x = 1 := fun x hx ↦
    (interior_subset hx : x ∈ {x | η x = 1})
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
  -- the localized potential `w = η u` and its `H^θ` representative
  obtain ⟨C, hC⟩ := hmem ⟨η, hη, hηc, hηV⟩
  have hC2 := ivflux_hasSobolevNormLE_mono (s := 3 * M.gamma / 4) (by linarith [hγ.2]) hC
  obtain ⟨w, v, hw, hv, -⟩ := hC
  obtain ⟨w₂, p, hw₂, hp, -⟩ := hC2
  have hww : w₂ = w := Lp.ext (by filter_upwards [hw, hw₂] with x h1 h2; rw [h2, h1])
  subst hww
  have hwe : MemLogarithmicEndpoint M.gamma w₂ := memLogarithmicEndpoint_of_besselPotential _ w₂ v hv
  have hw' : (w₂ : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (η (WithLp.ofLp x) * u (WithLp.ofLp x)) := hw
  -- SS's flux of `κ ∇ w`
  obtain ⟨A, B, hA, hB, hκc, hκb, hκm⟩ := ivsob_cutoff_modulus M hγ hω.1 hη1 hηc
  obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuous hχ.continuous
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  obtain ⟨T, J, z, hz, hlim⟩ := ivsob_commutator_zero hγ0 hγ1
    (fun x : Eucl d ↦ η (WithLp.ofLp x) • coeffField 0 0 ω (WithLp.ofLp x)) hκc A B hA hB hκb hκm w₂ hwe
    (fun x ↦ χ (WithLp.ofLp x)) C₀ hC₀0 (fun x ↦ by simpa using hC₀ (WithLp.ofLp x))
  refine ivsob_zero_main M hγ σ₀ hω hu hη1 hηc (hηV.trans hVD) hO hOη hχ hc hKO
    (fun x : Eucl d ↦ η (WithLp.ofLp x) • coeffField 0 0 ω (WithLp.ofLp x)) (fun y i j ↦ by simp) hw' hp T z J
    (fun i j ↦ (hz i j).1) (fun i j ↦ (hz i j).2.1) (fun i j ↦ (hz i j).2.2) fun D₀ hD₀ ↦ ?_
  refine hlim D₀ (hD₀.congr fun n ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have h2 := ivsob_ss_integrand hw' (fun x : Eucl d ↦ η (WithLp.ofLp x) • coeffField 0 0 ω (WithLp.ofLp x)) J n x
  dsimp only at h2 ⊢
  exact congrArg (fun t ↦ χ (WithLp.ofLp x) * t) h2.symm

end IntermittentField
