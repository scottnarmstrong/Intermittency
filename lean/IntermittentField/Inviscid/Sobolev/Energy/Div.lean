module

public import IntermittentField.Inviscid.Sobolev.Energy.Flux
import IntermittentField.Inviscid.Sobolev.Energy.Eval

/-!
# `∇·J = 0` for SS's flux near `{χ' = 1}°`

`sections/07-inviscid.tex:244`: "the SS flux of `(𝐤', w)` is divergence free near `supp χ`". For `g ∈ C_c^∞(O)`,
`Σ_i J_i(∂_i g) = Σ_i ⟪Z_i, J^θ ∂_i g⟫ = ivbalFlux(∇g) = 0` (`ivsob_hdiv`): `ivsob_flux_eq` identifies the flux with
SS's, and `ivbal_div_free` gives `ivbalFlux(∇g) = 0`.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology Homogenization AnomalousScaling LineDeriv
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ComplexInnerProductSpace SchwartzMap

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (Eucl d))
local notation "D" => cube (0 : Vec d) 0

/-- **Divergence-free** (07:244): with `J_i = Σ_j J_{ij}`, `Σ_i Re J_i(∂_i g) = 0` for real `g ∈ C_c^∞`, `supp g ⊆ O`. -/
theorem ivsob_hdiv (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    {O : Set (Vec d)} (hO : IsOpen O) (hOη : ∀ x ∈ O, η x = 1)
    (κ : (Eucl d) → Matrix (Fin d) (Fin d) ℝ)
    (hκ : ∀ y i j, κ y i j = η (WithLp.ofLp y) * coeffField 0 0 ω (WithLp.ofLp y) i j)
    {w : L2 d} (hw : (w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.ofReal (η (WithLp.ofLp x) * inviscidSolution 0 ξ ω (WithLp.ofLp x)))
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
    (g : (Eucl d) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgO : tsupport g ⊆ WithLp.ofLp ⁻¹' O) :
    let φ := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    (∑ i, (∑ j, J i j) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ)).re = 0 := by
  intro φ
  set θ := 3 * M.gamma / 4 with hθ
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let e : (Eucl d) ≃ₜ Vec d := L.toHomeomorph
  let gV : Vec d → ℝ := fun y ↦ g (WithLp.toLp 2 y)
  have hgV : (fun x : Eucl d ↦ gV (WithLp.ofLp x)) = g := rfl
  have hgVd : ContDiff ℝ (⊤ : ℕ∞) gV := hg.comp L.symm.contDiff
  have hgVc : HasCompactSupport gV := hgc.comp_homeomorph e.symm
  have hOD : O ⊆ D := fun x hx ↦ hηD (subset_tsupport η (by simp [hOη x hx]))
  have hgVO : tsupport gV ⊆ O := by
    rw [tsupport, show gV = g ∘ e.symm from rfl, Function.support_comp_eq_preimage, ← e.symm.preimage_closure]
    exact fun x hx ↦ hgO hx
  have hsD : tsupport gV ⊆ D := hgVO.trans hOD
  let ψ : Vec d → Vec d := fun x i ↦ fderiv ℝ gV x (basisVec i)
  have hadm : ivbalAdmissible M.gamma ψ := ivbal_grad_admissible M.gamma hgVd hgVc hsD
  have hψO : tsupport ψ ⊆ O := by
    refine (closure_minimal (fun x hx ↦ support_fderiv_subset ℝ ?_) (isClosed_tsupport gV)).trans hgVO
    intro h0
    exact hx (by ext i; simp [ψ, h0])
  have h0 := ivbal_div_free M hγ σ₀ hω ξ hgVd hgVc hsD
  have hψd i : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ ψ x i := (hgVd.fderiv_right (by simp)).clm_apply contDiff_const
  have hψc i : HasCompactSupport fun x ↦ ψ x i := hgVc.fderiv_apply ℝ _
  choose v q hv hq using fun i ↦ (by
    obtain ⟨C, v, q, hv, hq, -⟩ := ivbal_smooth_hasSobolevNormLE (hψd i) (hψc i) θ
    exact ⟨v, q, hv, hq⟩ : ∃ v q : L2 d, (v : (Eucl d) → ℂ) =ᵐ[volume] (fun x ↦ Complex.ofReal (ψ (WithLp.ofLp x) i)) ∧
      besselPotential (Eucl d) ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 v) =
        Lp.toTemperedDistributionCLM ℂ volume 2 q)
  have hfl := ivsob_flux_eq M hγ σ₀ hω hu hη hηc hηD hO hOη κ hκ hw T z hz hT hadm hψO v q hv hq
  rw [h0] at hfl
  have hJi i : besselPotential (Eucl d) ℂ (-θ) (∑ j, J i j) = Lp.toTemperedDistribution
      (∑ j, ContinuousLinearMap.adjoint (T i j) (z i j)) := by
    simp only [map_sum, hJ]
    change _ = Lp.toTemperedDistributionCLM ℂ volume 2 _
    rw [map_sum]
  have key i : ((∑ j, J i j) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ)).re =
      (⟪∑ j, ContinuousLinearMap.adjoint (T i j) (z i j), q i⟫ : ℂ).re := by
    have hψE : ContDiff ℝ (⊤ : ℕ∞) fun x : Eucl d ↦ ψ (WithLp.ofLp x) i := (hψd i).comp L.contDiff
    have hψEc : HasCompactSupport fun x : Eucl d ↦ ψ (WithLp.ofLp x) i := (hψc i).comp_homeomorph e
    have hφ' : lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) φ =
        (hψEc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψE) := by
      refine SchwartzMap.ext fun x ↦ ?_
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have h3 := Complex.ofRealCLM.hasFDerivAt.comp x
        ((hg.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
      rw [show (φ : (Eucl d) → ℂ) = Complex.ofRealCLM ∘ g from rfl, h3.fderiv]
      exact congrArg Complex.ofReal (ivsob_fderiv_ofLp (hgVd.differentiable (by simp)) x i)
    rw [hφ']
    exact (ivsob_dist_re_eval (hJi i) hψE hψEc (hv i) (hq i)).2
  simp only [Complex.re_sum, key] at hfl ⊢
  exact hfl.symm
end IntermittentField
