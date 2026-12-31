module

public import IntermittentField.Inviscid.Sobolev.Energy.Smooth
public import IntermittentField.Inviscid.Sobolev.Energy.Deriv
public import IntermittentField.Inviscid.Sobolev.Energy.Dens
public import IntermittentField.Inviscid.Balance.Flux.Mult
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import IntermittentField.Inviscid.Sobolev.Energy.Eval

/-!
# The flux `j_ξ` is SS's flux of `(χ'𝐤₀, χ'u)` near `{χ' = 1}°`

`sections/07-inviscid.tex:244`: "the integrand in (e.inv.balance) does not change on the support of `χ` when `𝐤₀` and
`u` are replaced by `𝐤'` and `w`". Let `η = χ'`, `κ = η 𝐤₀`, `w = η u_ξ ∈ H^{1-γ/2}` and let `(T, z)` be SS's
multiplier and potential of `κ ∇ w` (`exists_matrix_endpoint_commutator_sum`). For an admissible `ψ` supported in
`O ⊆ {η = 1}`, `ivbalFlux ψ = lim ∫_D (𝐤₀ ∇u^{ν_n}) · ψ = Σ_{ij} Re ⟪z_{ij}, T_{ij} J^θ ψ_i⟫` (`ivsob_flux_eq`), by
smooth approximation of the `H^θ` test fields (`ivsob_dens`) and the uniform convergence `u^{ν_n} → u_ξ`
(`ivsob_G_smooth`).
-/

public section

open MeasureTheory TemperedDistribution Filter Topology Homogenization AnomalousScaling LineDeriv
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ComplexInnerProductSpace

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (Eucl d))
local notation "D" => cube (0 : Vec d) 0

/-- **The `j`-th flux component against an `H^θ` field supported in `{η = 1}°`** (07:244): `∫ 𝟙_D ∂_j u^{ν_n} g`
tends to `Re ⟪z, J^θ g⟫`, where `z = J^{-θ} ∂_j (η u_ξ)`. -/
theorem ivsob_pair_tendsto (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {η : Vec d → ℝ} (hηD : tsupport η ⊆ D) {O : Set (Vec d)} (hO : IsOpen O) (hOη : ∀ x ∈ O, η x = 1)
    {w : L2 d} (hw : (w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.ofReal (η (WithLp.ofLp x) * inviscidSolution 0 ξ ω (WithLp.ofLp x)))
    {j : Fin d} {z : L2 d}
    (hz : besselPotential (Eucl d) ℂ (-(3 * M.gamma / 4)) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1)
      (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 z)
    {g : Vec d → ℝ} (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ O) (gL pL : L2 d)
    (hgL : (gL : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (g (WithLp.ofLp x)))
    (hpL : besselPotential (Eucl d) ℂ (3 * M.gamma / 4) (Lp.toTemperedDistribution gL) =
      Lp.toTemperedDistribution pL) :
    Tendsto (fun n ↦ ∫ x, ivbalG σ₀ ω ξ n j x * g x) atTop (𝓝 (⟪z, pL⟫ : ℂ).re) := by
  obtain ⟨A, t, ht, hGb⟩ := ivbal_G_bound M hγ σ₀ hω ξ
  have hOD : O ⊆ D := fun x hx ↦ hηD (subset_tsupport η (by simp [hOη x hx]))
  refine ivsob_dens (O := O) hO (G := fun n ↦ ivbalG σ₀ ω ξ n j) (A := A) (fun n ↦ (hGb n j).1)
    (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)) ?_ hgc hgO gL pL hgL hpL
  intro φ hφ hc hs S q' hS hq'
  have h := ivsob_deriv_eval hz (F := fun y ↦ η y * inviscidSolution 0 ξ ω y) (U := inviscidSolution 0 ξ ω)
    hw hφ hc (fun x hx ↦ by simp [hOη x (hs hx)]) hS hq'
  have e : (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)) q' =
      -∫ x, inviscidSolution 0 ξ ω x * fderiv ℝ φ x (basisVec j) := h
  rw [e]
  exact ivsob_G_smooth M hγ σ₀ hω hu hφ hc (hs.trans hOD) j

/-- **The flux through SS's multiplier** (07:244). -/
theorem ivsob_flux_eq (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (σ₀ : {v : ℝ // 0 < v})
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) {ξ : Vec d} (hu : ∃! u, IsInviscidLimit 0 ξ ω u)
    {η : Vec d → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    {O : Set (Vec d)} (hO : IsOpen O) (hOη : ∀ x ∈ O, η x = 1)
    (κ : (Eucl d) → Matrix (Fin d) (Fin d) ℝ)
    (hκ : ∀ y i j, κ y i j = η (WithLp.ofLp y) * coeffField 0 0 ω (WithLp.ofLp y) i j)
    {w : L2 d} (hw : (w : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦
      Complex.ofReal (η (WithLp.ofLp x) * inviscidSolution 0 ξ ω (WithLp.ofLp x)))
    (T : Fin d → Fin d → ((L2 d) →L[ℂ] (L2 d))) (z : Fin d → Fin d → L2 d)
    (hz : ∀ i j, besselPotential (Eucl d) ℂ (-(3 * M.gamma / 4)) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j 1)
      (Lp.toTemperedDistributionCLM ℂ volume 2 w)) = Lp.toTemperedDistributionCLM ℂ volume 2 (z i j))
    (hT : ∀ i j (f t g x : L2 d), besselPotential (Eucl d) ℂ (3 * M.gamma / 4)
      (Lp.toTemperedDistributionCLM ℂ volume 2 f) = Lp.toTemperedDistributionCLM ℂ volume 2 t →
      (∀ᵐ y ∂volume, g y = κ y i j • f y) →
      besselPotential (Eucl d) ℂ (3 * M.gamma / 4) (Lp.toTemperedDistributionCLM ℂ volume 2 g) =
        Lp.toTemperedDistributionCLM ℂ volume 2 x → T i j t = x)
    {ψ : Vec d → Vec d} (hψ : ivbalAdmissible M.gamma ψ) (hψO : tsupport ψ ⊆ O) (v q : Fin d → L2 d)
    (hv : ∀ i, (v i : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (ψ (WithLp.ofLp x) i))
    (hq : ∀ i, besselPotential (Eucl d) ℂ (3 * M.gamma / 4) (Lp.toTemperedDistributionCLM ℂ volume 2 (v i)) =
      Lp.toTemperedDistributionCLM ℂ volume 2 (q i)) :
    ivbalFlux M.gamma σ₀ ω ξ ψ =
      (∑ i, (⟪∑ j, ContinuousLinearMap.adjoint (T i j) (z i j), q i⟫ : ℂ)).re := by
  have hγ0 := hγ.1
  set θ := 3 * M.gamma / 4 with hθ
  obtain ⟨A, t, ht, hGb⟩ := ivbal_G_bound M hγ σ₀ hω ξ
  have hlim := (ivbalFlux_spec M hγ σ₀ hω ξ _).1 hψ
  obtain ⟨Cm, -, hmul⟩ := ivbal_mult M hγ hω.1 hη hηc
  choose Bψ hBψ using hψ.1
  -- the products `g i j = η k₀_{ij} ψ_i`
  let g (i j : Fin d) (x : Vec d) : ℝ := η x * coeffField 0 0 ω x i j * ψ x i
  have hg i j : HasSobolevNormLE θ (g i j) (Cm * Bψ i) := hmul i j _ _ (hBψ i)
  have hψ0 {x : Vec d} (hx : x ∉ O) : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψO h)
  have hdual (j : Fin d) (x : Vec d) : ivbalDual ω ψ j x = ∑ i, g i j x := by
    by_cases hx : x ∈ O
    · simp [ivbalDual, matVecMul, matTranspose, g, hOη x hx]
    · simp [ivbalDual, matVecMul, hψ0 hx, g]
  choose gL pL hgL hpL using fun i j ↦ (by
    obtain ⟨gL, pL, h1, h2, -⟩ := hg i j
    exact ⟨gL, pL, h1, h2⟩ : ∃ gL pL : L2 d, (gL : (Eucl d) → ℂ) =ᵐ[volume] (fun x ↦
      Complex.ofReal (g i j (WithLp.ofLp x))) ∧ besselPotential (Eucl d) ℂ θ (Lp.toTemperedDistribution gL) =
        Lp.toTemperedDistribution pL)
  have hTq i j : T i j (q i) = pL i j := by
    refine hT i j (v i) (q i) (gL i j) (pL i j) (hq i) ?_ (hpL i j)
    filter_upwards [hgL i j, hv i] with y h1 h2
    rw [h1, h2, hκ, Complex.real_smul]
    simp only [g]
    push_cast
    ring
  have hgc i j : HasCompactSupport (g i j) :=
    HasCompactSupport.intro (K := tsupport ψ) hψ.2.1 fun x hx ↦ by
      simp [g, image_eq_zero_of_notMem_tsupport hx]
  have hgO i j : tsupport (g i j) ⊆ O := by
    refine (closure_minimal (fun x hx ↦ subset_tsupport ψ ?_) (isClosed_tsupport ψ)).trans hψO
    intro h0
    exact hx (by simp [g, h0])
  have hconv i j : Tendsto (fun n ↦ ∫ x, ivbalG σ₀ ω ξ n j x * g i j x) atTop (𝓝 (⟪z i j, pL i j⟫ : ℂ).re) :=
    ivsob_pair_tendsto M hγ σ₀ hω hu hηD hO hOη hw (hz i j) (hgc i j) (hgO i j) (gL i j) (pL i j) (hgL i j) (hpL i j)
  have hGm n j : MemLp (ivbalG σ₀ ω ξ n j) 2 volume := ivflux_memLp (hGb n j).1
  have hgm i j : MemLp (g i j) 2 volume := ivflux_memLp (hg i j)
  have hpair n : ivbalPair σ₀ ω ξ n ψ = ∑ j, ∑ i, ∫ x, ivbalG σ₀ ω ξ n j x * g i j x := by
    rw [ivbal_pair_eq σ₀ ω ξ n ψ (hGm n) fun j ↦ ivflux_memLp (ivbal_dual_admissible M hγ hω.1 hψ j).choose_spec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hdual j, Finset.mul_sum]
    exact integral_finsetSum _ fun i _ ↦ (hGm n j).integrable_mul (hgm i j)
  have hlim' : Tendsto (fun n ↦ ivbalPair σ₀ ω ξ n ψ) atTop
      (𝓝 (∑ j, ∑ i, (⟪z i j, pL i j⟫ : ℂ).re)) :=
    (tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦ hconv i j).congr fun n ↦ (hpair n).symm
  rw [tendsto_nhds_unique hlim hlim', Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hTq]
end IntermittentField
