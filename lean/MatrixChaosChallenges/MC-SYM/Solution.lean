module
public import MatrixChaos.Frozen.exists_isSepNoise
public import MatrixChaos.Frozen.exists_isEnergyLimit
public import MatrixChaos.Frozen.exists_isIsotropicDivFreeCov
public import MatrixChaos.Frozen.exists_isCompNoise
public import MatrixChaos.Frozen.exists_isCompFlow
public import MatrixChaos.Frozen.exists_isCompLimit
public import MatrixChaos.Frozen.exists_isCRVField
public import MatrixChaos.Frozen.energyLimit_ball_moment_bounds
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_sepChaos
public import MatrixChaos.Frozen.exists_measure_matPairing_skew_compLimit_ne_zero_pos
public import MatrixChaos.Frozen.exists_not_identDistrib_compLimit_of_symPosRadon
public import MatrixChaos.Frozen.exists_not_identDistrib_compLimit_of_symm
public import MatrixChaos.Frozen.exists_not_identDistrib_matPairing_of_symPosRadon
public import MatrixChaos.Frozen.exists_not_identDistrib_matPairing_of_symm
public import MatrixChaos.Frozen.integral_matPairing_skew_sq_pos
public import MatrixChaos.Frozen.lintegral_energyLimit_ball_sq_eq_top
public import MatrixChaos.Frozen.lintegral_trace_energyLimit_sq_ne_crv_of_crv13
public import MatrixChaos.Frozen.matPairing_smul_skew_eq_zero
public import MatrixChaos.Frozen.not_identDistrib_crv_energyLimit_of_crv13
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
/-!
# Comparator Solution for MC-SYM

These theorems cover Theorem 5.4 of *Matrix multiplicative chaos*. The two comparisons with the chaos of
[CRV13] in part (iv) assume the external proposition `MatrixChaos.External.CRV13Thm1`, copied below. The
library also proves them without this hypothesis (`MatrixChaos.lintegral_trace_energyLimit_sq_ne_crv` and
`MatrixChaos.not_identDistrib_crv_energyLimit`); these forms are not among the theorems of this Challenge.
`existsUnique_tendstoInL2_sepChaos` is an auxiliary theorem, used in the definition of `sepChaos`.
-/
@[expose] public section
namespace MatrixChaosChallenge.MatrixChaos
open MeasureTheory ProbabilityTheory Matrix Filter Topology
section
variable {d : ℕ}
/-- `λ_Ω := 2 σ_Ω² / (d - 1)` (e.tensor). -/
noncomputable def lambdaOmega (d : ℕ) (σΩ2 : ℝ) : ℝ := 2 * σΩ2 / (d - 1)
/-- `λ_S := 2 d σ_S² / ((d - 1)(d + 2))` (e.tensor). -/
noncomputable def lambdaS (d : ℕ) (σS2 : ℝ) : ℝ := 2 * d * σS2 / ((d - 1) * (d + 2))
/-- The isotropic tensor `𝖢(σ_S², σ_Ω²)` of (e.tensor), with the Kronecker deltas written as
`if`-expressions. -/
noncomputable def isoTensor (d : ℕ) (σS2 σΩ2 : ℝ) (i j k l : Fin d) : ℝ :=
  (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
    + (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (if i = l then 1 else 0)
      * (if j = k then 1 else 0)
    - lambdaS d σS2 / d * (if i = j then 1 else 0) * (if k = l then 1 else 0)
end
section
open scoped NNReal
variable {d : ℕ}
/-- `K_t(x, y) := ∫_0^t k₀(e^s (x - y)) ds` for `t ≥ 0` (Definition 4.1, `01-statements.tex:328`). -/
noncomputable def kernelK (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..t, k₀ (Real.exp s • (x - y))
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The noise of Definition 4.2 (`01-statements.tex:332`): `(X_t(x))_{t ≥ 0, x ∈ ℝ^d}` is a centred Gaussian
field with values in `sl(d)`, continuous in `t`, with
`E[(X_t(x))_ij (X_{t'}(y))_kl] = 𝖢_ijkl K_{t ∧ t'}(x, y)`, `𝖢 = 𝖢(σ_S², σ_Ω²)`. The values are random
variables (measurable); continuity in `t` and `tr X_t(x) = 0` hold for every `ω`. -/
structure IsSepNoise (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σS2 σΩ2 : ℝ)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Each `X_t(x)` is a random matrix. -/
  measurable : ∀ t x, Measurable fun ω => X t ω x
  /-- `X` is a Gaussian field (indexed by `(t, x)`). -/
  gaussian : IsGaussianProcess (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P
  /-- `X` is centred. -/
  centred : ∀ t x i j, ∫ ω, X t ω x i j ∂P = 0
  /-- Continuity in `t`. -/
  continuous : ∀ ω x, Continuous fun t => X t ω x
  /-- The values lie in `sl(d)`. -/
  traceless : ∀ t ω x, (X t ω x).trace = 0
  /-- The covariance (e.sep.noise). -/
  cov : ∀ t t' x y i j k l, ∫ ω, X t ω x i j * X t' ω y k l ∂P =
    isoTensor d σS2 σΩ2 i j k l * kernelK k₀ (min t t') x y
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- `A n → L` in `L²(P)` along the filter `l`, entrywise: every entry of `L` is in `L²(P)` and
`‖A_n(·)_ij - L(·)_ij‖_{L²(P)} → 0` for all `i, j`. -/
def TendstoInL2 {ι : Type*} (P : Measure Ω) (A : ι → Ω → Matrix (Fin d) (Fin d) ℝ)
    (l : Filter ι) (L : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun ω => A n ω i j - L ω i j) 2 P) l (𝓝 0)
/-- The increment `Δ_j := G_{(j+1)T/N} - G_{jT/N}` over the `j`-th of the `N` equal subintervals
of `[0, T]` (Proposition 2.5(iv), `01-statements.tex:95`). -/
noncomputable def meshIncrement (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0) (N j : ℕ)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  G ((j + 1) * T / N) ω - G (j * T / N) ω
/-- The Euler product `(Id + β Δ_{N-1}) ⋯ (Id + β Δ_1)(Id + β Δ_0)` of (e.bm.mesh), the later
increments on the left (the order of `d𝐇 = β d𝐆 𝐇`). -/
noncomputable def eulerProduct (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).reverse.map fun j => 1 + β • meshIncrement G T N j ω).prod
end
section
open scoped NNReal
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
theorem IsSepNoise.toOriginal (h : IsSepNoise P X σS2 σΩ2 k₀) :
    _root_.MatrixChaos.IsSepNoise P X σS2 σΩ2 k₀ :=
  ⟨h.measurable, h.gaussian, h.centred, h.continuous, h.traceless, h.cov⟩
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Well-definedness of the separable ordered chaos (Remark 5.6): for each `x` and `t`, the Euler products of
`β X_·(x)` over the dyadic partitions of `[0, t]` converge in `L²(P)`, and the limit is unique modulo `P`-null
sets. -/
theorem existsUnique_tendstoInL2_sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct (fun s ω => X s ω x) β t (2 ^ n)) atTop L := by
  exact _root_.MatrixChaos.existsUnique_tendstoInL2_sepChaos hX.toOriginal β t x
/-- The separable ordered chaos `E_t(x)` (Definition 4.2, (e.sep)) with coupling `β`: the `L²(P)` limit of the
dyadic Euler products of `β X_·(x)` on `[0, t]`, chosen from `existsUnique_tendstoInL2_sepChaos`. -/
noncomputable def sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_tendstoInL2_sepChaos hX β t x).exists.choose
/-- `E'` is a version of the separable ordered chaos which is jointly measurable in `(ω, x)`
for each `t`: `E'_t(x) = E_t(x)` almost surely for all `t, x`. -/
def IsJointVersion (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ t, Measurable (Function.uncurry (E' t))) ∧
    ∀ t x, (fun ω => E' t ω x) =ᵐ[P] sepChaos hX β t x
end
section
variable {d : ℕ}
/-- The pairing `⟨Φ, M⟩ := ∑_ij (M Φ_ij)_ij` of a matrix test function with a matrix-valued
distribution (`01-statements.tex:12`). -/
noncomputable def matPairing
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (M : Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : ℝ :=
  ∑ i, ∑ j, M (Φ i j) i j
/-- A random distribution (`01-statements.tex:12`): a map `M` from the probability space to `𝒟'(ℝ^d; ℝ^{d×d})`
such that every `⟨Φ, M⟩` is a random variable. -/
def IsRandomDistribution {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  ∀ Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
    Measurable fun ω => matPairing Φ (M ω)
/-- The Frobenius pairing `M : N := tr(Mᵗ N)` (`01-statements.tex:10`). -/
noncomputable def frob (M N : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Mᵀ * N).trace
end
section
open scoped ENNReal
variable {d : ℕ}
/-- The pairing `⟨Φ, g⟩ := ∫ Φ(x) : g(x) dx` of a matrix field with a matrix function (`01-statements.tex:12`;
`M : N = tr(Mᵗ N)`). -/
noncomputable def funPairing (Φ g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ x, frob (Φ x) (g x)
/-- The squared `H^s` norm of a matrix test function,
`‖Φ‖²_{H^s} = ∫ (1 + 4π²|ξ|²)^s ∑_ij |𝓕Φ_ij(ξ)|² dξ` (Mathlib's Fourier transform; this is
`(2π)^{-d} ∫ (1 + |ξ|²)^s |Φ̂(ξ)|_F² dξ` in the normalization of `01-statements.tex:12`). -/
noncomputable def sobolevNormSq (s : ℝ)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ∑ i, ∑ j, ‖FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2
/-- The `H^{-s}` norm (`01-statements.tex:12`) of the matrix-valued distribution `u` whose pairing with the
matrix test functions is `L Φ = ⟨Φ, u⟩`, in dual form:
`‖u‖_{H^{-s}} = sup {|⟨Φ, u⟩| : Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d}), ‖Φ‖_{H^s} ≤ 1}`, which is `⊤` if `u ∉ H^{-s}`. -/
noncomputable def sobolevNegNorm (s : ℝ)
    (L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) : ℝ≥0∞ :=
  ⨆ (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (_ : sobolevNormSq s Φ ≤ 1), ‖L Φ‖ₑ
end
section
variable {d : ℕ}
/-- `c(𝖢) := σ_S² + σ_Ω²`. -/
def tensorC (σS2 σΩ2 : ℝ) : ℝ := σS2 + σΩ2
end
section
open scoped ENNReal
variable {d : ℕ}
/-- The matrix field `x ↦ Φ(x)` of a matrix test function `Φ = (Φ_ij)`. -/
noncomputable def testMatrix
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Φ i j x
/-- The product `χ Φ` of a scalar test function and a matrix test function. -/
noncomputable def testSmul
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
  fun i j => TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) χ.contDiff (Φ i j)
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- `M` is the random distribution of Theorem 4.4(i) (`01-statements.tex:371`): a random distribution such
that `E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` as `t → ∞` for every `χ ∈ C_c^∞(ℝ^d)` and every `s > α_β / 2`, where
`M_t` has the density `E'_t` for any jointly measurable version `E'`. The pairing of `χ M_t - χ M` with `Φ` is
`⟨χ Φ, M_t⟩ - ⟨χ Φ, M⟩`. -/
def IsSepChaosLimit (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  IsRandomDistribution M ∧
    ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsJointVersion hX β E' →
      ∀ (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (s : ℝ),
        β ^ 2 * tensorC σS2 σΩ2 / 2 < s →
        Tendsto (fun t : ℝ≥0 => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
            funPairing (testMatrix (testSmul χ Φ)) (E' t ω) - matPairing (testSmul χ Φ) (M ω))
              ^ 2 ∂P) atTop (𝓝 0)
end
section
variable {d : ℕ}
/-- Condition (K2) (`01-statements.tex:327`), with its data `κ₀` and `φ` explicit: `k₀ = κ₀ φ * φ̃`, where
`κ₀ > 0`, `φ̃(z) := φ(-z)` and `φ ∈ C_c^∞(ℝ^d)` is nonnegative, supported in `B(0, 1/2)`, with `‖φ‖_{L²} = 1`.
The convolution is written out: `(φ * φ̃)(z) = ∫ φ(y) φ(y - z) dy`. -/
def SatisfiesK2 (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < κ₀ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
    tsupport φ ⊆ Metric.ball 0 (1 / 2) ∧ ∫ z, φ z ^ 2 = 1 ∧
    ∀ z, k₀ z = κ₀ * ∫ y, φ y * φ (y - z)
end
section
open scoped NNReal
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin d) (Fin d) ℝ) ⊤}
/-- The two definitions of the chosen limit agree by proof irrelevance. -/
theorem IsSepChaosLimit.toOriginal (h : IsSepChaosLimit hX β M) :
    _root_.MatrixChaos.IsSepChaosLimit hX.toOriginal β M := h
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 5.4(i): in the setting of Definition 4.2 with (K2) (and `κ₀ = 1`), `β ≠ 0` and
`0 < α_β < d` (the case `σ_Ω² = 0` included), for the limit `M` of Theorem 4.4,
`E[⟨φ J, M⟩²] > 0` for every nonzero `J ∈ so(d)` and every nonnegative `φ ∈ C_c^∞(ℝ^d)` which is not
zero. -/
theorem integral_matPairing_skew_sq_pos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0)
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ : φ ≠ 0) :
    Integrable (fun ω => matPairing (fun i j => J i j • φ) (M ω) ^ 2) P ∧
      0 < ∫ ω, matPairing (fun i j => J i j • φ) (M ω) ^ 2 ∂P := by
  exact _root_.MatrixChaos.integral_matPairing_skew_sq_pos
    hd hS hΩ hne hk₀ hX.toOriginal hβ hα0 hα hM.toOriginal hJ hJ0 φ hφ0 hφ
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The Euler composition `Ψ_{N-1} ∘ ⋯ ∘ Ψ_1 ∘ Ψ_0` for (e.comp.flow) on the `N` equal
subintervals `[t_j, t_{j+1}]` of `[s, t]`, `t_j = s + j (t - s)/N`, with the Euler maps
`Ψ_j(y) = y - g(t_j)^{1/2} (W_{t_{j+1}}(y) - W_{t_j}(y))` (for `g ≡ γ`: `β = γ^{1/2}`). -/
noncomputable def compEulerFlow
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  (List.range N).foldl
    (fun f j => (fun y => y - Real.sqrt (g (s + j * (t - s) / N)) •
      (W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y)) ∘ f) id
end
section
variable {d : ℕ}
/-- The Jacobian matrix `(Df)_ij := ∂_j f_i` (`01-statements.tex:10`) of a map `f : ℝ^d → ℝ^d` at `x`. -/
noncomputable def jacobian (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- `φ` is a flow of (e.comp.flow) with intensity `g` (Definition 3.2 and Proposition 3.3(i)): each
`φ_{s,t}(x)` is a random vector; for `s ≤ t` and every `x`, `φ_{s,t}(x)` is the `L²(P)` limit of the dyadic
Euler compositions (the solution of (e.comp.flow)); and for every `ω`, each `φ_{s,t}`, `s ≤ t`, is a `C¹`
diffeomorphism of `ℝ^d`, and `φ_{s,t}(x)` and `Dφ_{s,t}(x)` are continuous in `(s, t, x)` on `s ≤ t`. The
values for `s > t` are not used. The class `C^∞` of Proposition 3.3(i) is the separate theorem
`ae_contDiff_compFlow` (every statement of the paper about the flow uses only `C¹`). -/
structure IsCompFlow (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Each `φ_{s,t}(x)` is a random vector. -/
  measurable : ∀ s t x, Measurable fun ω => φ s t ω x
  /-- `φ_{s,t}(x)` is the `L²(P)` limit of the dyadic Euler compositions. -/
  tendsto_euler : ∀ s t, s ≤ t → ∀ x, MemLp (fun ω => φ s t ω x) 2 P ∧
    Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - φ s t ω x) 2 P)
      atTop (𝓝 0)
  /-- For every `ω`, `φ_{s,t}` is a `C¹` diffeomorphism. -/
  diffeo : ∀ s t, s ≤ t → ∀ ω, ContDiff ℝ 1 (φ s t ω) ∧ Function.Bijective (φ s t ω) ∧
    ContDiff ℝ 1 (Function.invFun (φ s t ω))
  /-- Continuity in `(s, t, x)`. -/
  continuous : ∀ ω, ContinuousOn
    (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => φ p.1 p.2.1 ω p.2.2) {p | p.1 ≤ p.2.1}
  /-- Continuity of the Jacobian in `(s, t, x)`. -/
  continuous_jacobian : ∀ ω, ContinuousOn
    (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      jacobian (fun y => (φ p.1 p.2.1 ω y : Fin d → ℝ)) p.2.2) {p | p.1 ≤ p.2.1}
/-- `Y_{s,t} := φ_{s,t}⁻¹` (Definition 3.2, `01-statements.tex:225`), for a flow `φ`; `Y_t := Y_{0,t}`. -/
noncomputable def compInvFlow
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  Function.invFun (φ s t ω)
/-- `E_{s,t}(x) := (D Y_{s,t}(x))ᵗ` (Definition 3.2, `01-statements.tex:225`), so
`(E_{s,t})_ij = ∂_i (Y_{s,t})_j`; `E_t := E_{0,t}`. The composition chaos with intensity `γ` is
`(E_t)_{t ≥ 0}` for a flow with `g ≡ γ`; `M^comp_t` is the random distribution with density `E_t`, whose
pairing with a matrix test function `Φ` is `funPairing (testMatrix Φ) (compE φ 0 t ω)`. -/
noncomputable def compE
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (jacobian (fun y => (compInvFlow φ s t ω y : Fin d → ℝ)) x)ᵀ
/-- `M` is the limit `M^comp` of Proposition 3.4(ii) for the flow `φ`: a random distribution such
that `⟨Φ, M^comp_t⟩ → ⟨Φ, M⟩` in `L²(P)` as `t → ∞` for every matrix test function `Φ`, where
`⟨Φ, M^comp_t⟩ = ∫ Φ(x) : E_t(x) dx`. -/
def IsCompLimit (P : Measure Ω)
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  IsRandomDistribution M ∧
    ∀ Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      MemLp (fun ω => matPairing Φ (M ω)) 2 P ∧
        Tendsto (fun t : ℝ≥0 => eLpNorm
          (fun ω => funPairing (testMatrix Φ) (compE φ 0 t ω) - matPairing Φ (M ω)) 2 P)
          atTop (𝓝 0)
/-- The noise of Definition 3.2 (`01-statements.tex:216`): `(W_u(x))_{u ≥ 0, x ∈ ℝ^d}` is a centred Gaussian
field with values in `ℝ^d`, continuous in `u` and smooth in `x`, with (e.comp.noise)
`E[(W_u(x))_i (W_{u'}(y))_k] = ∫_0^{u ∧ u'} e^{-2r} Q_ik(e^r (x - y)) dr`. The values are random variables;
continuity in `u` and smoothness in `x` hold for every `ω`. -/
structure IsCompNoise (P : Measure Ω)
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Each `W_u(x)` is a random vector. -/
  measurable : ∀ u x, Measurable fun ω => W u ω x
  /-- `W` is a Gaussian field (indexed by `(u, x)`). -/
  gaussian : IsGaussianProcess (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => W p.1 ω p.2) P
  /-- `W` is centred. -/
  centred : ∀ u x, ∫ ω, W u ω x ∂P = 0
  /-- Continuity in `u`. -/
  continuous : ∀ ω x, Continuous fun u => W u ω x
  /-- Smoothness in `x`. -/
  smooth : ∀ u ω, ContDiff ℝ (⊤ : ℕ∞) (W u ω)
  /-- The covariance (e.comp.noise). -/
  cov : ∀ u u' x y i k, ∫ ω, W u ω x i * W u' ω y k ∂P =
    ∫ r in (0 : ℝ)..(min u u' : ℝ≥0), Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k
end
section
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
/-- A random vector field `ψ` on `ℝ^d` is isotropic if `R ψ(Rᵗ ·)` has the law of `ψ` for every
`R ∈ O(d)` (`01-statements.tex:61`). -/
def IsIsotropicField (P : Measure Ω) (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    IdentDistrib (fun ω x => R *ᵥ ψ ω (Matrix.toEuclideanLin Rᵀ x)) ψ P P
/-- A random vector field `ψ` on `ℝ^d` is stationary if `ψ(· + z)` has the law of `ψ` for every
`z ∈ ℝ^d` (`01-statements.tex:61`). -/
def IsStationaryField (P : Measure Ω) (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ z : EuclideanSpace ℝ (Fin d), IdentDistrib (fun ω x => ψ ω (x + z)) ψ P P
end
section
open scoped NNReal
variable {d : ℕ}
/-- Assumption 3.1 (`01-statements.tex:211`): `Q : ℝ^d → ℝ^{d×d}` is the covariance
`Q_ik(z) = E[ψ_i(z) ψ_k(0)]` of a centred, stationary and isotropic Gaussian vector field `ψ` on `ℝ^d` with
smooth sample paths and `div ψ = 0`, such that `Q(z) = 0` for `|z| ≥ R₀`, for some `R₀ < ∞`, and
`E[|Dψ(0) e|²] = 1` for `e ∈ S^{d-1}`. The field lives on some probability space; smoothness and `div ψ = 0`
hold for every `ω` (the conventions of `exists_isotropic_divFree_gaussianField`, which is the non-vacuity of
this assumption). -/
def IsIsotropicDivFreeCov (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
      IsProbabilityMeasure P ∧ IsGaussianProcess (fun x ω => ψ ω x) P ∧
      (∀ x, ∫ ω, ψ ω x ∂P = 0) ∧ IsStationaryField P ψ ∧ IsIsotropicField P ψ ∧
      (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω)) ∧ (∀ ω x, (jacobian (ψ ω) x).trace = 0) ∧
      (∀ z i k, Q z i k = ∫ ω, ψ ω z i * ψ ω 0 k ∂P) ∧
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
        ∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P = 1) ∧
  ∃ R₀ : ℝ, ∀ z : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖z‖ → Q z = 0
end
section
open scoped NNReal
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
theorem IsCompNoise.toOriginal (h : IsCompNoise P W Q) :
    _root_.MatrixChaos.IsCompNoise P W Q :=
  ⟨h.measurable, h.gaussian, h.centred, h.continuous, h.smooth, h.cov⟩
theorem IsCompFlow.toOriginal (h : IsCompFlow P W g φ) :
    _root_.MatrixChaos.IsCompFlow P W g φ :=
  ⟨h.measurable, h.tendsto_euler, h.diffeo, h.continuous, h.continuous_jacobian⟩
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Theorem 5.4(ii): let `M^comp` be as in Proposition 3.4, with any `γ > 0`. For every nonzero
`J ∈ so(d)` there is `ζ ∈ C_c^∞(ℝ^d)` with `P(⟨ζ J, M^comp⟩ ≠ 0) > 0`. -/
theorem exists_measure_matPairing_skew_compLimit_ne_zero_pos (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0) :
    ∃ ζ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      0 < P {ω | matPairing (fun i j => J i j • ζ) (M ω) ≠ 0} := by
  exact _root_.MatrixChaos.exists_measure_matPairing_skew_compLimit_ne_zero_pos
    hd hQ hW.toOriginal hγ hφ.toOriginal hM hJ hJ0
end
section
variable {d : ℕ}
/-- Theorem 5.4(iii), first sentence: if a random distribution `μ` takes its values in the
symmetric matrices, that is `⟨Φ, μ⟩ = ⟨Φᵗ, μ⟩` for all `Φ`, then `⟨φ J, μ⟩ = 0` for all
`φ ∈ C_c^∞(ℝ^d)` and `J ∈ so(d)`. -/
theorem matPairing_smul_skew_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω))
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (ω : Ω) :
    matPairing (fun i j => J i j • φ) (μ ω) = 0 := by
  exact _root_.MatrixChaos.matPairing_smul_skew_eq_zero hμ hsym φ hJ ω
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 5.4(iii), consequence for the separable chaos: in the setting of Theorem 5.4(i), `M`
does not have the law of a random distribution `μ` with values in the symmetric matrices
(`⟨Φ, μ⟩ = ⟨Φᵗ, μ⟩` for all `Φ`), on any probability space: some pairing `⟨Φ, ·⟩` has different
laws under `M` and `μ`. -/
theorem exists_not_identDistrib_matPairing_of_symm (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {μ : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω)) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (μ ω')) P P' := by
  exact _root_.MatrixChaos.exists_not_identDistrib_matPairing_of_symm
    hd hS hΩ hne hk₀ hX.toOriginal hβ hα0 hα hM.toOriginal hμ hsym
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- A Radon measure `𝓜` on `ℝ^d` with values in `Sym₊(d)`, given by its trace `ν = tr 𝓜`
(locally finite) and its density `Π` with respect to `ν` (measurable, nonnegative, of trace
one): `𝓜(dx) = Π(x) ν(dx)`. -/
structure IsSymPosRadon (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- `ν` is locally finite. -/
  locallyFinite : IsLocallyFiniteMeasure ν
  /-- The density is measurable. -/
  measurable : Measurable dens
  /-- The density is nonnegative. -/
  posSemidef : ∀ x, (dens x).PosSemidef
  /-- The density has trace one, so `ν` is the trace of `𝓜`. -/
  trace_eq_one : ∀ x, (dens x).trace = 1
end
section
variable {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
  {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
theorem isSymPosRadon_original_iff :
    _root_.MatrixChaos.IsSymPosRadon ν dens ↔ IsSymPosRadon ν dens :=
  ⟨fun h => ⟨h.locallyFinite, h.measurable, h.posSemidef, h.trace_eq_one⟩,
    fun h => ⟨h.locallyFinite, h.measurable, h.posSemidef, h.trace_eq_one⟩⟩
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 5.4(iii), consequence for the separable chaos, last clause: in the setting of
Theorem 5.4(i), `M` does not have the law of a random Radon measure `𝓜(dx) = Π(x) ν(dx)` with
values in `Sym₊(d)` (whose pairings `⟨Φ, 𝓜⟩ = ∫ Φ : Π dν` are random variables). -/
theorem exists_not_identDistrib_matPairing_of_symPosRadon (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ₀) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα0 : 0 < β ^ 2 * tensorC σS2 σΩ2) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ν : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : ∀ ω', IsSymPosRadon (ν ω') (dens ω'))
    (hνm : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Measurable fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω))
        (fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) P P' := by
  exact _root_.MatrixChaos.exists_not_identDistrib_matPairing_of_symPosRadon
    hd hS hΩ hne hk₀ hX.toOriginal hβ hα0 hα hM.toOriginal
    (fun ω' => isSymPosRadon_original_iff.mpr (hν ω')) hνm
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Theorem 5.4(iii), consequence for the composition chaos: `M^comp` (any `γ > 0`) does not have
the law of a random distribution `μ` with values in the symmetric matrices
(`⟨Φ, μ⟩ = ⟨Φᵗ, μ⟩` for all `Φ`), on any probability space: some pairing `⟨Φ, ·⟩` has different
laws under `M^comp` and `μ`. -/
theorem exists_not_identDistrib_compLimit_of_symm (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hμ : IsRandomDistribution μ)
    (hsym : ∀ ω Φ, matPairing Φ (μ ω) = matPairing (fun i j => Φ j i) (μ ω)) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (μ ω')) P P' := by
  exact _root_.MatrixChaos.exists_not_identDistrib_compLimit_of_symm
    hd hQ hW.toOriginal hγ hφ.toOriginal hM hμ hsym
/-- Theorem 5.4(iii), consequence for the composition chaos, last clause: `M^comp` does not have
the law of a random Radon measure `𝓜(dx) = Π(x) ν(dx)` with values in `Sym₊(d)` (whose pairings
`⟨Φ, 𝓜⟩ = ∫ Φ : Π dν` are random variables). -/
theorem exists_not_identDistrib_compLimit_of_symPosRadon (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : ∀ ω', IsSymPosRadon (ν ω') (dens ω'))
    (hνm : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Measurable fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω))
        (fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) P P' := by
  exact _root_.MatrixChaos.exists_not_identDistrib_compLimit_of_symPosRadon
    hd hQ hW.toOriginal hγ hφ.toOriginal hM
    (fun ω' => isSymPosRadon_original_iff.mpr (hν ω')) hνm
end
section
open scoped NNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- `E'` is a version of the separable ordered chaos which is jointly measurable in
`(ω, t, x)` and continuous in `t` for every `(ω, x)` (the version constructed in the proof of
Proposition 4.3(i), 08:12; pathwise statements in `t` are made for every such version). -/
def IsContJointVersion (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => E' p.2.1 p.1 p.2.2) ∧
    (∀ ω x, Continuous fun t => E' t ω x) ∧ IsJointVersion hX β E'
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- The energy density `𝓟_t(x) := e^{-c(𝖢) β² t} E_t(x)ᵗ E_t(x)` (e.energy), for a version
`E'` of `E`. -/
noncomputable def energyDensity {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((E' t ω x)ᵀ * E' t ω x)
end
section
variable {d : ℕ}
/-- The entrywise integral of a matrix-valued function; with `μ = P` it is the expectation
`E[A]` of a random matrix, with `μ = volume` the integral `∫ A(x) dx`. -/
noncomputable def matrixIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : α → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ a, A a i j ∂μ
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- `∫ f d𝓜_t = ∫ f(x) 𝓟_t(x) dx` (e.energy); `𝓜_t(A)` is the case `f = 1_A`. -/
noncomputable def energyM {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral volume (fun x => f x • energyDensity σS2 σΩ2 β E' t ω x)
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- `(ν, Π)` is the limit `𝓜_∞` of Theorem 4.5(iii) (`01-statements.tex:399`): for every `ω` a Radon measure
with values in `Sym₊(d)`, and almost surely `𝓜_t → 𝓜_∞` vaguely as `t → ∞`, i.e. `∫ f d𝓜_t → ∫ f Π dν` for
every `f ∈ C_c(ℝ^d)`, for every version of `E` which is jointly measurable and continuous in `t`. -/
def IsEnergyLimit (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ ω, IsSymPosRadon (ν ω) (dens ω)) ∧
    ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β E' →
      ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun t : ℝ≥0 => energyM σS2 σΩ2 β E' t f ω) atTop
          (𝓝 (matrixIntegral (ν ω) fun x => f x • dens ω x))
end
section
variable {d : ℕ}
/-- `b(𝖢) := 2 σ_S² / (d + 2)`. -/
noncomputable def tensorB (d : ℕ) (σS2 : ℝ) : ℝ := 2 * σS2 / (d + 2)
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- `a_E := 4 b(𝖢) β² = 8 σ_S² β² / (d + 2)` (e.energy). -/
noncomputable def energyExponent (d : ℕ) (σS2 β : ℝ) : ℝ := 4 * tensorB d σS2 * β ^ 2
/-- `𝓜(A) = ∫_A Π dν` for the measure `𝓜(dx) = Π(x) ν(dx)`. -/
noncomputable def symRadonApply (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral (ν.restrict A) dens
end
section
open scoped NNReal
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
theorem IsEnergyLimit.toOriginal (h : IsEnergyLimit hX β ν dens) :
    _root_.MatrixChaos.IsEnergyLimit hX.toOriginal β ν dens :=
  ⟨fun ω => isSymPosRadon_original_iff.mpr (h.1 ω), h.2⟩
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- Theorem 5.4(iv), (e.cmp.ball): in the setting of Theorem 4.5 with (K2) (and `κ₀ = 1`), if
`a_E < d` there are `0 < c₁ ≤ C₁ < ∞`, depending only on `(d, 𝖢, β, k₀)`, such that for every
`e ∈ S^{d-1}` and `ℓ ∈ (0, 1/2)`, with `B_ℓ := B(0, ℓ)`,
`c₁ ℓ^{2d - a_E} ≤ E[(e · 𝓜_∞(B_ℓ) e)²] ≤ E[tr(𝓜_∞(B_ℓ)²)] ≤ C₁ ℓ^{2d - a_E}`. -/
theorem energyLimit_ball_moment_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (haE : energyExponent d σS2 β < d) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 / 2 →
        Integrable (fun ω =>
          (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2) P ∧
        Integrable (fun ω =>
          (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) P ∧
        c₁ * ℓ ^ (2 * d - energyExponent d σS2 β) ≤
          ∫ ω, (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2 ∂P ∧
        ∫ ω, (e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2 ∂P ≤
          ∫ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace ∂P ∧
        ∫ ω, (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace ∂P ≤
          C₁ * ℓ ^ (2 * d - energyExponent d σS2 β) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h⟩ :=
    _root_.MatrixChaos.energyLimit_ball_moment_bounds hd hS hΩ hβ k₀ haE
  refine ⟨c₁, C₁, hc₁, hC₁, ?_⟩
  intro φ hk₀ Ω _ P _ X hX ν dens hν
  exact h φ hk₀ P X hX.toOriginal ν dens hν.toOriginal
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 5.4(iv), second clause: in the setting of Theorem 4.5 with (K2), if
`d ≤ a_E < 2d`, then `E[(e · 𝓜_∞(B(0, ℓ)) e)²] = ∞` for every `ℓ > 0` and `e ∈ S^{d-1}`. (The third
clause, `𝓜_∞ = 0` if `a_E ≥ 2d`, is `ae_energyLimit_eq_zero`.) -/
theorem lintegral_energyLimit_ball_sq_eq_top (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : (d : ℝ) ≤ energyExponent d σS2 β) (haE' : energyExponent d σS2 β < 2 * d)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫⁻ ω, ENNReal.ofReal
      ((e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2) ∂P = ⊤ := by
  exact _root_.MatrixChaos.lintegral_energyLimit_ball_sq_eq_top
    hd hS hΩ hk₀ hX.toOriginal hβ haE haE' hν.toOriginal he hℓ
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- The kernels recalled before Theorem 5.3 (`01-statements.tex:495–498`): `θ ∈ (-1, 1/(d - 1)]`, `g_* > 0`,
`L > 0`, `K(z) = g_* log_+(L/|z|) + g(z)` for `z ≠ 0` with `g` bounded and continuous, `K` of positive type
(`∬ K(x - y) f(x) f(y) dx dy ≥ 0` for `f ∈ C_c(ℝ^d)`, the notion used at 11:62), and, for `0 < ε < L`, a
kernel `K_ε` with `K_ε(z) = K(z)` for `|z| > ε` and `K_ε(0) = g_*(log(L/ε) + 1)`. -/
structure IsCRVData (θ gstar L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `θ ∈ (-1, 1/(d - 1)]`. -/
  theta_mem : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))
  /-- `g_* > 0`. -/
  gstar_pos : 0 < gstar
  /-- `L > 0`. -/
  L_pos : 0 < L
  /-- `K = g_* log_+(L/|·|) + g` off the origin, `g` bounded and continuous. -/
  exists_g : ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Continuous g ∧ (∃ C, ∀ z, |g z| ≤ C) ∧
    ∀ z, z ≠ 0 → K z = gstar * max (Real.log (L / ‖z‖)) 0 + g z
  /-- `K` is of positive type. -/
  posType : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
    0 ≤ ∫ x, ∫ y, K (x - y) * f x * f y
  /-- `K_ε = K` off the ball `B(0, ε)`. -/
  Keps_eq : ∀ ε ∈ Set.Ioo 0 L, ∀ z, ε < ‖z‖ → Keps ε z = K z
  /-- `K_ε(0) = g_*(log(L/ε) + 1)`. -/
  Keps_zero : ∀ ε ∈ Set.Ioo 0 L, Keps ε 0 = gstar * (Real.log (L / ε) + 1)
/-- The covariance pattern of the fields of [CRV13] (`01-statements.tex:497`): for `i ≤ j` and `k ≤ l`,
`E[X_ij(x) X_kl(y)] = crvCov θ i j k l · K_ε(x - y)`, with `(1 + θ) δ_ik - θ` between diagonal entries,
`(1 + θ)/2` for an entry above the diagonal with itself, and `0` otherwise (the entries above the diagonal are
independent of each other and of the diagonal). -/
noncomputable def crvCov (θ : ℝ) (i j k l : Fin d) : ℝ :=
  if i = j ∧ k = l then (if i = k then 1 else -θ)
  else if i = k ∧ j = l then (1 + θ) / 2 else 0
/-- `X` is a field `X^ε` of [CRV13] (`01-statements.tex:497`): a centred stationary Gaussian field on `ℝ^d`
with values in `Sym(d)` and the covariance `crvCov θ ⊗ K_ε`. -/
structure IsCRVField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (θ : ℝ)
    (Keps : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- `X` is jointly measurable in `(ω, x)` (so that `μ^ε(A)` is a genuine integral); in particular each
  `X(x)` is a random matrix. -/
  measurable : Measurable (Function.uncurry X)
  /-- `X` is a Gaussian field. -/
  gaussian : IsGaussianProcess (fun x ω => X ω x) P
  /-- `X` is centred. -/
  centred : ∀ x i j, ∫ ω, X ω x i j ∂P = 0
  /-- `X` is stationary. -/
  stationary : ∀ z : EuclideanSpace ℝ (Fin d), IdentDistrib (fun ω x => X ω (x + z)) X P P
  /-- Values in `Sym(d)`. -/
  symm : ∀ ω x, (X ω x)ᵀ = X ω x
  /-- The covariance. -/
  cov : ∀ x y i j k l, i ≤ j → k ≤ l →
    ∫ ω, X ω x i j * X ω y k l ∂P = crvCov θ i j k l * Keps (x - y)
/-- `μ^ε(A) := c_ε⁻¹ ∫_A e^{X^ε(x)} dx` with `c_ε := d⁻¹ E[tr e^{X^ε(0)}]` (`01-statements.tex:500`). -/
noncomputable def crvMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((d : ℝ)⁻¹ * ∫ ω', (NormedSpace.exp (X ω' 0)).trace ∂P)⁻¹ •
    matrixIntegral (volume.restrict A) fun x => NormedSpace.exp (X ω x)
end
section
open Asymptotics
open scoped NNReal ENNReal
namespace External
universe u
/-- [CRV13, Theorem 1 and §3.3] (Chevillard, Rhodes and Vargas), second-moment part, with CRV13's matrix size
`N` equal to the dimension `d`; this is Theorem 5.3 of *Matrix multiplicative chaos*, with the remark after it
(`01-statements.tex:508`, "each `E[tr(μ^ε(A)²)]` depends only on the covariance of `X^ε`"): for `d ≥ 2` and
data `(θ, g_*, L, K, K_ε)` as in `IsCRVData` with `g_* < d`, there is `m₂ = m₂^CRV : Set ℝ^d → ℝ≥0`, chosen
before the probability space and the fields, such that
* for every bounded Borel `A` and all fields `X^ε`, `0 < ε < L`, as in `IsCRVField` on any
  probability space, `E[tr(μ^ε(A)²)] → m₂(A)` as `ε → 0⁺` (second moments in `[0, ∞]`; the limit
  is finite);
* there is `C ∈ (0, ∞)` with `m₂(B(0, ℓ)) ~ C ℓ^{2d - g_*} (g_* log(1/ℓ))^{-(d - 1)/2}` as `ℓ → 0⁺`.

The `L²(P)` convergence of `μ^ε(A)` asserted in [CRV13, Theorem 1] is not included (`01-statements.tex:508`). -/
def CRV13Thm1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (θ gstar L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
      (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCRVData θ gstar L K Keps → gstar < d →
      ∃ m₂ : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0,
        (∀ A : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded A → MeasurableSet A →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (Xε : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
            (∀ ε ∈ Set.Ioo 0 L, IsCRVField P (Xε ε) θ (Keps ε)) →
            Tendsto (fun ε => ∫⁻ ω, ENNReal.ofReal ((crvMass P (Xε ε) A ω ^ 2).trace) ∂P)
              (𝓝[>] 0) (𝓝 (m₂ A))) ∧
        ∃ C : ℝ, 0 < C ∧
          (fun ℓ : ℝ => (m₂ (Metric.ball 0 ℓ) : ℝ)) ~[𝓝[>] 0]
            fun ℓ => C * ℓ ^ (2 * (d : ℝ) - gstar) *
              (gstar * Real.log (1 / ℓ)) ^ (-((d : ℝ) - 1) / 2)
end External
end
section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
  {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {Kcutoff : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
theorem isCRVData_original_iff :
    _root_.MatrixChaos.IsCRVData θ gstar L K Keps ↔ IsCRVData θ gstar L K Keps :=
  ⟨fun h => ⟨h.theta_mem, h.gstar_pos, h.L_pos, h.exists_g, h.posType, h.Keps_eq, h.Keps_zero⟩,
    fun h => ⟨h.theta_mem, h.gstar_pos, h.L_pos, h.exists_g, h.posType, h.Keps_eq, h.Keps_zero⟩⟩
theorem isCRVField_original_iff :
    _root_.MatrixChaos.IsCRVField P X θ Kcutoff ↔ IsCRVField P X θ Kcutoff :=
  ⟨fun h => ⟨h.measurable, h.gaussian, h.centred, h.stationary, h.symm, h.cov⟩,
    fun h => ⟨h.measurable, h.gaussian, h.centred, h.stationary, h.symm, h.cov⟩⟩
universe v
theorem crv13Thm1_toOriginal (h : External.CRV13Thm1.{v}) : _root_.MatrixChaos.External.CRV13Thm1.{v} := by
  unfold External.CRV13Thm1 _root_.MatrixChaos.External.CRV13Thm1 at *
  simpa only [isCRVData_original_iff, isCRVField_original_iff] using! h
end
section
open scoped NNReal ENNReal
universe v
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 5.4(iv), conditional on [CRV13, Theorem 1] (Theorem 5.3), provided as the first hypothesis
`External.CRV13Thm1`. -/
theorem lintegral_trace_energyLimit_sq_ne_crv_of_crv13 (h : External.CRV13Thm1.{v})
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hcrv : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Xε : ℝ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        (∀ ε ∈ Set.Ioo 0 L, IsCRVField P' (Xε ε) θ (Keps ε)) → ∀ m : ℝ≥0,
        Tendsto (fun ε => ∫⁻ ω', ENNReal.ofReal
            ((crvMass P' (Xε ε) (Metric.ball 0 ℓ) ω' ^ 2).trace) ∂P') (𝓝[>] 0) (𝓝 m) →
        ∫⁻ ω, ENNReal.ofReal
          ((symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) ^ 2).trace) ∂P ≠ m := by
  have hh := _root_.MatrixChaos.lintegral_trace_energyLimit_sq_ne_crv_of_crv13 (crv13Thm1_toOriginal h)
    hd hS hΩ hk₀ hX.toOriginal hβ hν.toOriginal (isCRVData_original_iff.mpr hcrv) hg
  simpa only [isCRVField_original_iff] using! hh
/-- Theorem 5.4(iv), conditional on [CRV13, Theorem 1] (Theorem 5.3), provided as the first hypothesis
`External.CRV13Thm1`. -/
theorem not_identDistrib_crv_energyLimit_of_crv13 (h : External.CRV13Thm1.{v})
    (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hcrv : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) :
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ),
      ∀ {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (Xε : ℝ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        (∀ ε ∈ Set.Ioo 0 L, IsCRVField P' (Xε ε) θ (Keps ε)) →
      ∀ μ : Ω' → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P' (fun ε => crvMass P' (Xε ε) (Metric.ball 0 ℓ)) (𝓝[>] 0) μ →
        ¬ IdentDistrib μ (fun ω => symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ)) P' P := by
  have hh := _root_.MatrixChaos.not_identDistrib_crv_energyLimit_of_crv13 (crv13Thm1_toOriginal h)
    hd hS hΩ hk₀ hX.toOriginal hβ hν.toOriginal (isCRVData_original_iff.mpr hcrv) hg
  simpa only [isCRVField_original_iff] using! hh
end
section
open scoped NNReal
variable {d : ℕ}
/-- Non-vacuity of Definition 4.2 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every kernel which
satisfies (K2) with `κ₀ = 1` (hence (K1) with `κ₀ = 1`), a noise as in Definition 4.2 exists. -/
theorem exists_isSepNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSepNoise P X σS2 σΩ2 k₀ :=  by
  obtain ⟨Ω, mΩ, P, X, hP, hX⟩ := _root_.MatrixChaos.exists_isSepNoise hd hS hΩ hk₀
  exact ⟨Ω, mΩ, P, X, hP, ⟨hX.measurable, hX.gaussian, hX.centred, hX.continuous, hX.traceless, hX.cov⟩⟩
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.5(iii): under (K2) (with `κ₀ = 1`), `σ_S² > 0` and `β ≠ 0`, almost surely `𝓜_t`
converges vaguely as `t → ∞` to a Radon measure `𝓜_∞` with values in `Sym₊(d)`. -/
theorem exists_isEnergyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0) :
    ∃ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
      (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsEnergyLimit hX β ν dens :=  by
  obtain ⟨ν, dens, h⟩ := _root_.MatrixChaos.exists_isEnergyLimit hd hS hΩ hk₀ hX.toOriginal hβ
  exact ⟨ν, dens, ⟨fun ω => isSymPosRadon_original_iff.mp (h.1 ω), h.2⟩⟩
end
section
open scoped NNReal
variable {d : ℕ}
/-- Non-vacuity of Assumption 3.1 (not a statement of the paper; it is
`exists_isotropic_divFree_gaussianField` read through `IsIsotropicDivFreeCov`). -/
theorem exists_isIsotropicDivFreeCov (hd : 2 ≤ d) :
    ∃ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q :=  by
  exact _root_.MatrixChaos.exists_isIsotropicDivFreeCov hd
variable {d : ℕ}
/-- Non-vacuity of Definition 3.2 (not a statement of the paper): for `Q` as in Assumption 3.1 a noise `W` as
in Definition 3.2 exists. -/
theorem exists_isCompNoise (hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ IsCompNoise P W Q :=  by
  obtain ⟨Ω, mΩ, P, W, hP, hW⟩ := _root_.MatrixChaos.exists_isCompNoise hd hQ
  exact ⟨Ω, mΩ, P, W, hP, ⟨hW.measurable, hW.gaussian, hW.centred, hW.continuous, hW.smooth, hW.cov⟩⟩
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Proposition 3.3(i), second assertion, first part: the solution has a version which is a flow
of `C¹` diffeomorphisms of `ℝ^d` (continuous in `(s, t, x)` with its Jacobian). This is also the
non-vacuity of `IsCompFlow`. -/
theorem exists_isCompFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    ∃ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsCompFlow P W g φ :=  by
  obtain ⟨φ, hφ⟩ := _root_.MatrixChaos.exists_isCompFlow hd hQ hW.toOriginal hg
  exact ⟨φ, ⟨hφ.measurable, hφ.tendsto_euler, hφ.diffeo, hφ.continuous, hφ.continuous_jacobian⟩⟩
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Proposition 3.4(ii), first sentence: there is a random distribution `M^comp` such that
`⟨Φ, M^comp_t⟩ → ⟨Φ, M^comp⟩` in `L²(P)` as `t → ∞`, for every `Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d})`. -/
theorem exists_isCompLimit (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q)
    {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P φ M :=  by
  exact _root_.MatrixChaos.exists_isCompLimit hd hQ hW.toOriginal hγ hφ.toOriginal
end
section
open scoped NNReal ENNReal
variable {d : ℕ}
/-- Non-vacuity of the [CRV13] setting (not a statement of the paper): for `0 < g_* < d` there are data as in
`IsCRVData` (with `θ = 1/(d - 1)`) and, on one probability space, fields `X^ε`, `0 < ε < L`, as in
`IsCRVField`. -/
theorem exists_isCRVField (hd : 2 ≤ d) {gstar : ℝ} (hg : 0 < gstar) (hg' : gstar < d) :
    ∃ (L : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCRVData (1 / ((d : ℝ) - 1)) gstar L K Keps ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsProbabilityMeasure P ∧
          ∀ ε ∈ Set.Ioo 0 L, IsCRVField P (X ε) (1 / ((d : ℝ) - 1)) (Keps ε) :=  by
  obtain ⟨L, K, Keps, hData, Ω, mΩ, P, X, hP, hX⟩ :=
    _root_.MatrixChaos.exists_isCRVField hd hg hg'
  exact ⟨L, K, Keps, isCRVData_original_iff.mp hData, Ω, mΩ, P, X, hP,
    fun ε hε => isCRVField_original_iff.mp (hX ε hε)⟩
end
end MatrixChaosChallenge.MatrixChaos
end
