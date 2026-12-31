module
public import MatrixChaos.Frozen.exists_isSepNoise
public import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
public import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
public import MatrixChaos.Frozen.ae_energyLimit_eq_zero
public import MatrixChaos.Frozen.ae_eq_of_isEnergyLimit
public import MatrixChaos.Frozen.ae_eq_of_isSepChaosLimit
public import MatrixChaos.Frozen.ae_exists_matPairing_ne_zero_of_isSepChaosLimit
public import MatrixChaos.Frozen.ae_iSup_matPairing_eq_top_of_isSepChaosLimit
public import MatrixChaos.Frozen.ae_mutuallySingular_energyLimit
public import MatrixChaos.Frozen.ae_rank_energyLimit_eq_one
public import MatrixChaos.Frozen.energy_pair_bounds
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_sepChaos
public import MatrixChaos.Frozen.exists_isBrownianReal_energyDensity
public import MatrixChaos.Frozen.exists_isEnergyLimit
public import MatrixChaos.Frozen.exists_isSepChaosLimit
public import MatrixChaos.Frozen.martingale_energyM
public import MatrixChaos.Frozen.tendstoInL2_energyM_iff
public import MatrixChaos.Frozen.tendsto_energyM_energyLimit
public import MatrixChaos.Frozen.tendsto_integral_frobNorm_sepM_sq_atTop
public import MatrixChaos.Frozen.tendsto_sepM
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
/-! # Comparator Solution for MC-SEP-A -/
@[expose] public section
namespace MatrixChaosChallenge
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- `K_t(x, y) := ∫_0^t k₀(e^s (x - y)) ds` for `t ≥ 0` (Definition 4.1, `01-statements.tex:328`). -/
noncomputable def kernelK (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..t, k₀ (Real.exp s • (x - y))
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
/-- The noise of Definition 4.2 (`01-statements.tex:332`): `(X_t(x))_{t ≥ 0, x ∈ ℝ^d}` is a centred
Gaussian field with values in `sl(d)`, continuous in `t`, with
`E[(X_t(x))_ij (X_{t'}(y))_kl] = 𝖢_ijkl K_{t ∧ t'}(x, y)`, `𝖢 = 𝖢(σ_S², σ_Ω²)`. The values are
random variables (measurable); continuity in `t` and `tr X_t(x) = 0` hold for every `ω`. -/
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
namespace Bridge
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- A noise in the sense of the definitions copied above is a noise in the sense of the library. -/
theorem sepNoise (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    _root_.MatrixChaos.IsSepNoise P X σS2 σΩ2 k₀ :=
  ⟨hX.measurable, hX.gaussian, hX.centred, hX.continuous, hX.traceless, hX.cov⟩
end Bridge
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Well-definedness of the separable ordered chaos (Remark 5.6): for each `x` and `t`, the Euler
products of `β X_·(x)` over the dyadic partitions of `[0, t]` converge in `L²(P)`, and the limit is
unique modulo `P`-null sets. -/
theorem existsUnique_tendstoInL2_sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct (fun s ω => X s ω x) β t (2 ^ n)) atTop L := by
  exact _root_.MatrixChaos.existsUnique_tendstoInL2_sepChaos (Bridge.sepNoise hX) β t x
/-- The separable ordered chaos `E_t(x)` (Definition 4.2, (e.sep)) with coupling `β`: the `L²(P)`
limit of the dyadic Euler products of `β X_·(x)` on `[0, t]`, chosen from
`existsUnique_tendstoInL2_sepChaos`. -/
noncomputable def sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_tendstoInL2_sepChaos hX β t x).exists.choose
/-- `E'` is a version of the separable ordered chaos which is jointly measurable in `(ω, x)`
for each `t`: `E'_t(x) = E_t(x)` almost surely for all `t, x`. -/
def IsJointVersion (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ t, Measurable (Function.uncurry (E' t))) ∧
    ∀ t x, (fun ω => E' t ω x) =ᵐ[P] sepChaos hX β t x
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- The pairing `⟨Φ, M⟩ := ∑_ij (M Φ_ij)_ij` of a matrix test function with a matrix-valued
distribution (`01-statements.tex:12`). -/
noncomputable def matPairing
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (M : Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : ℝ :=
  ∑ i, ∑ j, M (Φ i j) i j
/-- A random distribution (`01-statements.tex:12`): a map `M` from the probability space to
`𝒟'(ℝ^d; ℝ^{d×d})` such that every `⟨Φ, M⟩` is a random variable. -/
def IsRandomDistribution {Ω : Type*} [MeasurableSpace Ω]
    (M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) : Prop :=
  ∀ Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
    Measurable fun ω => matPairing Φ (M ω)
/-- The Frobenius pairing `M : N := tr(Mᵗ N)` (`01-statements.tex:10`). -/
noncomputable def frob (M N : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Mᵀ * N).trace
end MatrixChaos
end
section
open MeasureTheory
open scoped ENNReal
namespace MatrixChaos
variable {d : ℕ}
/-- The pairing `⟨Φ, g⟩ := ∫ Φ(x) : g(x) dx` of a matrix field with a matrix function
(`01-statements.tex:12`; `M : N = tr(Mᵗ N)`). -/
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
/-- The `H^{-s}` norm (`01-statements.tex:12`) of the matrix-valued distribution `u` whose pairing
with the matrix test functions is `L Φ = ⟨Φ, u⟩`, in dual form:
`‖u‖_{H^{-s}} = sup {|⟨Φ, u⟩| : Φ ∈ C_c^∞(ℝ^d; ℝ^{d×d}), ‖Φ‖_{H^s} ≤ 1}`, which is `⊤` if
`u ∉ H^{-s}`. -/
noncomputable def sobolevNegNorm (s : ℝ)
    (L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) : ℝ≥0∞ :=
  ⨆ (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (_ : sobolevNormSq s Φ ≤ 1), ‖L Φ‖ₑ
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- `c(𝖢) := σ_S² + σ_Ω²`. -/
def tensorC (σS2 σΩ2 : ℝ) : ℝ := σS2 + σΩ2
end MatrixChaos
end
section
open MeasureTheory
open scoped ENNReal
namespace MatrixChaos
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- `M` is the random distribution of Theorem 4.4(i) (`01-statements.tex:371`): a random
distribution such that `E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` as `t → ∞` for every `χ ∈ C_c^∞(ℝ^d)` and
every `s > α_β / 2`, where `M_t` has the density `E'_t` for any jointly measurable version `E'`. The
pairing of `χ M_t - χ M` with `Φ` is `⟨χ Φ, M_t⟩ - ⟨χ Φ, M⟩`. -/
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
end MatrixChaos
end
section
open MeasureTheory
namespace MatrixChaos
variable {d : ℕ}
/-- `k₀` is positive definite: for all points `x_1, …, x_n` the matrix `(k₀(x_i - x_j))_ij` is
positive semidefinite (in particular symmetric, so `k₀` is even). -/
def IsPosDefKernel (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    (Matrix.of fun i j => k₀ (x i - x j)).PosSemidef
/-- Condition (K1) (`01-statements.tex:327`): `k₀` is continuous, bounded and positive definite,
`κ₀ := k₀(0) > 0`, and there are `η, α, C₀, C₁ ∈ (0, ∞)` with `|κ₀ - k₀(z)| ≤ C₀ |z|^η` for
`|z| ≤ 1` and `|k₀(z)| ≤ C₁ (1 + |z|)^{-α}` for all `z`. -/
def SatisfiesK1 (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous k₀ ∧ (∃ C, ∀ z, |k₀ z| ≤ C) ∧ IsPosDefKernel k₀ ∧ 0 < k₀ 0 ∧
    ∃ η α C₀ C₁ : ℝ, 0 < η ∧ 0 < α ∧ 0 < C₀ ∧ 0 < C₁ ∧
      (∀ z, ‖z‖ ≤ 1 → |k₀ 0 - k₀ z| ≤ C₀ * ‖z‖ ^ η) ∧
      ∀ z, |k₀ z| ≤ C₁ * (1 + ‖z‖) ^ (-α)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.4(i), second sentence: if `α_β < d`, there is a random distribution `M` such that
`E[‖χ M_t - χ M‖²_{H^{-s}}] → 0` for every `χ ∈ C_c^∞(ℝ^d)` and every `s > α_β / 2`. -/
theorem exists_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hα : β ^ 2 * tensorC σS2 σΩ2 < d) :
    ∃ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M := by
  exact _root_.MatrixChaos.exists_isSepChaosLimit hd hS hΩ hne hk₀ hk₀1 (Bridge.sepNoise hX) hα
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- The entrywise integral of a matrix-valued function; with `μ = P` it is the expectation
`E[A]` of a random matrix, with `μ = volume` the integral `∫ A(x) dx`. -/
noncomputable def matrixIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : α → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => ∫ a, A a i j ∂μ
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- `M_t(f) := ∫ f(x) E_t(x) dx` (Definition 4.2, `01-statements.tex:341`), formed from a version
`E'`. -/
noncomputable def sepM (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral volume (fun x => f x • E' t ω x)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.4(i), first sentence: if `α_β < d`, then for every bounded Borel function `f` with
bounded support, `M_t(f)` converges in `L²(P)` and almost surely as `t → ∞` to a limit `M(f)`
with `E[M(f)] = (∫ f) Id`. The limit does not depend on the version: `L²` convergence holds for
every jointly measurable version, almost sure convergence for every version which is moreover
continuous in `t`. -/
theorem tendsto_sepM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
      (∀ E', IsJointVersion hX β E' → TendstoInL2 P (fun t : ℝ≥0 => sepM E' t f) atTop L) ∧
      (∀ E', IsContJointVersion hX β E' →
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => sepM E' t f ω) atTop (𝓝 (L ω))) ∧
      matrixIntegral P L = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  exact _root_.MatrixChaos.tendsto_sepM hd hS hΩ hne hk₀ hk₀1 (Bridge.sepNoise hX) hα hfm hfb hfs
/-- Well-definedness of "the limit `M`" of Theorem 4.4 (not a statement of the paper): two random
distributions with the property of Theorem 4.4(i) agree almost surely. -/
theorem ae_eq_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {M M' : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) (hM' : IsSepChaosLimit hX β M') :
    ∀ᵐ ω ∂P, M ω = M' ω := by
  exact _root_.MatrixChaos.ae_eq_of_isSepChaosLimit hd hS hΩ hne hk₀ hk₀1 (Bridge.sepNoise hX) hM hM'
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- The Frobenius norm `|M|_F := (M : M)^{1/2}` (`01-statements.tex:10`). -/
noncomputable def frobNorm (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frob M M)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.4(ii): if `k₀ ≥ 0` and `α_β ≥ d`, then `E[|M_t(f)|_F²] → ∞` as `t → ∞` for every
bounded Borel function `f` with bounded support which is not almost everywhere zero. -/
theorem tendsto_integral_frobNorm_sepM_sq_atTop (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀0 : ∀ z, 0 ≤ k₀ z) {β : ℝ}
    (hα : (d : ℝ) ≤ β ^ 2 * tensorC σS2 σΩ2)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ¬ f =ᵐ[volume] 0) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, frobNorm (sepM E' t f ω) ^ 2 ∂P) atTop atTop := by
  exact _root_.MatrixChaos.tendsto_integral_frobNorm_sepM_sq_atTop hd hS hΩ hne hk₀ hk₀1
    (Bridge.sepNoise hX) hk₀0 hα hE' hfm hfb hfs hf0
end MatrixChaos
end
section
open MeasureTheory
namespace MatrixChaos
variable {d : ℕ}
/-- Condition (K2) (`01-statements.tex:327`), with its data `κ₀` and `φ` explicit: `k₀ = κ₀ φ * φ̃`,
where `κ₀ > 0`, `φ̃(z) := φ(-z)` and `φ ∈ C_c^∞(ℝ^d)` is nonnegative, supported in `B(0, 1/2)`, with
`‖φ‖_{L²} = 1`. The convolution is written out: `(φ * φ̃)(z) = ∫ φ(y) φ(y - z) dy`. -/
def SatisfiesK2 (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < κ₀ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
    tsupport φ ⊆ Metric.ball 0 (1 / 2) ∧ ∫ z, φ z ^ 2 = 1 ∧
    ∀ z, k₀ z = κ₀ * ∫ y, φ y * φ (y - z)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.4(iii), (e.sep.radon): assume (K2) (with `κ₀ = 1`), `β ≠ 0` and `α_β < d`. Almost
surely, for every nonempty open set `U` there is a compact `K ⊆ U` with
`sup {|⟨Ψ, M⟩| : Ψ ∈ C_c^∞(U; ℝ^{d×d}), supp Ψ ⊆ K, sup_x |Ψ(x)|_F ≤ 1} = ∞`: `M` is a Radon
measure with values in the matrices on no nonempty open set. -/
theorem ae_iSup_matPairing_eq_top_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) :
    ∀ᵐ ω ∂P, ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      ∃ K, K ⊆ U ∧ IsCompact K ∧
        (⨆ (Ψ : Fin d → Fin d →
            TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
          (_ : (∀ i j, tsupport (Ψ i j) ⊆ K) ∧ ∀ x, frobNorm (testMatrix Ψ x) ≤ 1),
          ‖matPairing Ψ (M ω)‖ₑ) = ⊤ := by
  exact _root_.MatrixChaos.ae_iSup_matPairing_eq_top_of_isSepChaosLimit hd hS hΩ hne hk₀
    (Bridge.sepNoise hX) hβ hα hM
/-- Theorem 4.4(iii), last sentence: in the setting of Theorem 4.4(iii), almost surely `M` does
not vanish on any nonempty open set `U`: some `Ψ ∈ C_c^∞(U; ℝ^{d×d})` has `⟨Ψ, M⟩ ≠ 0`. -/
theorem ae_exists_matPairing_ne_zero_of_isSepChaosLimit (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsSepChaosLimit hX β M) :
    ∀ᵐ ω ∂P, ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
      ∃ Ψ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        (∀ i j, tsupport (Ψ i j) ⊆ U) ∧ matPairing Ψ (M ω) ≠ 0 := by
  exact _root_.MatrixChaos.ae_exists_matPairing_ne_zero_of_isSepChaosLimit hd hS hΩ hne hk₀
    (Bridge.sepNoise hX) hβ hα hM
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The filtration `σ(Y_s : s ≤ t)` of a process, augmented by the `P`-null sets of `mΩ` (the
convention used throughout). -/
def augmentedFiltration (P : Measure Ω) {β : Type*} [MeasurableSpace β] (Y : ℝ≥0 → Ω → β)
    (hY : ∀ t, Measurable (Y t)) : Filtration ℝ≥0 mΩ where
  seq t := (⨆ s ≤ t, MeasurableSpace.comap (Y s) inferInstance) ⊔
    MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0}
  mono' _ _ hst := (fun {a b : ℝ≥0} (hab : a ≤ b) =>
    sup_le_sup_right
      (iSup₂_mono' (f := fun s (_ : s ≤ a) => MeasurableSpace.comap (Y s) inferInstance)
        (g := fun s (_ : s ≤ b) => MeasurableSpace.comap (Y s) inferInstance)
        (fun s hs => ⟨s, hs.trans hab, le_rfl⟩))
      (MeasurableSpace.generateFrom {s | MeasurableSet s ∧ P s = 0})) hst
  le' _ := sup_le (iSup₂_le fun s _ => (hY s).comap_le)
    (MeasurableSpace.generateFrom_le fun _ hs => hs.1)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
/-- The energy density `𝓟_t(x) := e^{-c(𝖢) β² t} E_t(x)ᵗ E_t(x)` (e.energy), for a version
`E'` of `E`. -/
noncomputable def energyDensity {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((E' t ω x)ᵀ * E' t ω x)
/-- `∫ f d𝓜_t = ∫ f(x) 𝓟_t(x) dx` (e.energy); `𝓜_t(A)` is the case `f = 1_A`. -/
noncomputable def energyM {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral volume (fun x => f x • energyDensity σS2 σΩ2 β E' t ω x)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.5(i), first sentence: for `σ_S² > 0`, `β ≠ 0` and every bounded Borel function
`f ≥ 0` with bounded support, `(∫ f d𝓜_t)_{t ≥ 0}` is a martingale (entrywise, for `(𝓕_t)`
augmented by the null sets) with values in `Sym₊(d)` and mean `(∫ f) Id`; for every jointly
measurable version `E'`. -/
theorem martingale_energyM (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hβ : β ≠ 0) {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ∀ x, 0 ≤ f x) :
    (∀ i j, Martingale (fun t ω => energyM σS2 σΩ2 β E' t f ω i j)
      (augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)) P) ∧
    (∀ t, ∀ᵐ ω ∂P, (energyM σS2 σΩ2 β E' t f ω).PosSemidef) ∧
    ∀ t, matrixIntegral P (energyM σS2 σΩ2 β E' t f) =
      (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  exact _root_.MatrixChaos.martingale_energyM hd hS hΩ hk₀ hk₀1 (Bridge.sepNoise hX) hβ hE' hfm hfb hfs
    hf0
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- `Y` is a version of the family of classes `H` which is continuous in `t` for every `ω`:
each `Y_t` is measurable and `Y_t = H_t` almost surely. -/
def IsContinuousVersion (P : Measure Ω) (Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (H : ℝ≥0 → Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t => Y t ω) ∧ ∀ t, Y t =ᵐ[P] H t
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- `b(𝖢) := 2 σ_S² / (d + 2)`. -/
noncomputable def tensorB (d : ℕ) (σS2 : ℝ) : ℝ := 2 * σS2 / (d + 2)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.5(i), second sentence: for `x ∈ ℝ^d` and `e ∈ S^{d-1}` there is a standard Brownian
motion `B` with `e · 𝓟_t(x) e = exp(2 β b(𝖢)^{1/2} B_t - 2 b(𝖢) β² t)` for all `t ≥ 0`, almost
surely; for every continuous version `Y` of `(E_t(x))_t`. -/
theorem exists_isBrownianReal_energyDensity (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin d)) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y fun t => sepChaos hX β t x) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        e ⬝ᵥ ((Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω)) *ᵥ e) =
          Real.exp (2 * β * Real.sqrt (tensorB d σS2) * B t ω -
            2 * tensorB d σS2 * β ^ 2 * t) := by
  exact _root_.MatrixChaos.exists_isBrownianReal_energyDensity hd hS hΩ hk₀ hk₀1 (Bridge.sepNoise hX) hβ
    x he hY
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
/-- `a_E := 4 b(𝖢) β² = 8 σ_S² β² / (d + 2)` (e.energy). -/
noncomputable def energyExponent (d : ℕ) (σS2 β : ℝ) : ℝ := 4 * tensorB d σS2 * β ^ 2
/-- Theorem 4.5(ii), (e.energy.pair): under (K2) (with `κ₀ = 1`), `σ_S² > 0` and `β ≠ 0`, there
is `c₋ > 0`, depending only on `(d, 𝖢, β, k₀)`, such that for every integer `n ≥ 0`, every
`e ∈ S^{d-1}` and all `x, y` with `0 < |x - y| < 1`, with `j := n ∧ ⌈log(1/|x - y|)⌉`,
`c₋ e^{a_E j} ≤ E[(e · 𝓟_n(x) e)(e · 𝓟_n(y) e)] ≤ e^{a_E j}`. -/
theorem energy_pair_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) {β : ℝ}
    (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (n : ℕ) (e : Fin d → ℝ), e ⬝ᵥ e = 1 →
      ∀ x y : EuclideanSpace ℝ (Fin d), 0 < ‖x - y‖ → ‖x - y‖ < 1 →
        Integrable (fun ω =>
          (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e))) P ∧
        c * Real.exp (energyExponent d σS2 β * (min n ⌈Real.log (1 / ‖x - y‖)⌉₊ : ℕ)) ≤
          ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P ∧
        ∫ ω, (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω x *ᵥ e)) *
            (e ⬝ᵥ (energyDensity σS2 σΩ2 β (fun t ω z => sepChaos hX β t z ω) n ω y *ᵥ e)) ∂P ≤
          Real.exp (energyExponent d σS2 β * (min n ⌈Real.log (1 / ‖x - y‖)⌉₊ : ℕ)) := by
  obtain ⟨c, hc, h⟩ := _root_.MatrixChaos.energy_pair_bounds hd hS hΩ hβ k₀
  refine ⟨c, hc, ?_⟩
  intro φ hk₀ Ω _ P _ X hX n e he x y hxy hxy'
  exact h φ hk₀ P X (Bridge.sepNoise hX) n e he x y hxy hxy'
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- `(ν, Π)` is the limit `𝓜_∞` of Theorem 4.5(iii) (`01-statements.tex:399`): for every `ω` a Radon
measure with values in `Sym₊(d)`, and almost surely `𝓜_t → 𝓜_∞` vaguely as `t → ∞`, i.e.
`∫ f d𝓜_t → ∫ f Π dν` for every `f ∈ C_c(ℝ^d)`, for every version of `E` which is jointly measurable
and continuous in `t`. -/
def IsEnergyLimit (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ ω, IsSymPosRadon (ν ω) (dens ω)) ∧
    ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β E' →
      ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun t : ℝ≥0 => energyM σS2 σΩ2 β E' t f ω) atTop
          (𝓝 (matrixIntegral (ν ω) fun x => f x • dens ω x))
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
namespace Bridge
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- The two energy-limit predicates use the same test integrals and Radon fields. -/
theorem energyLimit_iff (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsEnergyLimit hX β ν dens ↔ _root_.MatrixChaos.IsEnergyLimit (sepNoise hX) β ν dens := by
  constructor
  · intro h
    exact ⟨fun ω => ⟨(h.1 ω).locallyFinite, (h.1 ω).measurable,
      (h.1 ω).posSemidef, (h.1 ω).trace_eq_one⟩, h.2⟩
  · intro h
    exact ⟨fun ω => ⟨(h.1 ω).locallyFinite, (h.1 ω).measurable,
      (h.1 ω).posSemidef, (h.1 ω).trace_eq_one⟩, h.2⟩
end Bridge
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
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
      IsEnergyLimit hX β ν dens := by
  obtain ⟨ν, dens, h⟩ := _root_.MatrixChaos.exists_isEnergyLimit hd hS hΩ hk₀ (Bridge.sepNoise hX) hβ
  exact ⟨ν, dens, (Bridge.energyLimit_iff hX β ν dens).2 h⟩
/-- Well-definedness of "the limit `𝓜_∞`" (not a statement of the paper): two limits as in Theorem
4.5(iii) agree almost surely, as measures with values in `Sym₊(d)`. -/
theorem ae_eq_of_isEnergyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    {ν ν' : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens dens' : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsEnergyLimit hX β ν dens) (h' : IsEnergyLimit hX β ν' dens') :
    ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      matrixIntegral (ν ω) (fun x => f x • dens ω x) =
        matrixIntegral (ν' ω) (fun x => f x • dens' ω x) := by
  exact _root_.MatrixChaos.ae_eq_of_isEnergyLimit hd hS hΩ hk₀ hk₀1 (Bridge.sepNoise hX)
    ((Bridge.energyLimit_iff hX β ν dens).1 h) ((Bridge.energyLimit_iff hX β ν' dens').1 h')
/-- Theorem 4.5(iv): under (K2), `σ_S² > 0` and `β ≠ 0`, for a bounded Borel set `A` with
`|A| > 0`, `𝓜_t(A)` converges in `L²(P)` as `t → ∞` if and only if `a_E < d` (for every jointly
measurable version). -/
theorem tendstoInL2_energyM_iff (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hA0 : 0 < volume A) :
    (∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun t : ℝ≥0 => energyM σS2 σΩ2 β E' t (A.indicator 1)) atTop L) ↔
      energyExponent d σS2 β < d := by
  exact _root_.MatrixChaos.tendstoInL2_energyM_iff hd hS hΩ hk₀ (Bridge.sepNoise hX) hβ hE' hAm hAb hA0
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
/-- `𝓜(A) = ∫_A Π dν` for the measure `𝓜(dx) = Π(x) ν(dx)`. -/
noncomputable def symRadonApply (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  matrixIntegral (ν.restrict A) dens
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.5(v), first sentence: under (K2), `σ_S² > 0`, `β ≠ 0` and `a_E < 2d`, there is
`q > 1` such that for every bounded Borel set `A`, `𝓜_t(A) → 𝓜_∞(A)` in `L^q(P)` as `t → ∞` and
almost surely as `t → ∞` along the integers; in particular `E[𝓜_∞(A)] = |A| Id`. -/
theorem tendsto_energyM_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : energyExponent d σS2 β < 2 * d) :
    ∃ q : ℝ, 1 < q ∧ ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Bornology.IsBounded A →
      ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
        (∀ i j, MemLp (fun ω => symRadonApply (ν ω) (dens ω) A i j) (ENNReal.ofReal q) P) ∧
        (∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
          IsJointVersion hX β E' →
          (∀ i j, Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω =>
              energyM σS2 σΩ2 β E' t (A.indicator 1) ω i j - symRadonApply (ν ω) (dens ω) A i j)
              (ENNReal.ofReal q) P) atTop (𝓝 0)) ∧
          ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => energyM σS2 σΩ2 β E' n (A.indicator 1) ω) atTop
            (𝓝 (symRadonApply (ν ω) (dens ω) A))) ∧
        matrixIntegral P (fun ω => symRadonApply (ν ω) (dens ω) A) =
          (volume A).toReal • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨q, hq, h⟩ :=
    _root_.MatrixChaos.tendsto_energyM_energyLimit hd hS hΩ hk₀ (Bridge.sepNoise hX) hβ haE
  refine ⟨q, hq, ?_⟩
  intro A hAm hAb ν dens hν
  exact h A hAm hAb ν dens ((Bridge.energyLimit_iff hX β ν dens).1 hν)
/-- Theorem 4.5(v), second sentence: under (K2), `σ_S² > 0`, `β ≠ 0` and `a_E < 2d`, almost
surely `𝓜_∞` is singular with respect to the Lebesgue measure (equivalently, so is its trace). -/
theorem ae_mutuallySingular_energyLimit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : energyExponent d σS2 β < 2 * d) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ν ω ⟂ₘ volume := by
  exact _root_.MatrixChaos.ae_mutuallySingular_energyLimit hd hS hΩ hk₀ (Bridge.sepNoise hX) hβ haE
    ((Bridge.energyLimit_iff hX β ν dens).1 hν)
/-- Theorem 4.5(v), last sentence (and the last clause of Theorem 5.4(iv)): under (K2),
`σ_S² > 0`, `β ≠ 0` and `a_E ≥ 2d`, `𝓜_∞ = 0` almost surely. -/
theorem ae_energyLimit_eq_zero (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : 2 * (d : ℝ) ≤ energyExponent d σS2 β) {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ν ω = 0 := by
  exact _root_.MatrixChaos.ae_energyLimit_eq_zero hd hS hΩ hk₀ (Bridge.sepNoise hX) hβ haE
    ((Bridge.energyLimit_iff hX β ν dens).1 hν)
/-- Theorem 4.5(vi): under (K2), `σ_S² > 0` and `β ≠ 0`, almost surely the density of `𝓜_∞` with
respect to its trace `tr 𝓜_∞` is a matrix of rank one at `tr 𝓜_∞`-almost every point. -/
theorem ae_rank_energyLimit_eq_one (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(ν ω), (dens ω x).rank = 1 := by
  exact _root_.MatrixChaos.ae_rank_energyLimit_eq_one hd hS hΩ hk₀ (Bridge.sepNoise hX) hβ
    ((Bridge.energyLimit_iff hX β ν dens).1 hν)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Non-vacuity of Definition 4.2 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every
kernel which satisfies (K2) with `κ₀ = 1` (hence (K1) with `κ₀ = 1`), a noise as in Definition 4.2
exists. -/
theorem exists_isSepNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSepNoise P X σS2 σΩ2 k₀ :=  by
  obtain ⟨Ω, mΩ, P, X, hP, hX⟩ := _root_.MatrixChaos.exists_isSepNoise hd hS hΩ hk₀
  exact ⟨Ω, mΩ, P, X, hP, ⟨hX.measurable, hX.gaussian, hX.centred, hX.continuous, hX.traceless, hX.cov⟩⟩
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Proposition 4.3(i), second sentence: the field `(t, x) ↦ E_t(x)` has a jointly measurable
version (measurable in `(ω, t, x)`). -/
theorem exists_isJointVersion_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => E' p.2.1 p.1 p.2.2) ∧
      IsJointVersion hX β E' :=  by
  exact _root_.MatrixChaos.exists_isJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 (Bridge.sepNoise hX) β
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Proof of Proposition 4.3(i), 08:12: the separable ordered chaos has a version which is
measurable in `(ω, t, x)` and continuous in `t`. -/
theorem exists_isContJointVersion_sepChaos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) :
    ∃ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsContJointVersion hX β E' :=  by
  exact _root_.MatrixChaos.exists_isContJointVersion_sepChaos hd hS hΩ hne hk₀ hk₀1 (Bridge.sepNoise hX) β
end MatrixChaos
end
end MatrixChaosChallenge
