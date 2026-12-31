module
public import MatrixChaos.Frozen.exists_isEnergyLimit
public import MatrixChaos.Frozen.exists_isSepNoise
public import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
public import MatrixChaos.Frozen.exists_isContJointVersion_sepChaos
public import MatrixChaos.Frozen.exists_satisfiesK2
public import MatrixChaos.Frozen.exists_isSlBrownian
public import MatrixChaos.Frozen.exists_isEdgeFamily
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProductRight
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_sepChaos
public import MatrixChaos.Frozen.noiseConst_pos
public import MatrixChaos.Frozen.not_isTightMeasureSet_sepM
public import MatrixChaos.Frozen.tendstoInMeasure_sepM
public import MatrixChaos.Frozen.tendsto_integral_mul_sepM_stable
public import MatrixChaos.Frozen.tendsto_integral_sepChaos_tree
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
/-! # Comparator Solution for MC-SEP-B -/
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
/-- The Frobenius pairing `M : N := tr(Mᵗ N)` (`01-statements.tex:10`). -/
noncomputable def frob (M N : Matrix (Fin d) (Fin d) ℝ) : ℝ := (Mᵀ * N).trace
/-- `c(𝖢) := σ_S² + σ_Ω²`. -/
def tensorC (σS2 σΩ2 : ℝ) : ℝ := σS2 + σΩ2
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
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- The Frobenius norm `|M|_F := (M : M)^{1/2}` (`01-statements.tex:10`). -/
noncomputable def frobNorm (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frob M M)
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
open MeasureTheory
namespace MatrixChaos
variable {d : ℕ}
/-- A function on `ℝ^d` is radial if its value depends only on `|z|` (`01-statements.tex:327`). -/
def IsRadial (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ y z : EuclideanSpace ℝ (Fin d), ‖y‖ = ‖z‖ → φ y = φ z
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
/-- `H(w) := ∫_0^1 (1 - k₀(u w)) u⁻¹ du` (`01-statements.tex:410`). -/
noncomputable def noiseH (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - k₀ (u • w)) / u
/-- `c_{γ,k₀}` of (e.noise.const): `∫ e^{-γ H(w)} dw` if `γ > d`, and `|S^{d-1}| e^{-d H(e_1)}` if
`γ = d`, written as `∫_{S^{d-1}} e^{-d H(θ)} dσ(θ)` with the surface measure `σ` (Mathlib's
`volume.toSphere`, of total mass `|S^{d-1}|`), which is the same number for radial `k₀` (used only
for `γ ≥ d`). -/
noncomputable def noiseConst (d : ℕ) (γ : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  if γ = d then
    ∫ θ, Real.exp (-(d * noiseH k₀ (θ : EuclideanSpace ℝ (Fin d))))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  else ∫ w, Real.exp (-(γ * noiseH k₀ w))
/-- Theorem 4.6, sentence after (e.noise.const), and Lemma 10.1, first sentence: for `k₀` which
satisfies (K2) (with `κ₀ = 1`) and is radial, and `γ ≥ d`, `c_{γ,k₀} ∈ (0, ∞)` (finiteness is
part of the claim, since a non-integrable integrand has Bochner integral `0`). -/
theorem noiseConst_pos (hd : 2 ≤ d) {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {γ : ℝ} (hγ : (d : ℝ) ≤ γ) :
    0 < noiseConst d γ k₀ := by
  exact _root_.MatrixChaos.noiseConst_pos hd hk₀ hrad hγ
/-- The covariance of `(c_{γ,k₀}/d)^{1/2} (𝐖_∞(f_a))_a` given `𝓕_∞` (e.noise.cov): the entry at
`((a, i, j), (b, k, l))` is `(c_{γ,k₀}/d) δ_ik ∫ f_a f_b d(𝓜_∞)_jl`, for `𝓜_∞(dx) = Π(x) ν(dx)`. -/
noncomputable def noiseCov (d : ℕ) (γ : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin m × Fin d × Fin d) (Fin m × Fin d × Fin d) ℝ :=
  Matrix.of fun p q => noiseConst d γ k₀ / d *
    if p.2.1 = q.2.1 then ∫ x, f p.1 x * f q.1 x * dens x p.2.2 q.2.2 ∂ν else 0
/-- `ρ_t` of (e.noise.const): `e^{(γ - d) t / 2}` if `γ > d`, `t^{1/2}` if `γ = d` (used only for
`γ ≥ d`). -/
noncomputable def noiseRho (d : ℕ) (γ : ℝ) (t : ℝ≥0) : ℝ :=
  if γ = d then Real.sqrt t else Real.exp ((γ - d) * t / 2)
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
/-- Theorem 4.6(i), (e.noise.clt), (e.noise.cov): let `d ≤ γ < d(d + 2)/2` and
`f_1, …, f_m ∈ C_c(ℝ^d)`. As `t → ∞`,
`ρ_t⁻¹ (M_t(f_1), …, M_t(f_m)) → (c_{γ,k₀}/d)^{1/2} (𝐖_∞(f_1), …, 𝐖_∞(f_m))` `𝓕_∞`-stably, where
given `𝓕_∞` the family `𝐖_∞` is centred Gaussian with
`E[𝐖_∞(f)_ij 𝐖_∞(g)_kl | 𝓕_∞] = δ_ik ∫ f g d(𝓜_∞)_jl`; `𝓜_∞` is the limit of Theorem 4.5(iii),
`M_t` is formed from any jointly measurable version. -/
theorem tendsto_integral_mul_sepM_stable (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hγ' : β ^ 2 < d * (d + 2) / 2) (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfc : ∀ a, Continuous (f a)) (hfs : ∀ a, HasCompactSupport (f a)) {ζ : Ω → ℝ}
    (hζm : StronglyMeasurable[⨆ t, augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) t] ζ)
    (hζb : ∃ C, ∀ ω, |ζ ω| ≤ C) (g : EuclideanSpace ℝ (Fin m × Fin d × Fin d) →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, ζ ω * g (WithLp.toLp 2 fun p : Fin m × Fin d × Fin d =>
        (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t (f p.1) ω p.2.1 p.2.2) ∂P) atTop
      (𝓝 (∫ ω, ζ ω * ∫ z, g z
        ∂(multivariateGaussian 0 (noiseCov d (β ^ 2) k₀ f (ν ω) (dens ω))) ∂P)) := by
  exact _root_.MatrixChaos.tendsto_integral_mul_sepM_stable hd hk₀ hrad hγ hγ' (Bridge.sepNoise hX) hE'
    ((Bridge.energyLimit_iff hX β ν dens).1 hν) hfc hfs hζm hζb g
/-- Theorem 4.6(i), last sentence: for `d ≤ γ < d(d + 2)/2`, `(M_t(f))_{t ≥ 0}` is not tight if
`f ∈ C_c(ℝ^d)` is nonnegative and not zero. -/
theorem not_isTightMeasureSet_sepM (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : (d : ℝ) ≤ β ^ 2)
    (hγ' : β ^ 2 < d * (d + 2) / 2) (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (hf : f ≠ 0) :
    ¬ IsTightMeasureSet (Set.range fun t : ℝ≥0 => P.map (sepM E' t f)) := by
  exact _root_.MatrixChaos.not_isTightMeasureSet_sepM hd hk₀ hrad hγ hγ' (Bridge.sepNoise hX) hE' hfc
    hfs hf0 hf
/-- Theorem 4.6(ii): if `γ ≥ d(d + 2)/2`, then `ρ_t⁻¹ M_t(f) → 0` in probability (entrywise) for
every `f ∈ L²(ℝ^d)` with compact support, `M_t(f) = ∫ f E_t dx`. -/
theorem tendstoInMeasure_sepM (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ) {β : ℝ} (hγ : d * (d + 2) / 2 ≤ β ^ 2)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf2 : MemLp f 2)
    (hfs : HasCompactSupport f) (i j : Fin d) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω => (noiseRho d (β ^ 2) t)⁻¹ * sepM E' t f ω i j) atTop
      0 := by
  exact _root_.MatrixChaos.tendstoInMeasure_sepM hd hk₀ hrad hγ (Bridge.sepNoise hX) hE' hf2 hfs i j
end MatrixChaos
end
section
open Filter Topology
namespace MatrixChaos
/-- The hypothesis (e.double.hyp) (`01-statements.tex:297–301`) on points `x_i` and numbers `u_i`
depending on `γ ∈ (0, 1]`: as `γ → 0`, `γ u_i → λ_i ∈ [0, ∞)` and
`γ log₊ (1 / (|x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j})) → λ_ij ∈ [0, ∞)`. -/
def DoubleLimitHyp {d m : ℕ} (x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)) (u : ℝ → Fin m → ℝ)
    (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ Tendsto (fun γ => γ * u γ i) (𝓝[>] 0) (𝓝 (lam i))) ∧
  ∀ i j, 0 ≤ lam₂ i j ∧
    Tendsto (fun γ => γ * Real.posLog
      (1 / max (max ‖x γ i - x γ j‖ (Real.exp (-u γ i))) (Real.exp (-u γ j))))
      (𝓝[>] 0) (𝓝 (lam₂ i j))
/-- A finite rooted metric tree with `m` marked vertices (Definition 2.7, `01-statements.tex:134`):
a finite tree `G` on a vertex type `V`, a root, a length `len E ≥ 0` for each edge `E` (the values
of `len` off the edge set are never used), and marked vertices `mark 1, …, mark m`. -/
structure RootedMetricTree (m : ℕ) where
  /-- The vertices. -/
  V : Type
  /-- The tree is finite. -/
  finite : Finite V
  /-- The underlying graph. -/
  G : SimpleGraph V
  /-- The graph is a tree. -/
  isTree : G.IsTree
  /-- The root `o`. -/
  root : V
  /-- The edge lengths `|E|`. -/
  len : Sym2 V → ℝ
  /-- Edge lengths are nonnegative. -/
  len_nonneg : ∀ E ∈ G.edgeSet, 0 ≤ len E
  /-- The marked vertices `v_1, …, v_m`. -/
  mark : Fin m → V
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Definition 2.7 (`01-statements.tex:139`): `(Ξ_E)_E` are independent random matrices indexed by
the edges of `𝒯` with `Ξ_E` of the law of `Y_{|E|}`, where `Y` is a family of random matrices on
`(Ω₀, P₀)`, given modulo null sets (as `leftBrownian hG β`, `brownianSL hG` are). -/
structure IsEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  /-- The matrices of distinct edges are independent. -/
  indep : iIndepFun (fun E : T.G.edgeSet => Ξ E) P
  /-- `Ξ_E` has the law of `Y_{|E|}`. -/
  law : ∀ E ∈ T.G.edgeSet, IdentDistrib (Ξ E) (Y (T.len E).toNNReal) P P₀
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]
/-- `G` is a centred random matrix with finite second moments: every entry is in `L²(P)` and has
mean zero. -/
def IsCentredL2 (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, MemLp (fun ω => G ω i j) 2 P ∧ ∫ ω, G ω i j ∂P = 0
/-- The second-moment tensor `T_{ijkl} = E[G_ij G_kl]` of a random matrix (`01-statements.tex:10`). -/
noncomputable def covTensor (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ) :
    Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l => ∫ ω, G ω i j * G ω k l ∂P
/-- "A centred random matrix `G` has covariance `T`" (`01-statements.tex:10`): `G` is centred,
square integrable, and `E[G_ij G_kl] = T_ijkl` for all indices. -/
def HasCov (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  IsCentredL2 P G ∧ covTensor P G = T
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Definition 2.4 (`01-statements.tex:77`): `G` is a Brownian motion on `sl(d)` with covariance
`𝖢(σ_S², σ_Ω²)`: a continuous centred Gaussian process with values in `sl(d)` and independent
increments, with `G_0 = 0` and `G_t` of covariance `t 𝖢` for every `t ≥ 0`. The values `G_t` are
random variables (measurable); continuity and `tr G_t = 0` hold for every `ω`; `G_0 = 0` holds
almost surely (it is implied by the covariance at `t = 0`). -/
structure IsSlBrownian (P : Measure Ω) (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σS2 σΩ2 : ℝ) : Prop where
  /-- Each `G_t` is a random matrix. -/
  measurable : ∀ t, Measurable (G t)
  /-- Continuous paths. -/
  continuous : ∀ ω, Continuous fun t => G t ω
  /-- `G_0 = 0`. -/
  zero : ∀ᵐ ω ∂P, G 0 ω = 0
  /-- Values in `sl(d)`. -/
  traceless : ∀ t ω, (G t ω).trace = 0
  /-- `G` is a Gaussian process. -/
  gaussian : IsGaussianProcess G P
  /-- Independent increments. -/
  indepIncrements : HasIndepIncrements G P
  /-- `G_t` is centred, square integrable, with covariance `t 𝖢(σ_S², σ_Ω²)`. -/
  cov : ∀ t, HasCov P (G t) (fun i j k l => (t : ℝ) * isoTensor d σS2 σΩ2 i j k l)
end MatrixChaos
end
section
open Filter Topology
namespace MatrixChaos
namespace RootedMetricTree
variable {m : ℕ} (T : RootedMetricTree m)
/-- The path from the root to `v`, chosen from the proved uniqueness statement
`SimpleGraph.IsTree.existsUnique_path`. -/
noncomputable def path (v : T.V) : T.G.Walk T.root v :=
  (T.isTree.existsUnique_path T.root v).exists.choose
open Classical in
/-- The branch height `λ_ij := ∑_{E ≺ v_i, E ≺ v_j} |E|` (e.tree.heights). -/
noncomputable def branchHeight (i j : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset ∩ (T.path (T.mark j)).edges.toFinset, T.len E
/-- The ordered product `Ξ^𝒯(v) := Ξ_{E_r} ⋯ Ξ_{E_2} Ξ_{E_1}` along the path `E_1, …, E_r` from
the root to `v`, the edge nearest to `v` on the left; `Ξ^𝒯(o) = Id` (Definition 2.7,
`01-statements.tex:139`). -/
noncomputable def edgeProduct {d : ℕ} (Ξ : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((T.path v).edges.reverse.map Ξ).prod
open Classical in
/-- The height `λ_i := ∑_{E ≺ v_i} |E|` (e.tree.heights). -/
noncomputable def height (i : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset, T.len E
end RootedMetricTree
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The Euler product `(Id + Δ_0)(Id + Δ_1) ⋯ (Id + Δ_{N-1})`, the factors in the opposite order
(the order of `d𝐅 = 𝐅 d𝐆`, `01-statements.tex:101`). -/
noncomputable def eulerProductRight (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).map fun j => 1 + meshIncrement G T N j ω).prod
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
namespace Bridge
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
/-- A Brownian driver in the sense of the definitions copied above is one in the sense of the
library. -/
theorem slBrownian (hG : IsSlBrownian P G σS2 σΩ2) :
    _root_.MatrixChaos.IsSlBrownian P G σS2 σΩ2 :=
  ⟨hG.measurable, hG.continuous, hG.zero, hG.traceless, hG.gaussian,
    hG.indepIncrements, hG.cov⟩
end Bridge
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
/-- Well-definedness of `𝐅_T` (Proposition 2.5(iv), last sentence): the Euler products of `G` in the
opposite order over the dyadic partitions of `[0, T]` converge in `L²(P)`, and the limit is unique
modulo `P`-null sets. -/
theorem existsUnique_tendstoInL2_eulerProductRight (hG : IsSlBrownian P G σS2 σΩ2)
    (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProductRight G T (2 ^ n)) atTop L := by
  exact _root_.MatrixChaos.existsUnique_tendstoInL2_eulerProductRight (Bridge.slBrownian hG) T
/-- The Brownian motion `𝐅_T` on `SL(d)` (Definition 2.4, `01-statements.tex:77`), driven by a
Brownian motion `G` on `sl(d)` with covariance `Ĉ`: the `L²(P)` limit of the dyadic Euler products
`(Id + Δ_0) ⋯ (Id + Δ_{N-1})`, chosen from `existsUnique_tendstoInL2_eulerProductRight`. -/
noncomputable def brownianSL (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ :=
  (existsUnique_tendstoInL2_eulerProductRight hG T).exists.choose
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
namespace Bridge
/-- Copy the vertices, graph, lengths and marks of the metric tree. -/
def tree {m : ℕ} (T : RootedMetricTree m) : _root_.MatrixChaos.RootedMetricTree m :=
  ⟨T.V, T.finite, T.G, T.isTree, T.root, T.len, T.len_nonneg, T.mark⟩
/-- The same random edge family satisfies the two independence and law predicates. -/
theorem edgeFamily {d m : ℕ} {T : RootedMetricTree m} {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ} (h : IsEdgeFamily T P Ξ P₀ Y) :
    _root_.MatrixChaos.IsEdgeFamily (tree T) P Ξ P₀ Y :=
  ⟨h.indep, h.law⟩
end Bridge
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 4.7: let `𝖢 = Ĉ`, `k₀` satisfy (K1) with `κ₀ = 1`, and, for `γ > 0`, `E^γ` be the
separable ordered chaos with a coupling `β(γ)`, `β(γ)² = γ`. Let `x_i`, `u_i ≥ 0`, depending on
`γ`, satisfy (e.double.hyp), and `𝒯` be a tree whose marked vertices have the heights `λ_i` and
branch heights `λ_ij`. Then `(E^γ_{u_i}(x_i))_i → (𝐅^𝒯(v_i))_i` in law as `γ → 0`, and
`E[f(E^γ_{u_1}(x_1), …)] → E[f(𝐅^𝒯(v_1), …)]` for every continuous `f` of polynomial growth. -/
theorem tendsto_integral_sepChaos_tree (hd : 2 ≤ d) {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (β : ℝ → ℝ) (hβ : ∀ γ, 0 < γ → β γ ^ 2 = γ)
    {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) (T : RootedMetricTree m)
    (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ, 0 < γ →
        Integrable (fun ω => f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω)) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => sepChaos hX (β γ) (u γ i).toNNReal (x γ i) ω) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁)) := by
  have hedge : _root_.MatrixChaos.IsEdgeFamily (Bridge.tree T) P₁ Ξ P₀
      (_root_.MatrixChaos.brownianSL (Bridge.slBrownian hG₀)) :=
    Bridge.edgeFamily hΞ
  exact _root_.MatrixChaos.tendsto_integral_sepChaos_tree hd hk₀ hk₀1 (Bridge.sepNoise hX)
    β hβ hu h (Bridge.tree T) hTh hTb (Bridge.slBrownian hG₀) hedge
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
section
open MeasureTheory
namespace MatrixChaos
variable {d : ℕ}
/-- Non-vacuity of (K2) (not a statement of the paper): for every `κ₀ > 0` there is a radial kernel
which satisfies (K2). -/
theorem exists_satisfiesK2 (hd : 2 ≤ d) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ ∧ IsRadial φ :=  by
  exact _root_.MatrixChaos.exists_satisfiesK2 hd hκ₀
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Non-vacuity of Definition 2.4 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` a Brownian
motion on `sl(d)` with covariance `𝖢(σ_S², σ_Ω²)` exists. -/
theorem exists_isSlBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSlBrownian P G σS2 σΩ2 :=  by
  obtain ⟨Ω, mΩ, P, G, hP, hG⟩ := _root_.MatrixChaos.exists_isSlBrownian hd hS hΩ
  exact ⟨Ω, mΩ, P, G, hP, ⟨hG.measurable, hG.continuous, hG.zero, hG.traceless, hG.gaussian,
    hG.indepIncrements, hG.cov⟩⟩
variable {d : ℕ}
/-- Non-vacuity of Definition 2.7 (not a statement of the paper): for every tree and every family of
random matrices `Y` (modulo null sets) on a probability space, an edge family with the laws of `Y`
exists. -/
theorem exists_isEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y :=  by
  obtain ⟨Ω, mΩ, P, Ξ, hP, hΞ⟩ := _root_.MatrixChaos.exists_isEdgeFamily (Bridge.tree T) Y
  exact ⟨Ω, mΩ, P, Ξ, hP, ⟨hΞ.indep, hΞ.law⟩⟩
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
end MatrixChaos
end
end MatrixChaosChallenge
