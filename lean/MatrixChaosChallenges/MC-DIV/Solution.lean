module
public import MatrixChaos.Frozen.exists_isSepNoise
public import MatrixChaos.Frozen.exists_isTriadicNoise
public import MatrixChaos.Frozen.exists_isIsotropicDivFreeCov
public import MatrixChaos.Frozen.exists_isCompNoise
public import MatrixChaos.Frozen.exists_isCompFlow
public import MatrixChaos.Frozen.exists_isCompLimit
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_sepChaos
public import MatrixChaos.Frozen.exists_not_identDistrib_sepChaos_compChaos
public import MatrixChaos.Frozen.exists_not_identDistrib_sepChaos_compChaos_of_radius
public import MatrixChaos.Frozen.exists_not_identDistrib_triadic_compChaos
public import MatrixChaos.Frozen.exists_not_identDistrib_triadic_compChaos_of_radius
public import MatrixChaos.Frozen.exists_satisfiesK2Radius
public import MatrixChaos.Frozen.variance_sepChaos_lower_bound
public import MatrixChaos.Frozen.variance_sepChaos_lower_bound_of_radius
public import MatrixChaos.Frozen.variance_triadic_lower_bound
public import MatrixChaos.Frozen.variance_triadic_lower_bound_of_radius
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Process.Filtration
/-! # Comparator Solution for MC-DIV -/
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
open MeasureTheory
open scoped NNReal
namespace MatrixChaos
private theorem IsSepNoise.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsSepNoise P X σS2 σΩ2 k₀) : _root_.MatrixChaos.IsSepNoise P X σS2 σΩ2 k₀ :=
  ⟨h.measurable, h.gaussian, h.centred, h.continuous, h.traceless, h.cov⟩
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
  exact _root_.MatrixChaos.existsUnique_tendstoInL2_sepChaos hX.toOriginal β t x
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
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- `Ĉ := 𝖢(1/2, 1/2)`. -/
noncomputable def chat (d : ℕ) : Fin d → Fin d → Fin d → Fin d → ℝ := isoTensor d (1 / 2) (1 / 2)
/-- The Jacobian matrix `(Df)_ij := ∂_j f_i` (`01-statements.tex:10`) of a map `f : ℝ^d → ℝ^d` at
`x`. -/
noncomputable def jacobian (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 5.1(i), variance part: let `β ≠ 0`, `𝖢 = Ĉ`, `k₀` satisfy (K2) with `κ₀ = 1`,
`e ∈ S^{d-1}`, and `v ∈ C_c^∞(ℝ^d; ℝ^d)` with `div v = 0`, `v ≠ 0`. For every `t > 0`, (e.cmp.div):
`Var(∫ v · (E_t e) dx) ≥ β² ∫_0^t ∬ k₀(e^s(x - y)) v(x) · E[(Ge) ⊗ (Ge)] v(y) dx dy ds > 0`, with
`E[(Ge) ⊗ (Ge)]_ik = ∑_{j,l} Ĉ_ijkl e_j e_l` for `G` of covariance `Ĉ`. If `γ = β² < d`, then
`Var Z > 0` for every `L²(P)` limit `Z` of `∫ v · (E_t e) dx` as `t → ∞` (this is `Var(⟨v, M e⟩)`
for the limit `M` of Theorem 4.4). Stated for every jointly measurable version `E'` of `E`. -/
theorem variance_sepChaos_lower_bound (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    (∀ t : ℝ≥0, 0 < t →
      β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y)) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P ∧
      0 < β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ∧
    (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
        atTop (𝓝 0) →
      0 < variance Z P) := by
  exact _root_.MatrixChaos.variance_sepChaos_lower_bound hd hβ hk₀ hX.toOriginal hE' he hv hvc hdiv hv0
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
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
/-- `φ` is a flow of (e.comp.flow) with intensity `g` (Definition 3.2 and Proposition 3.3(i)): each
`φ_{s,t}(x)` is a random vector; for `s ≤ t` and every `x`, `φ_{s,t}(x)` is the `L²(P)` limit of the
dyadic Euler compositions (the solution of (e.comp.flow)); and for every `ω`, each `φ_{s,t}`,
`s ≤ t`, is a `C¹` diffeomorphism of `ℝ^d`, and `φ_{s,t}(x)` and `Dφ_{s,t}(x)` are continuous in
`(s, t, x)` on `s ≤ t`. The values for `s > t` are not used. The class `C^∞` of Proposition 3.3(i)
is the separate theorem `ae_contDiff_compFlow` (every statement of the paper about the flow uses
only `C¹`). -/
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- `Y_{s,t} := φ_{s,t}⁻¹` (Definition 3.2, `01-statements.tex:225`), for a flow `φ`;
`Y_t := Y_{0,t}`. -/
noncomputable def compInvFlow
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  Function.invFun (φ s t ω)
/-- `E_{s,t}(x) := (D Y_{s,t}(x))ᵗ` (Definition 3.2, `01-statements.tex:225`), so
`(E_{s,t})_ij = ∂_i (Y_{s,t})_j`; `E_t := E_{0,t}`. The composition chaos with intensity `γ` is
`(E_t)_{t ≥ 0}` for a flow with `g ≡ γ`; `M^comp_t` is the random distribution with density `E_t`,
whose pairing with a matrix test function `Φ` is `funPairing (testMatrix Φ) (compE φ 0 t ω)`. -/
noncomputable def compE
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (jacobian (fun y => (compInvFlow φ s t ω y : Fin d → ℝ)) x)ᵀ
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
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
/-- The matrix field `x ↦ Φ(x)` of a matrix test function `Φ = (Φ_ij)`. -/
noncomputable def testMatrix
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Φ i j x
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
/-- The noise of Definition 3.2 (`01-statements.tex:216`): `(W_u(x))_{u ≥ 0, x ∈ ℝ^d}` is a centred
Gaussian field with values in `ℝ^d`, continuous in `u` and smooth in `x`, with (e.comp.noise)
`E[(W_u(x))_i (W_{u'}(y))_k] = ∫_0^{u ∧ u'} e^{-2r} Q_ik(e^r (x - y)) dr`. The values are random
variables; continuity in `u` and smoothness in `x` hold for every `ω`. -/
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Assumption 3.1 (`01-statements.tex:211`): `Q : ℝ^d → ℝ^{d×d}` is the covariance
`Q_ik(z) = E[ψ_i(z) ψ_k(0)]` of a centred, stationary and isotropic Gaussian vector field `ψ` on
`ℝ^d` with smooth sample paths and `div ψ = 0`, such that `Q(z) = 0` for `|z| ≥ R₀`, for some
`R₀ < ∞`, and `E[|Dψ(0) e|²] = 1` for `e ∈ S^{d-1}`. The field lives on some probability space;
smoothness and `div ψ = 0` hold for every `ω` (the conventions of
`exists_isotropic_divFree_gaussianField`, which is the non-vacuity of this assumption). -/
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
end MatrixChaos
end
section
open MeasureTheory
open scoped ENNReal
namespace MatrixChaos
variable {d : ℕ}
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
open scoped NNReal
namespace MatrixChaos
private theorem IsCompNoise.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsCompNoise P W Q) : _root_.MatrixChaos.IsCompNoise P W Q :=
  ⟨h.measurable, h.gaussian, h.centred, h.continuous, h.smooth, h.cov⟩
private theorem IsCompFlow.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ≥0 → ℝ}
    {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsCompFlow P W g φ) : _root_.MatrixChaos.IsCompFlow P W g φ :=
  ⟨h.measurable, h.tendsto_euler, h.diffeo, h.continuous, h.continuous_jacobian⟩
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 5.1(i), last sentence: let `β ≠ 0`, `γ = β²`, `(E_t)`, `M_t` the separable chaos with
covariance `Ĉ`, coupling `β` and a kernel `k₀` satisfying (K2) with `κ₀ = 1`, and `M^comp_t`,
`M^comp` as in Proposition 3.4 for the intensity `γ`. The laws of `M_t` and `M^comp_t` are
different for every `t > 0`, and if `γ < d` the laws of `M` and `M^comp` are different. -/
theorem exists_not_identDistrib_sepChaos_compChaos (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    {k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E')
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsCompNoise P' W Q)
    {φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P' W (fun _ => β ^ 2) φ) :
    (∀ t : ℝ≥0, 0 < t → ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => funPairing (testMatrix Φ) (E' t ω))
        (fun ω' => funPairing (testMatrix Φ) (compE φ 0 t ω')) P P') ∧
    (β ^ 2 < d →
      ∀ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M →
      ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
      ∃ Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (Mc ω')) P P') := by
  exact _root_.MatrixChaos.exists_not_identDistrib_sepChaos_compChaos hd hβ hk₀ hX.toOriginal hE'
    hQ hW.toOriginal hφ.toOriginal
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The fields of Definition 4.9 (`01-statements.tex:443`): `(X_k)_{k ≥ 0}` are independent centred
stationary Gaussian fields on `ℝ^d` with values in `sl(d)` and
`E[(X_k(x))_ij (X_k(y))_i'j'] = 𝖢_iji'j' k₀(3^k (x - y))`, with `𝖢 = 𝖢(σ_S², σ_Ω²)`. -/
structure IsTriadicNoise (P : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σS2 σΩ2 : ℝ)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- The fields `X_k`, `k ≥ 0`, are independent. -/
  indep : iIndepFun X P
  /-- Each `X_k` is a Gaussian field. -/
  gaussian : ∀ k, IsGaussianProcess (fun x ω => X k ω x) P
  /-- Each `X_k` is centred. -/
  centred : ∀ k x i j, ∫ ω, X k ω x i j ∂P = 0
  /-- Each `X_k` is stationary. -/
  stationary : ∀ k (z : EuclideanSpace ℝ (Fin d)),
    IdentDistrib (fun ω x => X k ω (x + z)) (X k) P P
  /-- The values lie in `sl(d)`. -/
  traceless : ∀ k ω x, (X k ω x).trace = 0
  /-- The covariance. -/
  cov : ∀ k x y i j i' j', ∫ ω, X k ω x i j * X k ω y i' j' ∂P =
    isoTensor d σS2 σΩ2 i j i' j' * k₀ ((3 : ℝ) ^ k • (x - y))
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
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
/-- `m_β := d⁻¹ E[tr e^{β X_0(0)}]` (`01-statements.tex:443`). -/
noncomputable def mBeta (β : ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (β • X 0 ω 0)).trace ∂P
/-- `α_β^disc := log_3 (E[|e^{β X_0(0)}|_F²] / (d m_β²))` (e.sep.disc). -/
noncomputable def alphaDisc (β : ℝ) : ℝ :=
  Real.logb 3 ((∫ ω, frobNorm (NormedSpace.exp (β • X 0 ω 0)) ^ 2 ∂P) / (d * mBeta P X β ^ 2))
/-- `E_N^disc(x) := m_β^{-(N+1)} e^{β X_N(x)} ⋯ e^{β X_1(x)} e^{β X_0(x)}` (e.sep.disc); the
source defines it when `m_β ≠ 0`. -/
noncomputable def triadicE (β : ℝ) (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  mBeta P X β ^ (-((N : ℤ) + 1)) •
    ((List.range (N + 1)).reverse.map fun k => NormedSpace.exp (β • X k ω x)).prod
end MatrixChaos
end
section
open MeasureTheory
namespace MatrixChaos
private theorem IsTriadicNoise.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsTriadicNoise P X σS2 σΩ2 k₀) :
    _root_.MatrixChaos.IsTriadicNoise P X σS2 σΩ2 k₀ :=
  ⟨h.indep, h.gaussian, h.centred, h.stationary, h.traceless, h.cov⟩
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 5.1(ii), (e.cmp.div.disc): there is `β₁ = β₁(d, κ₀) > 0` (with
`β₁ ≤ β₀(d, κ₀)`, which is rendered by the conclusion `m_β > 0 ∧ α_β^disc < d`) such that, for
`𝖢 = Ĉ`, every kernel which satisfies (K2) with constant `κ₀`, `0 < |β| < β₁`, every
divergence-free `v ∈ C_c^∞(ℝ^d; ℝ^d)` with `v ≠ 0` and every `e ∈ S^{d-1}`,
`Var(∫ v · (m_β⁻¹ e^{β X_0(x)} e) dx) > 0`, this variance is at most
`Var(∫ v · (E_N^disc e) dx)` for every `N`, and at most `Var(⟨v, M^disc e⟩)`, where
`⟨v, M^disc e⟩` is the `L²(P)` limit of `∫ v · (E_N^disc e) dx`. -/
theorem variance_triadic_lower_bound (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
          (∀ x, (jacobian v x).trace = 0) → v ≠ 0 →
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          0 < variance (fun ω => ∫ x, v x ⬝ᵥ
            (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ∧
          (∀ N : ℕ, variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤
            variance (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) P) ∧
          ∀ Z : Ω → ℝ, MemLp Z 2 P →
            Tendsto (fun N : ℕ => eLpNorm
              (fun ω => (∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) - Z ω) 2 P) atTop (𝓝 0) →
            variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤ variance Z P := by
  obtain ⟨β₁, hβ₁, h⟩ := _root_.MatrixChaos.variance_triadic_lower_bound hd κ₀
  refine ⟨β₁, hβ₁, ?_⟩
  intro k₀ φ hk₀ Ω mΩ P hP X hX hmeas
  exact h k₀ φ hk₀ P X hX.toOriginal hmeas
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 5.1(ii), last sentence: there is `β₁ = β₁(d, κ₀) > 0` (with `β₁ ≤ β₀(d, κ₀)`,
rendered by `m_β > 0 ∧ α_β^disc < d` as in `variance_triadic_lower_bound`) such that, for `𝖢 = Ĉ`,
every kernel satisfying (K2) with constant `κ₀` and `0 < |β| < β₁`, the laws of `M^disc` and
`M^comp` (intensity `γ = β²`) are different. -/
theorem exists_not_identDistrib_triadic_compChaos (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ Md : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsRandomDistribution Md →
          (∀ Φ : Fin d → Fin d →
              TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
            MemLp (fun ω => matPairing Φ (Md ω)) 2 P ∧
              Tendsto (fun N : ℕ => eLpNorm (fun ω =>
                funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (Md ω)) 2 P)
                atTop (𝓝 0)) →
        ∀ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsCompNoise P' W Q →
        ∀ φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          IsCompFlow P' W (fun _ => β ^ 2) φ →
        ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
        ∃ Φ : Fin d → Fin d →
            TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
          ¬ IdentDistrib (fun ω => matPairing Φ (Md ω)) (fun ω' => matPairing Φ (Mc ω')) P P' := by
  obtain ⟨β₁, hβ₁, h⟩ := _root_.MatrixChaos.exists_not_identDistrib_triadic_compChaos hd κ₀
  refine ⟨β₁, hβ₁, ?_⟩
  intro k₀ φ₀ hk₀ Ω mΩ P hP X hX hmeas β hβ hsmall
  obtain ⟨hpos, h⟩ := h k₀ φ₀ hk₀ P X hX.toOriginal hmeas β hβ hsmall
  refine ⟨hpos, ?_⟩
  intro Md hMd hlim Q hQ Ω' mΩ' P' hP' W hW φ hφ
  exact h Md hMd hlim Q hQ P' W hW.toOriginal φ hφ.toOriginal
/-- Condition (K2) with the support radius `R` in place of `1/2` (Theorem 5.1(iii),
`01-statements.tex:483`): `k₀ = κ₀ φ * φ̃` with `κ₀ > 0` and `φ ∈ C_c^∞(ℝ^d)` nonnegative, supported
in `B(0, R)`, with `‖φ‖_{L²} = 1`. -/
def SatisfiesK2Radius (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (R : ℝ) : Prop :=
  0 < κ₀ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
    tsupport φ ⊆ Metric.ball 0 R ∧ ∫ z, φ z ^ 2 = 1 ∧ ∀ z, k₀ z = κ₀ * ∫ y, φ y * φ (y - z)
/-- Non-vacuity of `SatisfiesK2Radius` (not a statement of the paper): for `κ₀ > 0` and `R > 0`
there is a kernel which satisfies (K2) with constant `κ₀` and support radius `R`. -/
theorem exists_satisfiesK2Radius (hd : 1 ≤ d) {κ₀ R : ℝ} (hκ₀ : 0 < κ₀) (hR : 0 < R) :
    ∃ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2Radius k₀ κ₀ φ R := by
  exact _root_.MatrixChaos.exists_satisfiesK2Radius hd hκ₀ hR
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 5.1(iii) for item (i), variance part: the statement of
`variance_sepChaos_lower_bound` holds if, in (K2), `φ` is supported in a ball `B(0, R)` of any
radius `R < ∞`. -/
theorem variance_sepChaos_lower_bound_of_radius (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0) (R : ℝ)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2Radius k₀ 1 φ R) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (hv0 : v ≠ 0) :
    (∀ t : ℝ≥0, 0 < t →
      β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y)) ≤
        variance (fun ω => ∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) P ∧
      0 < β ^ 2 * ∫ s in (0 : ℝ)..t, ∫ x, ∫ y, k₀ (Real.exp s • (x - y)) *
          (v x ⬝ᵥ (Matrix.of (fun i k => ∑ j, ∑ l, chat d i j k l * e j * e l) *ᵥ v y))) ∧
    (β ^ 2 < d → ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => (∫ x, v x ⬝ᵥ (E' t ω x *ᵥ e)) - Z ω) 2 P)
        atTop (𝓝 0) →
      0 < variance Z P) := by
  exact _root_.MatrixChaos.variance_sepChaos_lower_bound_of_radius
    hd hβ R hk₀ hX.toOriginal hE' he hv hvc hdiv hv0
/-- Theorem 5.1(iii) for item (ii), variance part: the statement of
`variance_triadic_lower_bound` holds if, in (K2), `φ` is supported in a ball `B(0, R)` of any
radius `R < ∞`, with the same `β₁ = β₁(d, κ₀)` for every `R` ("`β₁` is unchanged", 11:22). -/
theorem variance_triadic_lower_bound_of_radius (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (R : ℝ) (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2Radius k₀ κ₀ φ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
          (∀ x, (jacobian v x).trace = 0) → v ≠ 0 →
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          0 < variance (fun ω => ∫ x, v x ⬝ᵥ
            (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ∧
          (∀ N : ℕ, variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤
            variance (fun ω => ∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) P) ∧
          ∀ Z : Ω → ℝ, MemLp Z 2 P →
            Tendsto (fun N : ℕ => eLpNorm
              (fun ω => (∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) - Z ω) 2 P) atTop (𝓝 0) →
            variance (fun ω => ∫ x, v x ⬝ᵥ
              (((mBeta P X β)⁻¹ • NormedSpace.exp (β • X 0 ω x)) *ᵥ e)) P ≤ variance Z P := by
  obtain ⟨β₁, hβ₁, h⟩ := _root_.MatrixChaos.variance_triadic_lower_bound_of_radius hd κ₀
  refine ⟨β₁, hβ₁, ?_⟩
  intro R k₀ φ hk₀ Ω mΩ P hP X hX hmeas
  exact h R k₀ φ hk₀ P X hX.toOriginal hmeas
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Theorem 5.1(iii) for the last sentence of (i): the statement of
`exists_not_identDistrib_sepChaos_compChaos` holds if, in (K2), `φ` is supported in a ball
`B(0, R)` of any radius `R < ∞`. -/
theorem exists_not_identDistrib_sepChaos_compChaos_of_radius (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0)
    (R : ℝ) {k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2Radius k₀ 1 φ₀ R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E')
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hW : IsCompNoise P' W Q)
    {φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P' W (fun _ => β ^ 2) φ) :
    (∀ t : ℝ≥0, 0 < t → ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => funPairing (testMatrix Φ) (E' t ω))
        (fun ω' => funPairing (testMatrix Φ) (compE φ 0 t ω')) P P') ∧
    (β ^ 2 < d →
      ∀ M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsSepChaosLimit hX β M →
      ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
        (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
      ∃ Φ : Fin d → Fin d →
          TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        ¬ IdentDistrib (fun ω => matPairing Φ (M ω)) (fun ω' => matPairing Φ (Mc ω')) P P') := by
  exact _root_.MatrixChaos.exists_not_identDistrib_sepChaos_compChaos_of_radius
    hd hβ R hk₀ hX.toOriginal hE' hQ hW.toOriginal hφ.toOriginal
/-- Theorem 5.1(iii) for the last sentence of (ii): the statement of
`exists_not_identDistrib_triadic_compChaos` holds if, in (K2), `φ` is supported in a ball
`B(0, R)` of any radius `R < ∞`, with the same `β₁ = β₁(d, κ₀)` for every `R`. -/
theorem exists_not_identDistrib_triadic_compChaos_of_radius (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₁ : ℝ, 0 < β₁ ∧
      ∀ (R : ℝ) (k₀ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2Radius k₀ κ₀ φ₀ R →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ → (∀ k, Measurable (Function.uncurry (X k))) →
      ∀ β : ℝ, 0 < |β| → |β| < β₁ →
        (0 < mBeta P X β ∧ alphaDisc P X β < d) ∧
        ∀ Md : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsRandomDistribution Md →
          (∀ Φ : Fin d → Fin d →
              TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
            MemLp (fun ω => matPairing Φ (Md ω)) 2 P ∧
              Tendsto (fun N : ℕ => eLpNorm (fun ω =>
                funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (Md ω)) 2 P)
                atTop (𝓝 0)) →
        ∀ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q →
        ∀ {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
          (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsCompNoise P' W Q →
        ∀ φ : ℝ≥0 → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          IsCompFlow P' W (fun _ => β ^ 2) φ →
        ∀ Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
          (Matrix (Fin d) (Fin d) ℝ) ⊤, IsCompLimit P' φ Mc →
        ∃ Φ : Fin d → Fin d →
            TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
          ¬ IdentDistrib (fun ω => matPairing Φ (Md ω)) (fun ω' => matPairing Φ (Mc ω')) P P' := by
  obtain ⟨β₁, hβ₁, h⟩ := _root_.MatrixChaos.exists_not_identDistrib_triadic_compChaos_of_radius hd κ₀
  refine ⟨β₁, hβ₁, ?_⟩
  intro R k₀ φ₀ hk₀ Ω mΩ P hP X hX hmeas β hβ hsmall
  obtain ⟨hpos, h⟩ := h R k₀ φ₀ hk₀ P X hX.toOriginal hmeas β hβ hsmall
  refine ⟨hpos, ?_⟩
  intro Md hMd hlim Q hQ Ω' mΩ' P' hP' W hW φ hφ
  exact h Md hMd hlim Q hQ P' W hW.toOriginal φ hφ.toOriginal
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
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
namespace MatrixChaos
variable {d : ℕ}
/-- Non-vacuity of Definition 4.9 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` and every
kernel which satisfies (K2) (hence (K1), by `SatisfiesK2.satisfiesK1`), fields as in Definition 4.9
exist, jointly measurable in `(ω, x)`. -/
theorem exists_isTriadicNoise (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    {κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsTriadicNoise P X σS2 σΩ2 k₀ ∧
      ∀ k, Measurable (Function.uncurry (X k)) :=  by
  obtain ⟨Ω, mΩ, P, X, hP, hX, hXm⟩ := _root_.MatrixChaos.exists_isTriadicNoise hd hS hΩ hk₀
  exact ⟨Ω, mΩ, P, X, hP, ⟨hX.indep, hX.gaussian, hX.centred, hX.stationary, hX.traceless, hX.cov⟩, hXm⟩
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
/-- Non-vacuity of Assumption 3.1 (not a statement of the paper; it is
`exists_isotropic_divFree_gaussianField` read through `IsIsotropicDivFreeCov`). -/
theorem exists_isIsotropicDivFreeCov (hd : 2 ≤ d) :
    ∃ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ, IsIsotropicDivFreeCov Q :=  by
  exact _root_.MatrixChaos.exists_isIsotropicDivFreeCov hd
variable {d : ℕ}
/-- Non-vacuity of Definition 3.2 (not a statement of the paper): for `Q` as in Assumption 3.1 a
noise `W` as in Definition 3.2 exists. -/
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
end MatrixChaos
end
end MatrixChaosChallenge
end
