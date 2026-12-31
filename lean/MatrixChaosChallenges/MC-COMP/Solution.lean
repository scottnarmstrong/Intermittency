module
public import MatrixChaos.Frozen.isTreeData_of_doubleLimitHyp
public import MatrixChaos.Frozen.exists_isIsotropicDivFreeCov
public import MatrixChaos.Frozen.exists_isCompNoise
public import MatrixChaos.Frozen.exists_isCompFlow
public import MatrixChaos.Frozen.existsUnique_tendsto_compEulerFlow
public import MatrixChaos.Frozen.exists_rootedMetricTree_of_isTreeData
public import MatrixChaos.Frozen.exists_isSlBrownian
public import MatrixChaos.Frozen.exists_isEdgeFamily
public import MatrixChaos.Frozen.existsUnique_tendstoInL2_eulerProductRight
public import MatrixChaos.Frozen.exists_tendstoInL2_eulerProduct_jacobian_compNoise
public import MatrixChaos.Frozen.integral_frobNorm_compE_sub_le
public import MatrixChaos.Frozen.isTreeData_of_crossDoubleLimitHyp
public import MatrixChaos.Frozen.tendsto_integral_cellAverage_compE_tree
public import MatrixChaos.Frozen.tendsto_integral_cellAverage_compE_tree_cross
public import MatrixChaos.Frozen.tendsto_integral_compE_tree
public import MatrixChaos.Frozen.tendsto_integral_compE_tree_cross
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Martingale.Basic
/-! # Comparator Solution for MC-COMP -/
@[expose] public section
namespace MatrixChaosChallenge
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- The Jacobian matrix `(Df)_ij := ∂_j f_i` (`01-statements.tex:10`) of a map `f : ℝ^d → ℝ^d` at
`x`. -/
noncomputable def jacobian (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i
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
theorem MatrixChaos.IsCompNoise.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : MatrixChaos.IsCompNoise P W Q) : _root_.MatrixChaos.IsCompNoise P W Q where
  measurable := h.measurable
  gaussian := h.gaussian
  centred := h.centred
  continuous := h.continuous
  smooth := h.smooth
  cov := h.cov
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Existence of `N_u(x)` of Theorem 3.6(i) (non-vacuity, not a statement of the paper): the dyadic
Euler products of `β (DW_·(x))ᵗ` on `[0, u]` converge in `L²(P)`. -/
theorem exists_tendstoInL2_eulerProduct_jacobian_compNoise (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (β : ℝ) (u : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ N : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct
        (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) β u (2 ^ n)) atTop N := by
  exact _root_.MatrixChaos.exists_tendstoInL2_eulerProduct_jacobian_compNoise
    hd hQ hW.toOriginal β u x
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
/-- The Frobenius norm `|M|_F := (M : M)^{1/2}` (`01-statements.tex:10`). -/
noncomputable def frobNorm (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := Real.sqrt (frob M M)
end MatrixChaos
end
section
open MeasureTheory
open scoped NNReal
theorem MatrixChaos.IsCompFlow.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : ℝ≥0 → ℝ}
    {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MatrixChaos.IsCompFlow P W g φ) : _root_.MatrixChaos.IsCompFlow P W g φ where
  measurable := h.measurable
  tendsto_euler := h.tendsto_euler
  diffeo := h.diffeo
  continuous := h.continuous
  continuous_jacobian := h.continuous_jacobian
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Theorem 3.6(i): for every `Λ < ∞` there is `C(d, Q, Λ) < ∞` such that, for all `γ > 0`,
`x ∈ ℝ^d` and `0 ≤ u ≤ Λ/γ`, `E[|E_u(x) - N_u(x)|_F²] ≤ C(d, Q, Λ) γ`, where `N_u(x)` is the
solution at `s = 0` of `N(s) = Id + β ∫_s^u N(r) (DW(dr̂, x))ᵗ` (every `L²(P)` limit of its dyadic
Euler products), `β = γ^{1/2}`. The constant is chosen before the probability space, the noise
and the flow. -/
theorem integral_frobNorm_compE_sub_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ →
      ∀ φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsCompFlow P W (fun _ => γ) φ →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ≥0), (u : ℝ) ≤ Λ / γ →
      ∀ N : Ω → Matrix (Fin d) (Fin d) ℝ,
        TendstoInL2 P (fun n : ℕ => eulerProduct
          (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) (Real.sqrt γ) u (2 ^ n))
          atTop N →
        Integrable (fun ω => frobNorm (compE φ 0 u ω x - N ω) ^ 2) P ∧
          ∫ ω, frobNorm (compE φ 0 u ω x - N ω) ^ 2 ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := _root_.MatrixChaos.integral_frobNorm_compE_sub_le hd hQ Λ
  refine ⟨C, ?_⟩
  intro Ω mΩ P hP W hW γ hγ φ hφ x u hu N hN
  exact hC P W hW.toOriginal γ hγ φ hφ.toOriginal x u hu N hN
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
open MeasureTheory ProbabilityTheory Matrix
namespace MatrixChaos
variable {d : ℕ}
/-- `b(𝖢) := 2 σ_S² / (d + 2)`. -/
noncomputable def tensorB (d : ℕ) (σS2 : ℝ) : ℝ := 2 * σS2 / (d + 2)
/-- `b := b(Ĉ)`. -/
noncomputable def bHat (d : ℕ) : ℝ := tensorB d (1 / 2)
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
open MeasureTheory
open scoped NNReal
theorem MatrixChaos.IsSlBrownian.toOriginal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
    (h : MatrixChaos.IsSlBrownian P G σS2 σΩ2) : _root_.MatrixChaos.IsSlBrownian P G σS2 σΩ2 where
  measurable := h.measurable
  continuous := h.continuous
  zero := h.zero
  traceless := h.traceless
  gaussian := h.gaussian
  indepIncrements := h.indepIncrements
  cov := h.cov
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
  exact _root_.MatrixChaos.existsUnique_tendstoInL2_eulerProductRight hG.toOriginal T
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
variable {d : ℕ}
/-- The Euclidean norm `|v| := (v · v)^{1/2}` of a vector of `ℝ^d` (`01-statements.tex:10`). -/
noncomputable def euclidNorm (v : Fin d → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)
end MatrixChaos
end
section
open MeasureTheory
open scoped NNReal
def MatrixChaos.RootedMetricTree.toOriginal {m : ℕ} (T : MatrixChaos.RootedMetricTree m) :
    _root_.MatrixChaos.RootedMetricTree m where
  V := T.V
  finite := T.finite
  G := T.G
  isTree := T.isTree
  root := T.root
  len := T.len
  len_nonneg := T.len_nonneg
  mark := T.mark
theorem MatrixChaos.IsEdgeFamily.toOriginal {d m : ℕ} {T : MatrixChaos.RootedMetricTree m}
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀}
    {Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ}
    (h : MatrixChaos.IsEdgeFamily T P Ξ P₀ Y) :
    _root_.MatrixChaos.IsEdgeFamily T.toOriginal P Ξ P₀ Y where
  indep := h.indep
  law := h.law
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
open Classical in
/-- Theorem 3.6(ii): let `x_i`, `u_i ≥ 0`, depending on `γ ∈ (0, 1]`, satisfy (e.double.hyp),
and `𝒯` be a finite rooted metric tree whose marked vertices have the heights `λ_i` and branch
heights `λ_ij`. As `γ → 0`, `(E_{u_i}(x_i))_i → (𝐅^𝒯(v_i))_i` in law;
`E[f((E_{u_i}(x_i))_i)] → E[f((𝐅^𝒯(v_i))_i)]` for every continuous `f` of polynomial growth; and,
for `e ∈ S^{d-1}`, `(e^{-λ_i} |E_{u_i}(x_i) e|²)_i` converges jointly in law, with all its moments,
to the lognormal cascade of Proposition 2.8(iii) (the products along the paths of independent
factors `exp(2 b^{1/2} N_E - 2 b |E|)`, `N_E ≐ 𝒩(0, |E|)`). -/
theorem tendsto_integral_compE_tree (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q)
    (φ : ℝ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ γ, 0 < γ → IsCompFlow P W (fun _ => γ) (φ γ))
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
      Tendsto (fun γ => ∫ ω, f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
        Integrable (fun ω => f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i))) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => ∏ i, (Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, (Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  exact _root_.MatrixChaos.tendsto_integral_compE_tree hd hQ hW.toOriginal φ
    (fun γ hγ => (hφ γ hγ).toOriginal) hu h T.toOriginal hTh hTb hG₀.toOriginal hΞ.toOriginal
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
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
/-- The average `⨍_{Q} F(y) dy` of a matrix field over the cube
`Q = x + [-½ e^{-u}, ½ e^{-u}]^d` of side `e^{-u}` (Theorem 3.6(iii), `01-statements.tex:308`). -/
noncomputable def cellAverage (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (d * u) •
    matrixIntegral (volume.restrict {y | ∀ k, |y k - x k| ≤ Real.exp (-u) / 2}) F
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
open Classical in
/-- Theorem 3.6(iii): the assertions of (ii) hold for the averages `⨍_{Q_i} E_{u_i}(x) dx` over
the cubes `Q_i = x_i + [-½ e^{-u_i}, ½ e^{-u_i}]^d` in place of the values `E_{u_i}(x_i)`. -/
theorem tendsto_integral_cellAverage_compE_tree (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q)
    (φ : ℝ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ γ, 0 < γ → IsCompFlow P W (fun _ => γ) (φ γ))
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
      Tendsto (fun γ => ∫ ω, f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i))) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => ∏ i, (Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, (Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  exact _root_.MatrixChaos.tendsto_integral_cellAverage_compE_tree hd hQ hW.toOriginal φ
    (fun γ hγ => (hφ γ hγ).toOriginal) hu h T.toOriginal hTh hTb hG₀.toOriginal hΞ.toOriginal
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
/-- The hypothesis of Theorem 3.6(iv) (`01-statements.tex:309–310`): (e.double.hyp) with `τ(u_i)` in
place of `γ u_i` and `τ(ℓ_ij)` in place of `γ ℓ_ij`, where `τ(u) = ∫_0^u γ(r) dr`,
`γ(r) = γ / (1 + ρ e^{2γr})` and `ℓ_ij = log₊ (1 / (|x_i - x_j| ∨ e^{-u_i} ∨ e^{-u_j}))`; as
`γ → 0`, `τ(u_i) → λ_i ∈ [0, ∞)` and `τ(ℓ_ij) → λ_ij ∈ [0, ∞)`. -/
def CrossDoubleLimitHyp {m : ℕ} (x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)) (u : ℝ → Fin m → ℝ)
    (ρ : ℝ → ℝ) (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ Tendsto (fun γ => ∫ r in (0 : ℝ)..u γ i, γ / (1 + ρ γ * Real.exp (2 * γ * r)))
    (𝓝[>] 0) (𝓝 (lam i))) ∧
  ∀ i j, 0 ≤ lam₂ i j ∧
    Tendsto (fun γ => ∫ r in (0 : ℝ)..Real.posLog
        (1 / max (max ‖x γ i - x γ j‖ (Real.exp (-u γ i))) (Real.exp (-u γ j))),
        γ / (1 + ρ γ * Real.exp (2 * γ * r)))
      (𝓝[>] 0) (𝓝 (lam₂ i j))
end MatrixChaos
end
section
open Filter Topology
namespace MatrixChaos
/-- The conditions (e.tree.data) on numbers `λ_i` (`lam i`) and `λ_ij` (`lam₂ i j`):
`λ_ii = λ_i`, `0 ≤ λ_ij = λ_ji ≤ λ_i ∧ λ_j` and `λ_ik ≥ λ_ij ∧ λ_jk`. -/
def IsTreeData {m : ℕ} (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k, lam₂ i i = lam i ∧ 0 ≤ lam₂ i j ∧ lam₂ i j = lam₂ j i ∧
    lam₂ i j ≤ min (lam i) (lam j) ∧ min (lam₂ i j) (lam₂ j k) ≤ lam₂ i k
/-- Lemma 6.1(i), first assertion: the limits in (e.double.hyp) satisfy (e.tree.data). -/
theorem isTreeData_of_doubleLimitHyp {d m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : DoubleLimitHyp x u lam lam₂) :
    IsTreeData lam lam₂ :=  by
  exact _root_.MatrixChaos.isTreeData_of_doubleLimitHyp hu h
end MatrixChaos
end
section
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
/-- Theorem 3.6(iv), the first conclusion of (ii) under its hypothesis: let `R < ∞`, `ρ(γ) ≥ 0`
with `ρ e^{2γ u_i} ≤ R`, and let (e.double.hyp) hold with `τ(u_i)` in place of `γ u_i` and
`τ(ℓ_ij)` in place of `γ ℓ_ij`. Then the limits satisfy (e.tree.data). -/
theorem isTreeData_of_crossDoubleLimitHyp {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ ∧ ∀ i, ρ γ * Real.exp (2 * γ * u γ i) ≤ R)
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : CrossDoubleLimitHyp x u ρ lam lam₂) :
    IsTreeData lam lam₂ := by
  exact _root_.MatrixChaos.isTreeData_of_crossDoubleLimitHyp hu hρ h
open Classical in
/-- Theorem 3.6(iv), values: with `R`, `ρ` and the hypothesis as in
`isTreeData_of_crossDoubleLimitHyp`, let the composition chaos `E^γ` be defined with
`γ(u)^{1/2} W(du, ·)`, `γ(u) = γ / (1 + ρ e^{2γu})`, in place of `β W(du, ·)` (a flow `φ γ` of
intensity `γ(·)`), and let `𝒯` have the heights `λ_i` and branch heights `λ_ij`. Then the
conclusions of (ii) hold. -/
theorem tendsto_integral_compE_tree_cross (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {m : ℕ} {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → Fin m → ℝ} (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ ∧ ∀ i, ρ γ * Real.exp (2 * γ * u γ i) ≤ R)
    (φ : ℝ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      IsCompFlow P W (fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v))) (φ γ))
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : CrossDoubleLimitHyp x u ρ lam lam₂)
    (T : RootedMetricTree m) (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
        Integrable (fun ω => f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i))) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i => compE (φ γ) 0 (u γ i).toNNReal ω (x γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => ∏ i, (Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, (Real.exp (-lam i) *
            euclidNorm (compE (φ γ) 0 (u γ i).toNNReal ω (x γ i) *ᵥ e) ^ 2) ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  exact _root_.MatrixChaos.tendsto_integral_compE_tree_cross hd hQ hW.toOriginal hu hρ φ
    (fun γ hγ => (hφ γ hγ).toOriginal) h T.toOriginal hTh hTb hG₀.toOriginal hΞ.toOriginal
open Classical in
/-- Theorem 3.6(iv), averages: in the setting of `tendsto_integral_compE_tree_cross`, the
conclusions of (iii) hold. -/
theorem tendsto_integral_cellAverage_compE_tree_cross (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {m : ℕ}
    {x : ℝ → Fin m → EuclideanSpace ℝ (Fin d)} {u : ℝ → Fin m → ℝ}
    (hu : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 ≤ u γ i) {R : ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ρ γ ∧ ∀ i, ρ γ * Real.exp (2 * γ * u γ i) ≤ R)
    (φ : ℝ → ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ γ ∈ Set.Ioc (0 : ℝ) 1,
      IsCompFlow P W (fun v : ℝ≥0 => γ / (1 + ρ γ * Real.exp (2 * γ * v))) (φ γ))
    {lam : Fin m → ℝ} {lam₂ : Fin m → Fin m → ℝ} (h : CrossDoubleLimitHyp x u ρ lam lam₂)
    (T : RootedMetricTree m) (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ} (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀)) :
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun γ => ∫ ω, f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    (∀ f : (Fin m → Matrix (Fin d) (Fin d) ℝ) → ℝ, Continuous f →
      (∃ (C : ℝ) (k : ℕ), ∀ A, |f A| ≤ C * (1 + ∑ i, frobNorm (A i)) ^ k) →
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i))) P) ∧
      Integrable (fun ω => f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i))) P₁ ∧
      Tendsto (fun γ => ∫ ω, f (fun i =>
          cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i)) ∂P)
        (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => T.edgeProduct (fun E => Ξ E ω) (T.mark i)) ∂P₁))) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
    ∀ {Ω₂ : Type*} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
      (N : Sym2 T.V → Ω₂ → ℝ), iIndepFun (fun E : T.G.edgeSet => N E) P₂ →
      (∀ E ∈ T.G.edgeSet, HasLaw (N E) (gaussianReal 0 (T.len E).toNNReal) P₂) →
      (∀ f : (Fin m → ℝ) →ᵇ ℝ,
        Tendsto (fun γ => ∫ ω, f (fun i => Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, f (fun i => ∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ∂P₂))) ∧
      ∀ q : Fin m → ℝ, (∀ i, 0 ≤ q i) →
        (∀ γ ∈ Set.Ioc (0 : ℝ) 1, Integrable (fun ω => ∏ i, (Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ^ q i) P) ∧
        Integrable (fun ω => ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i) P₂ ∧
        Tendsto (fun γ => ∫ ω, ∏ i, (Real.exp (-lam i) * euclidNorm
            (cellAverage (compE (φ γ) 0 (u γ i).toNNReal ω) (x γ i) (u γ i) *ᵥ e) ^ 2) ^ q i ∂P)
          (𝓝[>] 0) (𝓝 (∫ ω, ∏ i, (∏ E ∈ (T.path (T.mark i)).edges.toFinset,
            Real.exp (2 * Real.sqrt (bHat d) * N E ω - 2 * bHat d * T.len E)) ^ q i ∂P₂)) := by
  exact _root_.MatrixChaos.tendsto_integral_cellAverage_compE_tree_cross hd hQ hW.toOriginal hu hρ φ
    (fun γ hγ => (hφ γ hγ).toOriginal) h T.toOriginal hTh hTb hG₀.toOriginal hΞ.toOriginal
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
/-- Proposition 3.3(i), first assertion, without stochastic integrals: equation (e.comp.flow) has a
unique solution: for `s ≤ t` and `x ∈ ℝ^d`, the Euler compositions over the dyadic partitions of
`[s, t]` converge in `L²(P)`, and the limit is unique modulo `P`-null sets. -/
theorem existsUnique_tendsto_compEulerFlow (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {g : ℝ≥0 → ℝ} (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! L : Ω →ₘ[P] EuclideanSpace ℝ (Fin d), MemLp L 2 P ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerFlow W g s t (2 ^ n) ω x - L ω) 2 P)
        atTop (𝓝 0) :=  by
  exact _root_.MatrixChaos.existsUnique_tendsto_compEulerFlow hd hQ hW.toOriginal hg hst x
end MatrixChaos
end
section
open Filter Topology
namespace MatrixChaos
/-- `01-statements.tex:147`: any numbers which satisfy (e.tree.data) are the heights and branch
heights of the marked vertices of a finite rooted metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData {m : ℕ} {lam : Fin m → ℝ}
    {lam₂ : Fin m → Fin m → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree m, T.height = lam ∧ T.branchHeight = lam₂ :=  by
  obtain ⟨T, hh, hb⟩ := _root_.MatrixChaos.exists_rootedMetricTree_of_isTreeData h
  exact ⟨⟨T.V, T.finite, T.G, T.isTree, T.root, T.len, T.len_nonneg, T.mark⟩, hh, hb⟩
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
  obtain ⟨Ω, mΩ, P, Ξ, hP, hΞ⟩ := _root_.MatrixChaos.exists_isEdgeFamily T.toOriginal Y
  exact ⟨Ω, mΩ, P, Ξ, hP, ⟨hΞ.indep, hΞ.law⟩⟩
end MatrixChaos
end
end MatrixChaosChallenge
end
