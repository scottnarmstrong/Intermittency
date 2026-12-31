module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Martingale.Basic
/-! # Path limit vocabulary for *Lagrangian intermittency* -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}


section
open Matrix
namespace MatrixChaos
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `A n → L` in `L²(P)` along the filter `l`, entrywise: every entry of `L` is in `L²(P)` and
`‖A_n(·)_ij - L(·)_ij‖_{L²(P)} → 0` for all `i, j`. -/
def TendstoInL2 {ι : Type*} (P : Measure Ω) (A : ι → Ω → Matrix (Fin d) (Fin d) ℝ)
    (l : Filter ι) (L : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun ω => A n ω i j - L ω i j) 2 P) l (𝓝 0)
/-- The increment `Δ_j := G_{(j+1)T/N} - G_{jT/N}` over the `j`-th of the `N` equal subintervals
of `[0, T]` (Proposition 2.5(iv) of [Matrix Chaos]). -/
noncomputable def meshIncrement (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0) (N j : ℕ)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  G ((j + 1) * T / N) ω - G (j * T / N) ω
/-- A finite rooted metric tree with `m` marked vertices (Definition 2.7 of [Matrix Chaos]): a finite tree
`G` on a vertex type `V`, a root, a length `len E ≥ 0` for each edge `E` (the values of `len`
off the edge set are never used), and marked vertices `mark 1, …, mark m`. -/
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
/-- Definition 2.7 of [Matrix Chaos]: `(Ξ_E)_E` are independent random matrices indexed by the edges of
`𝒯` with `Ξ_E` of the law of `Y_{|E|}`, where `Y` is a family of random matrices on
`(Ω₀, P₀)`, given modulo null sets. -/
structure IsEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  /-- The matrices of distinct edges are independent. -/
  indep : iIndepFun (fun E : T.G.edgeSet => Ξ E) P
  /-- `Ξ_E` has the law of `Y_{|E|}`. -/
  law : ∀ E ∈ T.G.edgeSet, IdentDistrib (Ξ E) (Y (T.len E).toNNReal) P P₀
/-- `G` is a centred random matrix with finite second moments: every entry is in `L²(P)` and has
mean zero. -/
def IsCentredL2 (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, MemLp (fun ω => G ω i j) 2 P ∧ ∫ ω, G ω i j ∂P = 0
/-- The second-moment tensor `T_{ijkl} = E[G_ij G_kl]` of a random matrix. -/
noncomputable def covTensor (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ) :
    Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l => ∫ ω, G ω i j * G ω k l ∂P
/-- "A centred random matrix `G` has covariance `T`": `G` is centred, square
integrable, and `E[G_ij G_kl] = T_ijkl` for all indices. -/
def HasCov (P : Measure Ω) (G : Ω → Matrix (Fin d) (Fin d) ℝ)
    (T : Fin d → Fin d → Fin d → Fin d → ℝ) : Prop :=
  IsCentredL2 P G ∧ covTensor P G = T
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
/-- Definition 2.4 of [Matrix Chaos]: `G` is a Brownian motion on `sl(d)` with covariance
`𝖢(σ_S², σ_Ω²)`: a continuous centred Gaussian process with values in `sl(d)` and independent
increments, with `G_0 = 0` and `G_t` of covariance `t 𝖢` for every `t ≥ 0`. The values `G_t` are
random variables (measurable); continuity and `tr G_t = 0` hold for every `ω`;
`G_0 = 0` holds almost surely (it is implied by the covariance at `t = 0`). -/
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
/-- The Euler product `(Id + Δ_0)(Id + Δ_1) ⋯ (Id + Δ_{N-1})`, with each new factor
multiplied on the right, as in `dF = F dG`. -/
noncomputable def eulerProductRight (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).map fun j => 1 + meshIncrement G T N j ω).prod

/-- The Brownian motion on `SL(d)` at time `T`, defined by the L² limit of the dyadic
right Euler products. Proposition 2.5(iv) of [Matrix Chaos] identifies this limit with the
solution of the Itô equation `dF = F dG`, `F₀ = Id`, used in the paper. -/
noncomputable def brownianSL {P : Measure Ω} (G : ℝ≥0 → Ω → Mat d) (T : ℝ≥0) :
    Ω →ₘ[P] Mat d :=
  Classical.epsilon (fun L : Ω →ₘ[P] Mat d ↦
    TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L)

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
the root to `v`, the edge nearest to `v` on the left; `Ξ^𝒯(o) = Id` (Definition 2.7 of [Matrix Chaos]). -/
noncomputable def edgeProduct {d : ℕ} (Ξ : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((T.path v).edges.reverse.map Ξ).prod
open Classical in
/-- The height `λ_i := ∑_{E ≺ v_i} |E|` (e.tree.heights). -/
noncomputable def height (i : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset, T.len E
end RootedMetricTree
/-- The conditions (e.tree.data) on numbers `λ_i` (`lam i`) and `λ_ij` (`lam₂ i j`):
`λ_ii = λ_i`, `0 ≤ λ_ij = λ_ji ≤ λ_i ∧ λ_j` and `λ_ik ≥ λ_ij ∧ λ_jk`. -/
def IsTreeData {m : ℕ} (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k, lam₂ i i = lam i ∧ 0 ≤ lam₂ i j ∧ lam₂ i j = lam₂ j i ∧
    lam₂ i j ≤ min (lam i) (lam j) ∧ min (lam₂ i j) (lam₂ j k) ≤ lam₂ i k
end MatrixChaos
end

/-- The time window `(f(sτ))_{a ≤ s ≤ b}`, with zero assigned to a discontinuous window. -/
def windowOf {E : Type*} [TopologicalSpace E] [Zero E] (a b τ : ℝ) (f : ℝ≥0 → E) :
    C(Set.Icc a b, E) :=
  @dite _ (Continuous (fun s : Set.Icc a b ↦ f ((s : ℝ) * τ).toNNReal))
    (Classical.propDecidable _) (fun h ↦ ⟨_, h⟩) (fun _ ↦ 0)

/-- The Borel σ-algebra on continuous real paths. -/
instance instMeasurableSpaceRealPath : MeasurableSpace C(ℝ≥0, ℝ) := borel _

/-- A standard real Brownian law on continuous paths. -/
def IsRealWiener (W : Measure C(ℝ≥0, ℝ)) : Prop :=
  IsProbabilityMeasure W ∧ IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) ↦ w t) W

/-- The closed form for `𝔤_p = E|√2 Z|^p`. -/
def gaussAbsMoment (p : ℝ) : ℝ :=
  (2 : ℝ) ^ p * (Real.sqrt Real.pi)⁻¹ * Real.Gamma ((p + 1) / 2)

/-- The normalized slope-averaged increment moment. -/
def lagLawFlatness (P : Measure (Env d)) (ν p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  lagAvg .inc P ν p m n / lagAvg .inc P ν 2 m n ^ (p / 2)


end
end IntermittencyChallenge
end
