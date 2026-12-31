module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-! # Sampling and limit observables for IF-D -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace IFD

/-- A sampling tree with outer scale `m` and vertex set `𝔙 = Fin V` (Definition 3.1).
The rooted tree is the parent map (`parent root = root`, every vertex reaches the root). The rule of
a vertex `w ≠ root` is `addr w = none` (uniform) or `addr w = some a` (prescribed, with address
`a_w = 3^{s(w)} a`, `a ∈ 𝒞_{s(w)}(□_{s(v)})`, `v` the parent). The root's cell is uniform in
`𝒞_{s(root)}(□_{m−2})`, recorded as `addr root = none`. -/
structure SamplingTree (d V : ℕ) where
  /-- The outer scale `m`. -/
  outer : ℤ
  /-- The root. -/
  root : Fin V
  /-- The parent of a vertex (`parent root = root`). -/
  parent : Fin V → Fin V
  parent_root : parent root = root
  reach_root : ∀ v, ∃ k : ℕ, parent^[k] v = root
  /-- The scales `s(v)`. -/
  scale : Fin V → ℤ
  scale_le : ∀ v, scale v ≤ outer - 2
  scale_lt : ∀ w, w ≠ root → scale w < scale (parent w)
  /-- The rules: `none` uniform, `some a` prescribed with address `3^{s(w)} a`. -/
  addr : Fin V → Option (Fin d → ℤ)
  addr_root : addr root = none
  addr_mem : ∀ w a, addr w = some a → a ∈ cells d (scale w) (scale (parent w))
  addr_sibling : ∀ w w', w ≠ root → w' ≠ root → parent w = parent w' → addr w = addr w'
  addr_parent : ∀ w a, addr w = some a → parent w = root ∨ addr (parent w) = none

namespace SamplingTree
variable {V : ℕ}

/-- The buffer `K₁ = max {s(v) − s(w) : w prescribed, v its parent}` (`0` if no rule is
prescribed). -/
def buffer (S : SamplingTree d V) : ℕ :=
  (Finset.univ.filter fun w ↦ (S.addr w).isSome).sup fun w ↦
    (S.scale (S.parent w) - S.scale w).toNat

open Classical in
/-- The probability of the cell `Q_v = 3^{s(v)} q_v + □_{s(v)}` given the cells of the other
vertices (Definition 3.1): uniform in `𝒞_{s(root)}(□_{m−2})` at the root; for `w ≠ root` with parent
`v`, uniform in `𝒞_{s(w)}(Q_v)` (probability `3^{−d(s(v)−s(w))}`) or the prescribed cell
`y + a_w + □_{s(w)}`, `y = 3^{s(v)} q_v`. -/
def kernel (S : SamplingTree d V) (q : Fin V → Fin d → ℤ) (w : Fin V) : ℝ≥0∞ :=
  if w = S.root then
    (if q w ∈ cells d (S.scale w) (S.outer - 2) then
      ((Nat.card (cells d (S.scale w) (S.outer - 2)) : ℝ≥0∞)⁻¹) else 0)
  else
    match S.addr w with
    | none =>
      if q w - (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w) ∈
          cells d (S.scale w) (S.scale (S.parent w)) then
        (3 : ℝ≥0∞)⁻¹ ^ (d * (S.scale (S.parent w) - S.scale w).toNat) else 0
    | some a =>
      if q w = (3 : ℤ) ^ (S.scale (S.parent w) - S.scale w).toNat • q (S.parent w) + a then 1
      else 0

/-- The law of the sampled cells (Definition 3.1): `π` is a law on the families `(q_v)_v`, the cell
of `v` being `3^{s(v)} q_v + □_{s(v)}`, with `π{q} = ∏_v kernel q v` (the cells of the children
of a vertex are conditionally independent given the cells of the vertices not below them). -/
def IsSamplingLaw (S : SamplingTree d V) (π : PMF (Fin V → Fin d → ℤ)) : Prop :=
  ∀ q, π q = ∏ w, S.kernel q w

end SamplingTree

/-- A finite rooted metric tree with `m` marked vertices ([*Matrix multiplicative chaos*, Definition
2.7]): a finite tree `G` on a vertex type `V`, a root, a length `len E ≥ 0` for each edge `E` (the
values of `len` off the edge set are never used), and marked vertices `mark 1, …, mark m`. -/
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

namespace RootedMetricTree
variable {m : ℕ} (T : RootedMetricTree m)

/-- The path from the root to `v`, chosen from the proved uniqueness statement
`SimpleGraph.IsTree.existsUnique_path`. -/
noncomputable def path (v : T.V) : T.G.Walk T.root v :=
  (T.isTree.existsUnique_path T.root v).exists.choose

/-- `E ≺ v`: the edge `E` lies on the path from the root to `v`. -/
def Prec (E : Sym2 T.V) (v : T.V) : Prop := E ∈ (T.path v).edges

open Classical in
/-- The height `λ_i := ∑_{E ≺ v_i} |E|` [*Matrix multiplicative chaos*, e.tree.heights]. -/
noncomputable def height (i : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset, T.len E

open Classical in
/-- The branch height `λ_ij := ∑_{E ≺ v_i, E ≺ v_j} |E|` [*Matrix multiplicative chaos*,
e.tree.heights]. -/
noncomputable def branchHeight (i j : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset ∩ (T.path (T.mark j)).edges.toFinset, T.len E

/-- The ordered product `Ξ^𝒯(v) := Ξ_{E_r} ⋯ Ξ_{E_2} Ξ_{E_1}` along the path `E_1, …, E_r` from
the root to `v`, the edge nearest to `v` on the left; `Ξ^𝒯(o) = Id` ([*Matrix multiplicative chaos*,
Definition 2.7]). -/
noncomputable def edgeProduct {d : ℕ} (Ξ : Sym2 T.V → Matrix (Fin d) (Fin d) ℝ) (v : T.V) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((T.path v).edges.reverse.map Ξ).prod

end RootedMetricTree

/-- The conditions (e.tree.data) on numbers `λ_i` (`lam i`) and `λ_ij` (`lam₂ i j`):
`λ_ii = λ_i`, `0 ≤ λ_ij = λ_ji ≤ λ_i ∧ λ_j` and `λ_ik ≥ λ_ij ∧ λ_jk`. -/
def IsTreeData {m : ℕ} (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k, lam₂ i i = lam i ∧ 0 ≤ lam₂ i j ∧ lam₂ i j = lam₂ j i ∧
    lam₂ i j ≤ min (lam i) (lam j) ∧ min (lam₂ i j) (lam₂ j k) ≤ lam₂ i k

section
variable {Ω : Type*} [MeasurableSpace Ω]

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

/-- `λ_S := 2 d σ_S² / ((d - 1)(d + 2))` [*Matrix multiplicative chaos*, e.tensor]. -/
noncomputable def lambdaS (d : ℕ) (σS2 : ℝ) : ℝ := 2 * d * σS2 / ((d - 1) * (d + 2))

/-- `λ_Ω := 2 σ_Ω² / (d - 1)` [*Matrix multiplicative chaos*, e.tensor]. -/
noncomputable def lambdaOmega (d : ℕ) (σΩ2 : ℝ) : ℝ := 2 * σΩ2 / (d - 1)

/-- The isotropic tensor `𝖢(σ_S², σ_Ω²)` of [*Matrix multiplicative chaos*, e.tensor], with the
Kronecker deltas written as `if`-expressions. -/
noncomputable def isoTensor (d : ℕ) (σS2 σΩ2 : ℝ) (i j k l : Fin d) : ℝ :=
  (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
    + (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (if i = l then 1 else 0)
      * (if j = k then 1 else 0)
    - lambdaS d σS2 / d * (if i = j then 1 else 0) * (if k = l then 1 else 0)

/-- [*Matrix multiplicative chaos*, Definition 2.4]: `G` is a Brownian motion on `sl(d)` with
covariance `𝖢(σ_S², σ_Ω²)`: a continuous centred Gaussian process with values in `sl(d)` and
independent increments, with `G_0 = 0` and `G_t` of covariance `t 𝖢` for every `t ≥ 0`. The values
`G_t` are random variables (measurable); continuity and `tr G_t = 0` hold for every `ω`;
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

/-- `A n → L` in `L²(P)` along the filter `l`, entrywise: every entry of `L` is in `L²(P)` and
`‖A_n(·)_ij - L(·)_ij‖_{L²(P)} → 0` for all `i, j`. -/
def TendstoInL2 {ι : Type*} (P : Measure Ω) (A : ι → Ω → Matrix (Fin d) (Fin d) ℝ)
    (l : Filter ι) (L : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun ω => A n ω i j - L ω i j) 2 P) l (𝓝 0)

/-- The increment `Δ_j := G_{(j+1)T/N} - G_{jT/N}` over the `j`-th of the `N` equal subintervals
of `[0, T]` ([*Matrix multiplicative chaos*, Proposition 2.5(iv)]). -/
noncomputable def meshIncrement (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0) (N j : ℕ)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  G ((j + 1) * T / N) ω - G (j * T / N) ω

/-- The Euler product `(Id + Δ_0)(Id + Δ_1) ⋯ (Id + Δ_{N-1})`, the factors in the opposite order
(the order of `d𝐅 = 𝐅 d𝐆`). -/
noncomputable def eulerProductRight (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).map fun j => 1 + meshIncrement G T N j ω).prod

/-- The Brownian flow on `SL(d)` driven by `G` with the covariance of *Matrix multiplicative chaos*. -/
def brownianSL (P : Measure Ω) (G : ℝ≥0 → Ω → Mat d) (t : ℝ≥0) : Ω →ₘ[P] Mat d :=
  Classical.epsilon fun L : Ω →ₘ[P] Mat d ↦
    TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G t (2 ^ n)) atTop L

end

/-- [*Matrix multiplicative chaos*, Definition 2.7]: `(Ξ_E)_E` are independent random matrices
indexed by the edges of `𝒯` with `Ξ_E` of the law of `Y_{|E|}`, where `Y` is a family of random
matrices on `(Ω₀, P₀)`, given modulo null sets. -/
structure IsEdgeFamily {m : ℕ} (T : RootedMetricTree m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ξ : Sym2 T.V → Ω → Matrix (Fin d) (Fin d) ℝ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  /-- The matrices of distinct edges are independent. -/
  indep : iIndepFun (fun E : T.G.edgeSet => Ξ E) P
  /-- `Ξ_E` has the law of `Y_{|E|}`. -/
  law : ∀ E ∈ T.G.edgeSet, IdentDistrib (Ξ E) (Y (T.len E).toNNReal) P P₀

/-- `b_k := k (d - k) / ((d - 1)(d + 2))` [*Matrix multiplicative chaos*, e.akbk], for `0 ≤ k ≤ d`. -/
noncomputable def bK (d k : ℕ) : ℝ := k * ((d : ℝ) - k) / ((d - 1) * (d + 2))

/-- `h` is a spherical harmonic of degree `j` on `S^{d-1}`: it agrees on the unit sphere with a
polynomial `Q` which is homogeneous of degree `j` and harmonic (`∑_i ∂_i² Q = 0`). -/
def IsSphericalHarmonic (j : ℕ) (h : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ Q : MvPolynomial (Fin d) ℝ, Q.IsHomogeneous j ∧
    ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) = 0 ∧
    ∀ y : Fin d → ℝ, y ⬝ᵥ y = 1 → h y = MvPolynomial.eval y Q

/-- The function `g(y) := |y|^p h(y / |y|)` of [*Matrix multiplicative chaos*, Proposition 2.10]. -/
noncomputable def radialHarmonic (p : ℝ) (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  vnorm y ^ p * h ((vnorm y)⁻¹ • y)

/-- `A_d(p, j) := p (p + d) / (2 (d + 2)) - (d + 1) j (j + d - 2) / (2 (d - 1)(d + 2))`
[*Matrix multiplicative chaos*, e.angular.eig]. -/
noncomputable def angularEigenvalue (d : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  p * (p + d) / (2 * ((d : ℝ) + 2)) -
    ((d : ℝ) + 1) * j * ((j : ℝ) + d - 2) / (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2))
 
/-- The matrix of a genealogical cell at nonnegative viscosity. -/
def genealogyMatrix (ν : ℝ) (m : ℤ) (c : Vec d) (n : ℤ) (ω : Env d) : Mat d :=
  if 0 < ν then cellMatrix ν m (cube c n) ω else inviscidCellMatrix m c n ω

/-- The signed scalar projection of the energy measure is nonnegative almost surely.
Its total variation represents `e · M_{γ,m} e`. -/
def projectedEnergy (μ : VectorMeasure (Vec d) (Mat d)) (e : Vec d) : Measure (Vec d) :=
  SignedMeasure.totalVariation (μ.mapRange
    ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
      (AddMonoidHom.mulRight (Matrix.vecMulVec e e)))
    (continuous_id.mul continuous_const).matrix_trace)

/-- The product mass of a test set in the pair-dissipation observable. At positive
viscosity the product mass is integrated with its product density. -/
def pairEnergy (P : Measure (Env d)) (μ : Env d → VectorMeasure (Vec d) (Mat d))
    (ν : ℝ) (m : ℤ) (e : Vec d) (ω : Env d) (A : Set (Vec d × Vec d)) : ℝ :=
  if 0 < ν then
    let f := fun x ↦ (effectiveDiffusivity P ν m)⁻¹ *
      (ν * vnorm ((solution (cube 0 m) (coeffField ν m ω) e).2 x) ^ 2)
    ∫ z in A, f z.1 * f z.2
  else ((projectedEnergy (μ ω) e).prod (projectedEnergy (μ ω) e) A).toReal

end IFD

end
end IntermittencyChallenge
end
