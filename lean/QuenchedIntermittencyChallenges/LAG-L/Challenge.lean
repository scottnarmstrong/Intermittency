module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Compact
/-! # Lagrangian intermittency and refined similarity in self-similar random incompressible flows

*Lagrangian intermittency*, the law along the path. The law of the shells, elliptic solutions and cutoff diffusion use
compact Mathlib definitions because the library's vocabulary would exceed the 1,000-line limit. `lagExpect` averages
over the shells, the uniform starting point in the central cube and the conditional diffusion law. The integrands,
including the indicators used for convergence in probability, agree almost surely with measurable functions, so the
lower integrals give the stated expectations. Bounded continuous tests express convergence in law. The Brownian matrix
and tree definitions follow the *Matrix multiplicative chaos* Challenges.

* `tendsto_law_path` gives Theorem 3.18 (t.L): continuous dissipation windows, the triple in (a),
  both uniform errors in (b), and the joint limit (e.L.law). The limit `W(2s)` has the law of
  `√2 W(s)` by Brownian scaling.
* `tendsto_law_mixture` gives Corollary 3.19 (c.L.mixture): the three marginals and the lognormal
  law in (a), the three moments in (b), and the three fixed-slope limits, three slope averages,
  normalized moment ratio and flatness in (c).
* `tendsto_refined_similarity_law` gives Corollary 3.20 (c.L.similarity): continuous windows,
  vanishing probability of zero initial dissipation, the joint window law and the joint law at time one.
* `tendsto_increments_tree` gives Theorem 3.21 (t.L.tree): tree data, the full-cube and central-cube
  laws in (a) and (b), the mixed and marginal moments, and the two-increment ratio.

The well-posedness targets justify the Dirichlet, diffusivity, diffusion, Wiener, and matrix
Brownian definitions.
The existence targets supply shell models for sufficiently small c* and limiting Brownian and tree laws.
The shell series has value zero where it diverges. Epsilon choices are arbitrary where their
predicates are unsatisfied. `windowOf` uses zero on discontinuous windows. The starting cell
is selected by rounding, on the eventual scale range `n ≤ m - 2` and away from cell boundaries.
The later-time cell matrix is zero outside the open central cells. The statements concern the
paper's fixed slopes and deterministic waiting multipliers. The random-slope extension requires
a separate argument, and Remark 3.22's random waiting times are outside the formalized scope.
The cutoff diffusion is defined for γ ≤ 1/32. Since γ tends to zero, the sequence may be
reindexed after dropping finitely many terms to meet that bound.

`LAG-L.Solution` proves the targets using the bridges and the library theorems.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

/-! ### A. Vectors, matrices and cubes -/

/-- Points and vectors of `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Real `d × d` matrices. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Euclidean norm `|x|`. -/
def vnorm (x : Vec d) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖

/-- The operator norm `|A|` for the Euclidean norm. -/
def opNorm (A : Mat d) : ℝ := ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖

/-- The open cube `x + □_l`, `□_l = (-3^l/2, 3^l/2)^d`. -/
def cube (x : Vec d) (l : ℤ) : Set (Vec d) := {y | ∀ i, |y i - x i| < (3 : ℝ) ^ l / 2}

/-- The lattice point `3^n z`. -/
def latticePt (n : ℤ) (z : Fin d → ℤ) : Vec d := fun i ↦ (3 : ℝ) ^ n * z i

/-- The indices `z` of the cells `3^n z + □_n` with centre `3^n z ∈ 3^n ℤ^d ∩ □_k`. -/
def cells (d : ℕ) (n k : ℤ) : Set (Fin d → ℤ) := {z | latticePt n z ∈ cube 0 k}

/-! ### B. The shell model in Assumptions 2.1 and 2.2 of [AZ] -/

/-- The space `𝒥 = C²(ℝ^d; ℝ^{d×d}_skew)` of shells. -/
structure Shell (d : ℕ) where
  /-- The matrix field. -/
  toFun : Vec d → Mat d
  contDiff : ContDiff ℝ 2 toFun
  skew : ∀ x, (toFun x)ᵀ = -toFun x

instance : CoeFun (Shell d) fun _ ↦ Vec d → Mat d := ⟨Shell.toFun⟩

/-- The σ-algebra of `𝒥` generated by the point evaluations `j ↦ j(x)`; it is the Borel σ-algebra of
the topology of locally uniform convergence of `j`, `∇j` and `∇²j`. -/
instance instMeasurableSpaceShell : MeasurableSpace (Shell d) :=
  MeasurableSpace.comap Shell.toFun MeasurableSpace.pi

/-- The sample space `Ω = 𝒥^ℤ`; `ω k` is the shell `𝐣_k`. -/
abbrev Env (d : ℕ) := ℤ → Shell d

/-- The translation `τ_y j = j(· + y)`. -/
def Shell.translate (y : Vec d) (j : Shell d) : Shell d :=
  ⟨fun x ↦ j (x + y), j.contDiff.comp (contDiff_id.add contDiff_const), fun x ↦ j.skew (x + y)⟩

/-- `sup_{□_0} |j| + √d sup_{□_0} |∇j| + d sup_{□_0} |∇²j|`, with the operator norm of matrices and
the induced norms `|∇j| = sup |Dj(v)|`, `|∇²j| = sup |D²j(u, v)|` over `|u| ≤ 1`, `|v| ≤ 1`. -/
def c2Norm (j : Shell d) : ℝ≥0∞ :=
  (⨆ x ∈ cube (0 : Vec d) 0, ENNReal.ofReal (opNorm (j x))) +
  ENNReal.ofReal √d * (⨆ x ∈ cube (0 : Vec d) 0, ⨆ v : {v : Vec d // vnorm v ≤ 1},
    ENNReal.ofReal (opNorm (fderiv ℝ j x v.1))) +
  d * ⨆ x ∈ cube (0 : Vec d) 0, ⨆ u : {v : Vec d // vnorm v ≤ 1}, ⨆ v : {v : Vec d // vnorm v ≤ 1},
    ENNReal.ofReal (opNorm (fderiv ℝ (fderiv ℝ j) x u.1 v.1))

/-- A signed permutation matrix. -/
def IsSignedPermutation (S : Mat d) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i j, S i j = if i = σ j then s j else 0

/-- For a law `μ` on `𝒥`: `f ∈ L²(μ)` has the gradient `g ∈ L²(μ; ℝ^d)`,
`g_i = ∂_i f = lim_{t → 0} t⁻¹ (f ∘ τ_{t e_i} - f)` in `L²(μ)`. -/
def HasGradient (μ : Measure (Shell d)) (f : Shell d → ℝ) (g : Shell d → Vec d) : Prop :=
  MemLp f 2 μ ∧ ∀ i, MemLp (fun j ↦ g j i) 2 μ ∧
    Tendsto (fun t : ℝ ↦ eLpNorm
      (fun j ↦ t⁻¹ * (f (j.translate (t • Pi.single i 1)) - f j) - g j i) 2 μ) (𝓝[≠] 0) (𝓝 0)

/-- `g = Π_pot F` in `L²(μ; ℝ^d)`: `g` is an `L²`-limit of gradients, and `F - g` is orthogonal to
every gradient. -/
def IsPotentialPart (μ : Measure (Shell d)) (F g : Shell d → Vec d) : Prop :=
  (∃ (f : ℕ → Shell d → ℝ) (G : ℕ → Shell d → Vec d), (∀ n, HasGradient μ (f n) (G n)) ∧
    ∀ i, MemLp (fun j ↦ g j i) 2 μ ∧
      Tendsto (fun n ↦ eLpNorm (fun j ↦ G n j i - g j i) 2 μ) atTop (𝓝 0)) ∧
  ∀ f G, HasGradient μ f G → ∫ j, (F j - g j) ⬝ᵥ G j ∂μ = 0

/-- Assumption 2.1 of [AZ] for the law `P` of the shells, with the parameters `γ` and `c*`.
Laws of random fields are compared on `Vec d → Mat d` with the product σ-algebra. -/
structure IsShellModel (P : Measure (Env d)) (γ cstar : ℝ) : Prop where
  /-- `P` is a probability law. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- (i) The shells are independent. -/
  indep : iIndepFun (fun (k : ℤ) (ω : Env d) ↦ ω k) P
  /-- (i) `𝐣_k` has the law of `3^{γk} 𝐣_0(3^{-k} ·)`. -/
  scaling : ∀ k : ℤ, P.map (fun ω ↦ (ω k).1) =
    P.map fun ω x ↦ (3 : ℝ) ^ (γ * k) • ω 0 ((3 : ℝ) ^ (-k) • x)
  /-- (ii) `𝐣_0(x)` is integrable with mean zero (entrywise). -/
  mean_zero : ∀ x i k, Integrable (fun ω ↦ ω 0 x i k) P ∧ ∫ ω, ω 0 x i k ∂P = 0
  /-- (ii) `τ_y 𝐣_0` has the law of `𝐣_0`. -/
  stationary : ∀ y, P.map (fun ω x ↦ ω 0 (x + y)) = P.map fun ω ↦ (ω 0).1
  /-- (ii) Range of dependence `√d`. -/
  range_dependence : ∀ U U' : Set (Vec d), MeasurableSet U → MeasurableSet U' →
    (∀ x ∈ U, ∀ x' ∈ U', √d ≤ vnorm (x - x')) →
      Indep (⨆ x ∈ U, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance)
        (⨆ x ∈ U', MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance) P
  /-- (iii) Gaussian tails. -/
  tail : ∀ t : ℝ, 1 ≤ t →
    P {ω | ENNReal.ofReal t < c2Norm (ω 0)} ≤ ENNReal.ofReal (Real.exp (-t ^ 2))
  /-- (iv) The symmetries: signed permutations, and `𝐣 ↦ -𝐣`. -/
  symm : ∀ S : Mat d, IsSignedPermutation S →
    P.map (fun ω k x ↦ Sᵀ * ω k (S *ᵥ x) * S) = P.map fun ω k ↦ (ω k).1
  neg : P.map (fun ω k x ↦ -ω k x) = P.map fun ω k ↦ (ω k).1
  /-- (v) `E |Π_pot(𝐣_0(0) ξ)|² = c* log 3` for every unit vector `ξ`. -/
  normalization : ∀ ξ : Vec d, vnorm ξ = 1 → ∃ g : Shell d → Vec d,
    IsPotentialPart (P.map fun ω ↦ ω 0) (fun j ↦ j 0 *ᵥ ξ) g ∧
      ∫ ω, vnorm (g (ω 0)) ^ 2 ∂P = cstar * Real.log 3

/-- Assumption 2.2 of [AZ]: for every `R ∈ O(d)`, `x ↦ R 𝐣_0(Rᵗx) Rᵗ` has the law of `𝐣_0`. -/
def IsRotationInvariant (P : Measure (Env d)) : Prop :=
  ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
    P.map (fun ω x ↦ R * ω 0 (Rᵀ *ᵥ x) * Rᵀ) = P.map fun ω ↦ (ω 0).1

/-- The coefficient field `𝐚_m = ν I + 𝐤_m`, `𝐤_m = ∑_{k ≤ m} 𝐣_k`. The series converges almost
surely at every point (`ae_summable_shells`); the exceptional set is null. -/
def coeffField (ν : ℝ) (m : ℤ) (ω : Env d) (x : Vec d) : Mat d :=
  ν • (1 : Mat d) + ∑' r : ℕ, ω (m - r) x

/-! ### C. The Dirichlet problem -/

/-- `φ ∈ C_c^∞(U)`. -/
def IsTest (U : Set (Vec d)) (φ : Vec d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- The gradient of a smooth function. -/
def grad (φ : Vec d → ℝ) (x : Vec d) : Vec d := fun i ↦ fderiv ℝ φ x (Pi.single i 1)

/-- `w ∈ H¹₀(U)` with the weak gradient `Dw`: they are the limits in `L²(U)` of some
`φ_n ∈ C_c^∞(U)` and of `∇φ_n`. -/
def IsH10 (U : Set (Vec d)) (w : Vec d → ℝ) (Dw : Vec d → Vec d) : Prop :=
  MemLp w 2 (volume.restrict U) ∧ (∀ i, MemLp (fun x ↦ Dw x i) 2 (volume.restrict U)) ∧
  ∃ φ : ℕ → Vec d → ℝ, (∀ n, IsTest U (φ n)) ∧
    Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - w x) 2 (volume.restrict U)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n ↦ eLpNorm (fun x ↦ grad (φ n) x i - Dw x i) 2 (volume.restrict U))
      atTop (𝓝 0)

/-- `s = (u, ∇u)`, where `u ∈ ξ·x + H¹₀(U)` is a weak solution of `-∇·a∇u = 0` in `U`. -/
def IsSolution (U : Set (Vec d)) (a : Vec d → Mat d) (ξ : Vec d)
    (s : (Vec d → ℝ) × (Vec d → Vec d)) : Prop :=
  IsH10 U (fun x ↦ s.1 x - ξ ⬝ᵥ x) (fun x ↦ s.2 x - ξ) ∧
    ∀ φ, IsTest U φ → ∫ x in U, (a x *ᵥ s.2 x) ⬝ᵥ grad φ x = 0

/-- The solution `(u, ∇u)` of the Dirichlet problem `-∇·a∇u = 0` in `U`, `u ∈ ξ·x + H¹₀(U)`; it
exists and is unique up to null sets for the fields of the model (`solution_wellPosed`). -/
def solution (U : Set (Vec d)) (a : Vec d → Mat d) (ξ : Vec d) :
    (Vec d → ℝ) × (Vec d → Vec d) :=
  Classical.epsilon (IsSolution U a ξ)

/-- `ϱ_m = ν² γ / (c* 3^{2γm})`. -/
def molecularRatio (ν γ cstar : ℝ) (m : ℤ) : ℝ := ν ^ 2 * γ / (cstar * (3 : ℝ) ^ (2 * γ * m))

/-- `A_d(p) = p(p + d) / (2(d + 2))`. -/
def growthExponent (d : ℕ) (p : ℝ) : ℝ := p * (p + d) / (2 * (d + 2))

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

/-! ### D. Cell matrices, energies and the effective diffusivity (IF, LAG, QI) -/

/-- `J_m(x)`: the matrix whose `k`-th column is `∇u_m[e_k](x)`, `u_m[ξ]` the solution in `□_m` for
the field `𝐚_m` with the boundary values `ξ·x`. -/
def gradMatrix (ν : ℝ) (m : ℤ) (ω : Env d) (x : Vec d) : Mat d :=
  Matrix.of fun i k ↦ (solution (cube 0 m) (coeffField ν m ω) (Pi.single k 1)).2 x i

/-- `𝔹_Q = ⨍_Q J_m`. -/
def cellMatrix (ν : ℝ) (m : ℤ) (Q : Set (Vec d)) (ω : Env d) : Mat d :=
  Matrix.of fun i k ↦ ⨍ x in Q, gradMatrix ν m ω x i k

/-- `s = σ̄_m(ν)`, the effective diffusivity of `𝐚_m`: for every unit vector `ξ`, the mean energy of
the Dirichlet problem for `𝐚_m` in `□_L` with the boundary values `ξ·x` converges to `s`. -/
def IsEffectiveDiffusivity (P : Measure (Env d)) (ν : ℝ) (m : ℤ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ ξ : Vec d, vnorm ξ = 1 → Tendsto (fun L : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
    (⨍ x in cube 0 L, ν * vnorm ((solution (cube 0 L) (coeffField ν m ω) ξ).2 x) ^ 2) ∂P)
    atTop (𝓝 (ENNReal.ofReal s))

/-- The effective diffusivity `σ̄_m(ν)` of `𝐚_m` (`existsUnique_effectiveDiffusivity`). -/
def effectiveDiffusivity (P : Measure (Env d)) (ν : ℝ) (m : ℤ) : ℝ :=
  Classical.epsilon (IsEffectiveDiffusivity P ν m)

/-- `𝕐_Q = (ν / σ̄_m) ⨍_Q J_mᵗ J_m`. -/
def energyTensor (P : Measure (Env d)) (ν : ℝ) (m : ℤ) (Q : Set (Vec d)) (ω : Env d) : Mat d :=
  (ν / effectiveDiffusivity P ν m) • Matrix.of fun i k ↦
    ⨍ x in Q, ((gradMatrix ν m ω x)ᵀ * gradMatrix ν m ω x) i k

/-- The height `H_m(l) = ½ log ((ϱ_{l+2} + 3^{2γ(m-l-2)}) / (ϱ_{l+2} + 1))`, `l ≤ m - 2`. -/
def height (ν γ cstar : ℝ) (m l : ℤ) : ℝ :=
  1 / 2 * Real.log ((molecularRatio ν γ cstar (l + 2) + (3 : ℝ) ^ (2 * γ * (m - l - 2))) /
    (1 + molecularRatio ν γ cstar (l + 2)))

/-! ### E. The inviscid limit (IF, QI) -/

/-! ### F. The sphere, cells and scales (IF, LAG, QI) -/

/-- The uniform probability measure `σ` on the unit sphere `𝕊^{d-1}`. -/
def sphereProb (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- The index of the cell `3^n z + □_n` containing `x`: `z_i` is the integer nearest to `3^{-n} x_i`
(`x` almost every point). -/
def cellOf (n : ℤ) (x : Vec d) : Fin d → ℤ := fun i ↦ round (x i / (3 : ℝ) ^ n)

/-! ### I. Paths and the diffusion (LAG) -/

/-- The path space `C([0, ∞); ℝ^d)`, with its Borel σ-algebra. -/
abbrev Path (d : ℕ) := C(ℝ≥0, Vec d)

instance instMeasurableSpacePath : MeasurableSpace (Path d) := borel _

/-- The exit time `T(U) = inf {t : X_t ∉ U}`. -/
def exitTime (U : Set (Vec d)) (w : Path d) : ℝ≥0∞ := sInf {s | ∃ t : ℝ≥0, s = t ∧ w t ∉ U}

/-- `A ∈ ℱ_t`, the σ-algebra generated by `X_s`, `s ≤ t`. -/
def InPast (t : ℝ≥0) (A : Set (Path d)) : Prop :=
  MeasurableSet[⨆ s ∈ Set.Iic t, MeasurableSpace.comap (fun w : Path d ↦ w s) inferInstance] A

theorem continuous_path_shift (w : Path d) (s : ℝ≥0) : Continuous (fun t ↦ w (s + t)) := by
  fun_prop

/-- `L x` is the law of a strong Markov process started at `x`: on `{τ < ∞}`, for a stopping time
`τ`, the law of `(X_{τ+t})_t` given `ℱ_τ` is `L X_τ`. -/
def IsStrongMarkov (L : Vec d → Measure (Path d)) : Prop :=
  Measurable L ∧ (∀ x, IsProbabilityMeasure (L x) ∧ ∀ᵐ w ∂L x, w 0 = x) ∧
  ∀ (x : Vec d) (τ : Path d → ℝ≥0∞) (A : Set (Path d)), MeasurableSet A →
    (∀ t : ℝ≥0, InPast t {w | τ w ≤ t}) → (∀ t : ℝ≥0, InPast t (A ∩ {w | τ w ≤ t})) →
    ((L x).restrict (A ∩ {w | τ w < ⊤})).map
        (fun w ↦ (⟨fun t ↦ w ((τ w).toNNReal + t), continuous_path_shift w (τ w).toNNReal⟩ : Path d)) =
      ((L x).restrict (A ∩ {w | τ w < ⊤})).bind fun w ↦ L (w (τ w).toNNReal)

/-- The family `L` of path laws is the diffusion with the generator `∇·a∇`: it is strong Markov,
and for every open cube `Q`, `λ ≥ 0` and bounded `f ∈ C(Q)`, the expected exit times are finite and
the function `v(x) = E^x ∫_0^{T(Q)} e^{-λt} f(X_t) dt` (`v = 0` off `Q`) is continuous and is a weak
solution in `H¹₀(Q)` of `λv - ∇·a∇v = f`. -/
def IsDiffusion (a : Vec d → Mat d) (L : Vec d → Measure (Path d)) : Prop :=
  IsStrongMarkov L ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
    let Q : Set (Vec d) := {x | ∀ i, |x i - z i| < r / 2}
    (∀ x ∈ Q, ∫⁻ w, exitTime Q w ∂L x < ⊤) ∧
    ∀ (lam : ℝ) (f : Vec d → ℝ), 0 ≤ lam → ContinuousOn f Q → (∃ C, ∀ x ∈ Q, |f x| ≤ C) →
      let v : Vec d → ℝ := Q.indicator fun x ↦ ∫ w, (∫ t in {t : ℝ | 0 ≤ t ∧
        ENNReal.ofReal t < exitTime Q w}, Real.exp (-lam * t) * f (w t.toNNReal)) ∂L x
      Continuous v ∧ ∃ Dv, IsH10 Q v Dv ∧ ∀ φ, IsTest Q φ →
        ∫ x in Q, (lam * v x - f x) * φ x + (a x *ᵥ Dv x) ⬝ᵥ grad φ x = 0

/-- The cutoff diffusion: `P^x_ω`, with the generator `∇·𝐚_m∇` (`existsUnique_diffusion`). -/
def diffusion (ν : ℝ) (m : ℤ) (ω : Env d) : Vec d → Measure (Path d) :=
  Classical.epsilon (IsDiffusion (coeffField ν m ω))

/-- `u = u_m[ξ]`, continuous on `□̄_m` and extended by `ξ·x`. -/
def IsContinuousSolution (ν : ℝ) (m : ℤ) (ξ : Vec d) (ω : Env d) (u : Vec d → ℝ) : Prop :=
  Continuous u ∧ (∀ x, x ∉ cube 0 m → u x = ξ ⬝ᵥ x) ∧
    ∃ Du, IsSolution (cube 0 m) (coeffField ν m ω) ξ (u, Du)

-- Preserve the name of the shared nonemptiness proof used by the continuous solution.
set_option linter.auxLemma false in
theorem inviscidSolution._proof_1 {d : ℕ} : Nonempty ((a : Vec d) → ℝ) :=
  @Pi.instNonempty (Vec d) (fun _ ↦ ℝ) (fun _ ↦ @instNonemptyOfInhabited ℝ Real.instInhabited)

set_option linter.auxLemma false in
/-- The continuous solution `u_m[ξ]` (`existsUnique_continuousSolution_of_le_one_div_32`). -/
def continuousSolution (ν : ℝ) (m : ℤ) (ξ : Vec d) (ω : Env d) : Vec d → ℝ :=
  @Classical.epsilon _ inviscidSolution._proof_1 (IsContinuousSolution ν m ξ ω)

/-- `t ∧ T(U)`. -/
def stoppedTime (U : Set (Vec d)) (t : ℝ≥0) (w : Path d) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (exitTime U w)).toNNReal

/-- `𝖬_t = u(X_{t ∧ T(U)}) - u(X_0)`. -/
def pathIncrement (U : Set (Vec d)) (u : Vec d → ℝ) (t : ℝ≥0) (w : Path d) : ℝ :=
  u (w (stoppedTime U t w)) - u (w 0)

/-- `𝖬*_t = sup_{s ≤ t} |𝖬_s|`. -/
def pathMaxIncrement (U : Set (Vec d)) (u : Vec d → ℝ) (t : ℝ≥0) (w : Path d) : ℝ≥0∞ :=
  ⨆ s ∈ Set.Icc (0 : ℝ≥0) t, ENNReal.ofReal |pathIncrement U u s w|

/-- `A_t = ∫_0^{t ∧ T(U)} 2ν |∇u(X_s)|² ds`, `g` being a representative of `∇u`.
The occupation measure is absolutely continuous, so this value is independent of the
gradient representative for almost every starting point (see the proof of Theorem 3.18). -/
def pathDissipation (U : Set (Vec d)) (ν : ℝ) (g : Vec d → Vec d) (t : ℝ≥0) (w : Path d) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ico (0 : ℝ) (stoppedTime U t w), ENNReal.ofReal (2 * ν * vnorm (g (w s.toNNReal)) ^ 2)

/-- `⨍_S E^x[G] dx`, the starting point being uniform in `S`. -/
def startAverage (L : Vec d → Measure (Path d)) (S : Set (Vec d)) (G : Path d → ℝ≥0∞) : ℝ≥0∞ :=
  (volume S)⁻¹ * ∫⁻ x in S, ∫⁻ w, G w ∂L x

/-- The diffusive time `τ_n = 3^{2n} / σ̄_n`. -/
def diffusiveTime (P : Measure (Env d)) (ν : ℝ) (n : ℤ) : ℝ≥0 :=
  ((3 : ℝ) ^ (2 * n) / effectiveDiffusivity P ν n).toNNReal

/-- The integrand of the observable: `|𝖬_t|^p` (`S^L_p`), `(𝖬*_t)^p` (`S^{L,*}_p`) and `A_t^{p/2}`
(`D^L_p`), for `U = □_m` and `u = u_m[ξ]`. -/
inductive PathObs | inc | max | diss

/-- The value of the observable. -/
def PathObs.val (o : PathObs) (ν p : ℝ) (m : ℤ) (ξ : Vec d) (t : ℝ≥0) (ω : Env d) (w : Path d) :
    ℝ≥0∞ :=
  match o with
  | inc => ENNReal.ofReal (|pathIncrement (cube 0 m) (continuousSolution ν m ξ ω) t w| ^ p)
  | max => pathMaxIncrement (cube 0 m) (continuousSolution ν m ξ ω) t w ^ p
  | diss => pathDissipation (cube 0 m) ν (solution (cube 0 m) (coeffField ν m ω) ξ).2 t w ^ (p / 2)

/-- `S^L_p(m, n; ξ, ω)`, `S^{L,*}_p(m, n; ξ, ω)` and `D^L_p(m, n; ξ, ω)`. -/
def quenchedLag (o : PathObs) (P : Measure (Env d)) (ν p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : Env d) :
    ℝ≥0∞ :=
  startAverage (diffusion ν m ω) (cube 0 (m - 2)) (o.val ν p m ξ (diffusiveTime P ν n) ω)

/-- `S^L_p(m, n; ξ) = E[S^L_p(m, n; ξ, ·)]`, and likewise for `S^{L,*}_p` and `D^L_p`. -/
def lag (o : PathObs) (P : Measure (Env d)) (ν p : ℝ) (m n : ℤ) (ξ : Vec d) : ℝ≥0∞ :=
  ∫⁻ ω, quenchedLag o P ν p m n ξ ω ∂P

/-- `S^L_p(m, n) = ∫ S^L_p(m, n; ξ) dσ(ξ)`, and likewise for `S^{L,*}_p` and `D^L_p`. -/
def lagAvg (o : PathObs) (P : Measure (Env d)) (ν p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  ∫⁻ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, lag o P ν p m n ξ.1.ofLp ∂sphereProb d

/-- The expectation of `G(ω, X)`: the shells with the law `P`, `X_0` uniform in `□_{m-2}` and
independent of them, and `X` with the law `P^{X_0}_ω`. -/
def lagExpect (P : Measure (Env d)) (ν : ℝ) (m : ℤ) (G : Env d → Path d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, startAverage (diffusion ν m ω) (cube 0 (m - 2)) (G ω) ∂P

/-- `W` is the Wiener measure: the coordinates are independent real Brownian motions. -/
def IsWiener (W : Measure (Path d)) : Prop :=
  IsProbabilityMeasure W ∧ iIndepFun (fun (i : Fin d) (w : Path d) (t : ℝ≥0) ↦ w t i) W ∧
    ∀ i, IsBrownianReal (fun (t : ℝ≥0) (w : Path d) ↦ w t i) W


-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}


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

open scoped Classical

/-- Shell models satisfying Assumptions 2.1 and 2.2 of [AZ] exist for sufficiently small c*. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  sorry

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  sorry

/-- Almost surely, for every `ν > 0` and `m`, the Dirichlet problem for `𝐚_m` in a bounded open set
has a solution `(u, ∇u)`, unique up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  sorry

/-- The effective diffusivity exists and is unique (IF, LAG, QI). -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar)
    (ν : ℝ) (hν : 0 < ν) (m : ℤ) : ∃! s, IsEffectiveDiffusivity P ν m s := by
  sorry

/-- The cutoff diffusion exists and is unique, almost surely (LAG). -/
theorem existsUnique_diffusion (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
    ∀ᵐ ω ∂P, ∃! L, IsDiffusion (coeffField ν m ω) L := by
  sorry

/-- The continuous solution exists and is unique, almost surely (LAG). -/
theorem existsUnique_continuousSolution_of_le_one_div_32 (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ)
    (hν : 0 < ν) (m : ℤ) : ∀ᵐ ω ∂P, ∀ ξ, ∃! u, IsContinuousSolution ν m ξ ω u := by
  sorry

/-- The Wiener measure exists and is unique (LAG). -/
theorem existsUnique_isWiener (d : ℕ) : ∃! W : Measure (Path d), IsWiener W := by
  sorry

/-- Standard real Wiener law exists and is unique. -/
theorem existsUnique_isRealWiener : ∃! W : Measure C(ℝ≥0, ℝ), IsRealWiener W := by
  sorry

namespace MatrixChaos

/-- The matrix Brownian limit exists and is unique modulo null sets. -/
theorem existsUnique_tendstoInL2_eulerProductRight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d} {σS2 σΩ2 : ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L := by
  sorry

/-- A driving matrix Brownian motion with the required covariance exists. -/
theorem exists_isSlBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G : ℝ≥0 → Ω → Mat d),
      IsProbabilityMeasure P ∧ IsSlBrownian P G σS2 σΩ2 := by
  sorry

/-- The admissible heights are realized by a finite rooted metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData {r : ℕ} {lam : Fin r → ℝ}
    {lam₂ : Fin r → Fin r → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree r, T.height = lam ∧ T.branchHeight = lam₂ := by
  sorry

/-- Every tree admits independent edges with the prescribed matrix marginals. -/
theorem exists_isEdgeFamily {r : ℕ} (T : RootedMetricTree r) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Mat d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Ξ : Sym2 T.V → Ω → Mat d),
      IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y := by
  sorry

end MatrixChaos


/-- Theorem 3.18 (t.L). Continuity, joint cell and displacement law, two affine estimates, and the full joint law. -/
theorem tendsto_law_path (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let g : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2
    let Q : ℕ → Path d → Set (Vec d) := fun N w ↦
      cube (latticePt (n N) (cellOf (n N) (w 0))) (n N)
    let B : ℕ → Env d → Path d → Mat d := fun N ω w ↦
      cellMatrix (ν N) (m N) (Q N w) ω
    let Y : ℕ → Env d → Path d → Mat d := fun N ω w ↦
      energyTensor (P N) (ν N) (m N) (Q N w) ω
    let Xt : ℕ → Path d → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun N w ↦
      windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) • (w (stoppedTime (U N) t w) - w 0)
    let Mt : ℕ → Env d → Path d → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) fun t ↦ (3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) t w
    let Af : ℕ → Env d → Path d → ℝ≥0 → ℝ := fun N ω w t ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (U N) (ν N) (g N ω) t w).toReal
    let At : ℕ → Env d → Path d → C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      fun N ω w ↦ windowOf 0 t₀ (τ N) (Af N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ (BW : Measure (Path d)), IsWiener BW →
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL (P := P₀) G₀ lam.toNNReal
      let W : Path d → C(Set.Icc (0 : ℝ) t₀, Vec d) := fun w ↦
        windowOf 0 t₀ 1 fun t ↦ w (2 * t)
      (∀ N, E N (fun ω w ↦ if Continuous (fun s : Set.Icc (0 : ℝ) t₀ ↦
          Af N ω w ((s : ℝ) * τ N).toNNReal) then 1 else 0) = 1) ∧
      (∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w) ∂BW
            ∂P₀))) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |(3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (s * τ N).toNNReal w -
                ((B N ω w) *ᵥ ξ) ⬝ᵥ ((3 : ℝ) ^ (-n N) •
                  (w (stoppedTime (U N) (s * τ N).toNNReal w) - w 0))|
          then 1 else 0) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ E N fun ω w ↦
          if ENNReal.ofReal ε < ⨆ s ∈ Set.Icc (0 : ℝ) t₀, ENNReal.ofReal
              |Af N ω w (s * τ N).toNNReal - 2 * s * vnorm ((B N ω w) *ᵥ ξ) ^ 2|
          then 1 else 0) atTop (𝓝 0)) ∧
      ∀ f : (Mat d × Mat d × C(Set.Icc (0 : ℝ) t₀, Vec d) × C(Set.Icc (0 : ℝ) t₀, ℝ) ×
          C(Set.Icc (0 : ℝ) t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (B N ω w, Y N ω w, Xt N w, Mt N ω w, At N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (F ω₀, Real.exp (-lam) • ((F ω₀).transpose * F ω₀), W w,
              windowOf 0 t₀ 1 (fun t ↦ ((F ω₀) *ᵥ ξ) ⬝ᵥ (w (2 * t))),
              windowOf 0 t₀ 1 (fun t ↦ 2 * (t : ℝ) * vnorm ((F ω₀) *ᵥ ξ) ^ 2)) ∂BW
            ∂P₀)) := by
  sorry

/-- Corollary 3.19 (c.L.mixture). Gaussian and lognormal laws, moments, and normalized structure functions. -/
theorem tendsto_law_mixture (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) :
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let g : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2
    let b : ℝ := 1 / ((d : ℝ) + 2)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ (β : Measure C(ℝ≥0, ℝ)), IsRealWiener β →
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL (P := P₀) G₀ lam.toNNReal
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * pathIncrement (U N) (u N ω) (τ N).toNNReal w)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ z, f (Real.sqrt 2 * vnorm ((F ω₀) *ᵥ ξ) * z)
          ∂gaussianReal 0 1 ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((3 : ℝ) ^ (-n N) * (pathMaxIncrement (U N) (u N ω) (τ N).toNNReal w).toReal)) atTop
        (𝓝 (∫⁻ ω₀, ∫⁻ w, f (Real.sqrt 2 * vnorm ((F ω₀) *ᵥ ξ) *
          ⨆ s : Set.Icc (0 : ℝ≥0) 1, |w s|) ∂β ∂P₀))) ∧
      (∀ f : ℝ →ᵇ ℝ≥0, Tendsto (fun N ↦ E N fun ω w ↦
          f ((pathDissipation (U N) (ν N) (g N ω) (τ N).toNNReal w).toReal /
            (2 * τ N * effectiveDiffusivity (P N) (ν N) (m N)))) atTop
        (𝓝 (∫⁻ ω₀, f (Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2) ∂P₀))) ∧
      P₀.map (fun ω₀ ↦ Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2) =
        (gaussianReal 0 lam.toNNReal).map
          (fun z ↦ Real.exp (2 * Real.sqrt b * z - 2 * b * lam)) ∧
      (∀ p : ℝ, 0 < p →
        let s : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal ((3 : ℝ) ^ (-(n N : ℝ) * p))
        let G : ℝ := Real.exp (growthExponent d p * lam)
        let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
          ∂β
        Tendsto (fun N ↦ s N * lag .inc (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
          Tendsto (fun N ↦ s N * lag .diss (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
          Tendsto (fun N ↦ s N * lag .max (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar))) ∧
      ((∀ p : ℝ, 1 ≤ p →
        let s : ℕ → ℝ≥0∞ := fun N ↦
          ENNReal.ofReal (((((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ) *
            effectiveDiffusivity (P N) (ν N) (m N)) ^ (p / 2))⁻¹)
        let G : ℝ := Real.exp ((growthExponent d p - p / 2) * lam)
        let βstar : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) 1, |w t|) ^ p
          ∂β
        Tendsto (fun N ↦ s N * lag .inc (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
          Tendsto (fun N ↦ s N * lag .max (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
          Tendsto (fun N ↦ s N * lag .diss (P N) (ν N) p (m N) (n N) ξ) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
          Tendsto (fun N ↦ s N * lagAvg .inc (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 (ENNReal.ofReal (gaussAbsMoment p * G))) ∧
          Tendsto (fun N ↦ s N * lagAvg .max (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G) * βstar)) ∧
          Tendsto (fun N ↦ s N * lagAvg .diss (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (p / 2) * G))) ∧
          Tendsto (fun N ↦ lagLawFlatness (P N) (ν N) p (m N) (n N)) atTop
            (𝓝 ((∫⁻ z, ENNReal.ofReal (|z| ^ p) ∂gaussianReal 0 1) * ENNReal.ofReal G))) ∧
      Tendsto (fun N ↦ lagLawFlatness (P N) (ν N) 4 (m N) (n N)) atTop
        (𝓝 (ENNReal.ofReal (3 * Real.exp (4 * lam / ((d : ℝ) + 2)))))) := by
  sorry

/-- Corollary 3.20 (c.L.similarity). Refined similarity on a time window and at time one. -/
theorem tendsto_refined_similarity_law (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) (ε t₀ : ℝ) (hε : 0 < ε) (hεt : ε < t₀) :
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let U : ℕ → Set (Vec d) := fun N ↦ cube 0 (m N)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let g : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      (solution (cube 0 (m N)) (coeffField (ν N) (m N) ω) ξ).2
    let A : ℕ → Env d → Path d → ℝ≥0 → ℝ≥0∞ := fun N ω w t ↦
      pathDissipation (U N) (ν N) (g N ω) t w
    let θf : ℕ → Env d → Path d → ℝ≥0 → ℝ := fun N ω w t ↦
      pathIncrement (U N) (u N ω) t w / Real.sqrt (A N ω w t).toReal
    let Df : ℕ → Env d → Path d → ℝ≥0 → ℝ := fun N ω w t ↦
      (A N ω w t).toReal / (2 * (t : ℝ) * effectiveDiffusivity (P N) (ν N) (m N))
    let Θ : ℕ → Env d → Path d → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      if 0 < A N ω w (ε * τ N).toNNReal then windowOf ε t₀ (τ N) (θf N ω w) else 0
    let D : ℕ → Env d → Path d → C(Set.Icc ε t₀, ℝ) := fun N ω w ↦
      windowOf ε t₀ (τ N) (Df N ω w)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    ∀ (β : Measure C(ℝ≥0, ℝ)), IsRealWiener β →
      let F : Ω₀ → Mat d := MatrixChaos.brownianSL (P := P₀) G₀ lam.toNNReal
      (∀ N, E N (fun ω w ↦
          if Continuous (fun s : Set.Icc ε t₀ ↦ Df N ω w ((s : ℝ) * τ N).toNNReal) ∧
            (0 < A N ω w (ε * τ N).toNNReal →
              Continuous (fun s : Set.Icc ε t₀ ↦ θf N ω w ((s : ℝ) * τ N).toNNReal))
          then 1 else 0) = 1) ∧
      Tendsto (fun N ↦ E N fun ω w ↦ if A N ω w (ε * τ N).toNNReal = 0 then 1 else 0) atTop
        (𝓝 0) ∧
      (∀ f : (C(Set.Icc ε t₀, ℝ) × C(Set.Icc ε t₀, ℝ)) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦ f (Θ N ω w, D N ω w)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ w, f (windowOf ε t₀ 1 (fun t ↦ w t / Real.sqrt t),
              windowOf ε t₀ 1 (fun _ ↦ Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2))
            ∂β ∂P₀))) ∧
      ∀ f : (ℝ × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f (if A N ω w (τ N).toNNReal = 0 then 0 else θf N ω w (τ N).toNNReal,
              Df N ω w (τ N).toNNReal)) atTop
          (𝓝 (∫⁻ ω₀, ∫⁻ z, f (z, Real.exp (-lam) * vnorm ((F ω₀) *ᵥ ξ) ^ 2)
            ∂gaussianReal 0 1 ∂P₀)) := by
  sorry

/-- Theorem 3.21 (t.L.tree). The increment tree law for both stopping cubes, central mixed and marginal moments,
and the normalized two-increment moment. -/
theorem tendsto_increments_tree (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ ν : ℕ → ℝ)
    (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1)
    (r : ℕ) (hr : 2 ≤ r) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, θ l ∈ Set.Icc 0 lam)
    (hθlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l))) :
    let lamT : Fin r → Fin r → ℝ := fun i j ↦
      if i = j then lam
      else ⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l
    let E : ℕ → (Env d → Path d → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (P N) (ν N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ ((diffusiveTime (P N) (ν N) (n N) : ℝ≥0) : ℝ)
    let u : ℕ → Env d → Vec d → ℝ := fun N ↦ continuousSolution (ν N) (m N) ξ
    let tj : ℕ → Fin r → ℝ := fun N j ↦
      (j : ℝ) * τ N + ∑ l : Fin (r - 1),
        if l.val < j.val then α N l * ((diffusiveTime (P N) (ν N) (s N l) : ℝ≥0) : ℝ) else 0
    let Bj : ℕ → Env d → Vec d → Mat d := fun N ω x ↦
      if x ∈ cube (latticePt (n N) (cellOf (n N) x)) (n N) ∧
          cellOf (n N) x ∈ cells d (n N) (m N - 2)
      then cellMatrix (ν N) (m N) (cube (latticePt (n N) (cellOf (n N) x)) (n N)) ω
      else 0
    let Δ : ℕ → ℤ → Env d → Path d → Fin r → ℝ := fun N k ω w j ↦
      (3 : ℝ) ^ (-n N) * (pathIncrement (cube 0 k) (u N ω) (tj N j + τ N).toNNReal w -
        pathIncrement (cube 0 k) (u N ω) (tj N j).toNNReal w)
    let gp : ℝ → ℝ := fun p ↦ gaussAbsMoment p * Real.exp (growthExponent d p * lam)
    MatrixChaos.IsTreeData (fun _ ↦ lam) lamT ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lam) → T.branchHeight = lamT →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL (P := P₀) G₀) →
      let Fj : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)
      let lim : ((Fin r → Mat d × ℝ) →ᵇ ℝ≥0) → ℝ≥0∞ := fun f ↦
        ∫⁻ ω₁, ∫⁻ z, f (fun j ↦ (Fj ω₁ j,
            Real.sqrt 2 * vnorm ((Fj ω₁ j) *ᵥ ξ) * z j))
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N - 2) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ p : Fin r → ℝ, (∀ j, 0 < p j) →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (∏ j, |Δ N (m N - 2) ω w j| ^ p j)) atTop
          (𝓝 (ENNReal.ofReal ((∏ j, gp (p j)) *
            Real.exp (1 / ((d : ℝ) + 2) *
              ∑ i : Fin r, ∑ j : Fin r, if i < j then p i * p j * lamT i j else 0))))) ∧
      (∀ j : Fin r, ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j| ^ p)) atTop
          (𝓝 (ENNReal.ofReal (gp p)))) ∧
      ∀ _hr2 : r = 2, ∀ p q : ℝ, 0 < p → 0 < q →
        let j₁ : Fin r := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hr)⟩
        let j₂ : Fin r := ⟨1, hr⟩
        Tendsto (fun N ↦
            E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p * |Δ N (m N - 2) ω w j₂| ^ q)) /
              (E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p)) *
                E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₂| ^ q)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (p * q * θ ⟨0, Nat.sub_pos_of_lt hr⟩ / ((d : ℝ) + 2))))) := by
  sorry
end
end IntermittencyChallenge
end
