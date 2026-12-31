module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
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
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Compact
/-! # The intermittent field of a self-similar random incompressible flow

*The intermittent field*, Corollaries 3.4(a) and 3.5–3.8, with the sampling hypotheses of Theorem 3.2 and Corollary
3.7. The shell law is on the canonical space `Env d`. Cell averages are finite lattice averages and `cellPair`
combines the viscous and inviscid observables.

* `tendsto_moments_translated` and `tendsto_moments_hierarchical` give both limits in
  3.8(a), `e.moments.tree`. `tendsto_moments_fusion` gives `e.moments.fusion`.
* `tendsto_dissipation_equipartition` gives 3.9(a), including `e.dissipation.rs`
  on the positive-viscosity indices. `tendsto_dissipation_pair` gives 3.9(b).
* `tendsto_isotropy` and `tendsto_isotropy_sectors` give the two displays in 3.10.
* `tendsto_separations` gives 3.11 with the tree data and independent Gaussian tests.
* `tendsto_cellAvg_L2` and `variance_cellAvg_le` give 3.12(a) and (b).

The statements use compact Mathlib definitions because the library definitions exceed the
1,000-line limit for a standalone Challenge. *Matrix multiplicative chaos* is *Non-symmetric matrix multiplicative
chaos and isotropic stochastic flows*.
Corollary 3.4(b,c) is covered by IF-C. The growing-ceiling extensions in Remark 3.10
are outside the stated corollaries. The sequences may mix positive and zero viscosities. The sampling law and
energy measure are specified by predicates. Their existence targets accompany
well-posedness of the Dirichlet solution, effective diffusivity, inviscid solution,
and Brownian flow. The tests use the paper's independent laws as iterated
integrals. The rescaled dissipation is stated as a limit.
The isotropy tests carry their eventual integrability.

On the exceptional shell event the series convention gives `ν I` when the series
diverges. The epsilon values of the solutions, diffusivity and Brownian flow are
arbitrary where their defining predicates have no witness. On cell boundaries
`cellOf` assigns an adjacent cell by rounding. The observables use the
gradients on cells contained in the Dirichlet domain and positive viscosity, or
the inviscid solution and energy measure at zero viscosity. The heights are
used at scales at most `m - 2`. Real powers take `0 ^ 0 = 1`.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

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

/-- The average over a finite set of indices: the sum divided by the number of terms. -/
def avg (s : Set (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) : ℝ := (∑ᶠ z ∈ s, f z) / s.ncard

/-! ### B. The shell model: Assumptions 2.1 and 2.2 of [AZ] -/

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

/-- Assumption 2.1 (shell model) for the law `P` of the shells, with the parameters `γ` and `c*`.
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

/-- Assumption 2.2: for every `R ∈ O(d)`, `x ↦ R 𝐣_0(Rᵗx) Rᵗ` has the law of `𝐣_0`. -/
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

/-- `D_Q[ξ] = ⨍_Q ν |∇u_m[ξ]|²`. -/
def dissipation (ν : ℝ) (m : ℤ) (Q : Set (Vec d)) (ξ : Vec d) (ω : Env d) : ℝ :=
  ⨍ x in Q, ν * vnorm ((solution (cube 0 m) (coeffField ν m ω) ξ).2 x) ^ 2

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

/-- `u = u⁰_m[ξ]`: `u` is continuous on the closed cube with the boundary values `ξ·x` (and
extended by `ξ·x`), and `u^ν_m[ξ] → u` uniformly on `□_m` as `ν ↓ 0`. -/
def IsInviscidLimit (m : ℤ) (ξ : Vec d) (ω : Env d) (u : Vec d → ℝ) : Prop :=
  Continuous u ∧ (∀ x, x ∉ cube 0 m → u x = ξ ⬝ᵥ x) ∧
    Tendsto (fun ν : ℝ ↦ eLpNorm
      (fun x ↦ (solution (cube 0 m) (coeffField ν m ω) ξ).1 x - u x) ∞ (volume.restrict (cube 0 m)))
      (𝓝[>] 0) (𝓝 0)

/-- The inviscid solution `u⁰_m[ξ]` (it exists almost surely). -/
def inviscidSolution (m : ℤ) (ξ : Vec d) (ω : Env d) : Vec d → ℝ :=
  Classical.epsilon (IsInviscidLimit m ξ ω)

/-- The inviscid cell matrix `𝔹^{(m,0)}_Q`, `Q = c + □_n`: `|Q|⁻¹ ∫_{∂Q} u⁰_m[ξ] n_Q dS`, with the
surface integrals over the two faces normal to `e_i` written as averages over `Q`. -/
def inviscidCellMatrix (m : ℤ) (c : Vec d) (n : ℤ) (ω : Env d) : Mat d :=
  Matrix.of fun i k ↦ ((3 : ℝ) ^ n)⁻¹ * ⨍ x in cube c n,
    (inviscidSolution m (Pi.single k 1) ω (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
      inviscidSolution m (Pi.single k 1) ω (Function.update x i (c i - (3 : ℝ) ^ n / 2)))

/-! ### F. The sphere, cells and scales (IF, LAG, QI) -/

/-- The index of the cell `3^n z + □_n` containing `x`: `z_i` is the integer nearest to `3^{-n} x_i`
(`x` almost every point). -/
def cellOf (n : ℤ) (x : Vec d) : Fin d → ℤ := fun i ↦ round (x i / (3 : ℝ) ^ n)

/-- The pair scale `l_{ij} = min {m - 2, ⌈log₃ max {3^{n_i}, 3^{n_j}, |x_i - x_j|_∞}⌉}`. -/
def pairScale (m : ℤ) (xi xj : Vec d) (ni nj : ℤ) : ℤ :=
  min (m - 2) ⌈Real.logb 3 (max (max ((3 : ℝ) ^ ni) ((3 : ℝ) ^ nj)) ‖xi - xj‖)⌉

/-! ### G. The energy measure (IF, QI) -/

/-- `μ = M_{γ,m}`, the energy measure: a random matrix-valued measure on the closed cube `□̄_m` with
`(ν / σ̄_m(ν)) ∫_{□_m} f (J^ν_m)ᵗ J^ν_m dx → ∫ f dμ` in `L^p(P)` as `ν ↓ 0`, for every `f ∈ C(□̄_m)`
and every `p ∈ (0, ∞)`. -/
def IsEnergyMeasure (P : Measure (Env d)) (m : ℤ)
    (μ : Env d → VectorMeasure (Vec d) (Mat d)) : Prop :=
  (∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ closure (cube 0 m))) ∧
  (∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) ∧
  ∀ f : Vec d → ℝ, ContinuousOn f (closure (cube 0 m)) → ∀ p : ℝ, 0 < p →
    Tendsto (fun ν : ℝ ↦ ∫⁻ ω, ENNReal.ofReal (opNorm
      ((ν / effectiveDiffusivity P ν m) • (Matrix.of fun i k ↦
          ∫ x in cube 0 m, f x * ((gradMatrix ν m ω x)ᵀ * gradMatrix ν m ω x) i k) -
        ∫ᵛ x, f x ∂• μ ω) ^ p) ∂P) (𝓝[>] 0) (𝓝 0)

/-- The pair `(𝔹_Q, 𝕐_Q)` of the cell `Q = c + □_n`. At `ν = 0`, `𝔹_Q` is the inviscid cell matrix
and `𝕐_Q = |Q|⁻¹ μ(Q)`, `μ` being the energy measure. -/
def cellPair (P : Measure (Env d)) (μ : Env d → VectorMeasure (Vec d) (Mat d)) (ν : ℝ) (m : ℤ)
    (c : Vec d) (n : ℤ) (ω : Env d) : Mat d × Mat d :=
  if 0 < ν then (cellMatrix ν m (cube c n) ω, energyTensor P ν m (cube c n) ω)
  else (inviscidCellMatrix m c n ω, (volume (cube c n)).toReal⁻¹ • μ ω (cube c n))

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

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

/-- A finite rooted metric tree with `m` marked vertices ([*Matrix multiplicative chaos*, Definition 2.7]): a finite
tree `G` on a vertex type `V`, a root, a length `len E ≥ 0` for each edge `E` (the values of `len` off the edge set
are never used), and marked vertices `mark 1, …, mark m`. -/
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
/-- The branch height `λ_ij := ∑_{E ≺ v_i, E ≺ v_j} |E|` [*Matrix multiplicative chaos*, e.tree.heights]. -/
noncomputable def branchHeight (i j : Fin m) : ℝ :=
  ∑ E ∈ (T.path (T.mark i)).edges.toFinset ∩ (T.path (T.mark j)).edges.toFinset, T.len E

/-- The ordered product `Ξ^𝒯(v) := Ξ_{E_r} ⋯ Ξ_{E_2} Ξ_{E_1}` along the path `E_1, …, E_r` from
the root to `v`, the edge nearest to `v` on the left; `Ξ^𝒯(o) = Id` ([*Matrix multiplicative chaos*, Definition 2.7]). -/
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

/-- The isotropic tensor `𝖢(σ_S², σ_Ω²)` of [*Matrix multiplicative chaos*, e.tensor], with the Kronecker deltas
written as `if`-expressions. -/
noncomputable def isoTensor (d : ℕ) (σS2 σΩ2 : ℝ) (i j k l : Fin d) : ℝ :=
  (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
    + (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (if i = l then 1 else 0)
      * (if j = k then 1 else 0)
    - lambdaS d σS2 / d * (if i = j then 1 else 0) * (if k = l then 1 else 0)

/-- [*Matrix multiplicative chaos*, Definition 2.4]: `G` is a Brownian motion on `sl(d)` with covariance
`𝖢(σ_S², σ_Ω²)`: a continuous centred Gaussian process with values in `sl(d)` and independent increments, with
`G_0 = 0` and `G_t` of covariance `t 𝖢` for every `t ≥ 0`. The values `G_t` are random variables (measurable);
continuity and `tr G_t = 0` hold for every `ω`;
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

/-- [*Matrix multiplicative chaos*, Definition 2.7]: `(Ξ_E)_E` are independent random matrices indexed by the edges of
`𝒯` with `Ξ_E` of the law of `Y_{|E|}`, where `Y` is a family of random matrices on `(Ω₀, P₀)`, given modulo null
sets. -/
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

namespace IFD

/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ], *Anomalous scaling of structure functions in self-similar random incompressible flows*. -/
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

/-- The mean Dirichlet energy defines the effective diffusivity uniquely. -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
    ∃! s, IsEffectiveDiffusivity P ν m s := by
  sorry

/-- The inviscid solution exists uniquely, almost surely, for sufficiently small `γ`. -/
theorem existsUnique_isInviscidLimit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  sorry

/-- The path used for the height and the ordered product is unique. -/
theorem treePath_wellPosed {k : ℕ} (T : RootedMetricTree k) (v : T.V) :
    ∃! p : T.G.Walk T.root v, p.IsPath := by
  sorry

/-- The dyadic Euler products defining the Brownian flow have a unique limit. -/
theorem brownianSL_wellPosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℝ≥0 → Ω → Mat d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    (t : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G t (2 ^ n)) atTop L := by
  sorry

/-- Non-vacuity of the limiting Brownian process. -/
theorem exists_isSlBrownian (d : ℕ) (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (G : ℝ≥0 → Ω → Mat d), IsProbabilityMeasure P ∧ IsSlBrownian P G (1 / 2) (1 / 2) := by
  sorry

/-- Realization of the limiting heights as a marked metric tree. -/
theorem exists_rootedMetricTree_of_isTreeData {k : ℕ} {lam : Fin k → ℝ}
    {lam₂ : Fin k → Fin k → ℝ} (h : IsTreeData lam lam₂) :
    ∃ T : RootedMetricTree k, T.height = lam ∧ T.branchHeight = lam₂ := by
  sorry

/-- Existence of independent edge matrices with the stated time laws. -/
theorem exists_isEdgeFamily {k : ℕ} (T : RootedMetricTree k) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Y : ℝ≥0 → Ω₀ →ₘ[P₀] Mat d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Ξ : Sym2 T.V → Ω → Mat d), IsProbabilityMeasure P ∧ IsEdgeFamily T P Ξ P₀ Y := by
  sorry

/-- The law of the cells sampled from any sampling tree exists. -/
theorem exists_isSamplingLaw {V : ℕ} (S : SamplingTree d V) : ∃ π, S.IsSamplingLaw π := by
  sorry

/-- A compact energy measure exists almost surely in the small-`γ` regime. -/
theorem exists_isEnergyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ := by
  sorry

open Classical in
/-- Corollary 3.4(a), translated sampling, both moment limits in `e.moments.tree`. -/
theorem tendsto_moments_translated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (hϱ : ∀ N i, molecularRatio (ν N) (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j)))
    (e : Vec d) (he : vnorm e = 1) :
    IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ T : RootedMetricTree k, T.height = (fun i ↦ lam i i) → T.branchHeight = lam →
    ∀ p q : Fin k → ℝ, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, vnorm (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) (m N)
            (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i) ω).1) e) ^ p i)
          ∂(P N) ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ i, if T.Prec E (T.mark i) then p i else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ u, ∫⁻ ω, ENNReal.ofReal (∏ i, dotProduct e (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) (m N)
            (latticePt (n N i) (cellOf (n N i) (u + r N i))) (n N i) ω).2) e) ^ q i)
          ∂(P N) ∂μ N) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ i, if T.Prec E (T.mark i) then q i else 0) *
            ((∑ i, if T.Prec E (T.mark i) then q i else 0) - 1)))))) := by
  sorry

open Classical in
/-- Corollary 3.4(a), hierarchical sampling, both moment limits in `e.moments.tree`. -/
theorem tendsto_moments_hierarchical (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (R : ℝ) (Kb : ℕ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (hϱ : ∀ N v, molecularRatio (ν N) (γ N) cstar ((S N).scale v + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) ((S N).outer) (μE N))
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height (ν N) (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N))
    (e : Vec d) (he : vnorm e = 1) :
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    IsTreeData lam lam₂ ∧
    ∀ T : RootedMetricTree V, T.height = lam → T.branchHeight = lam₂ →
    ∀ p q : Fin V → ℝ, (∀ v, 0 ≤ p v) → (∀ v, 0 ≤ q v) →
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, vnorm (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) ((S N).outer)
            (latticePt ((S N).scale v) (c v)) ((S N).scale v) ω).1) e) ^ p v)
          ∂(P N) ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (∑ᶠ E ∈ T.G.edgeSet, T.len E *
          growthExponent d (∑ v, if T.Prec E (T.mark v) then p v else 0))))) ∧
      Tendsto (fun N ↦ ∫⁻ c, ∫⁻ ω, ENNReal.ofReal (∏ v, dotProduct e (Matrix.mulVec
          ((cellPair (P N) (μE N) (ν N) ((S N).outer)
            (latticePt ((S N).scale v) (c v)) ((S N).scale v) ω).2) e) ^ q v)
          ∂(P N) ∂(π N).toMeasure) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (2 * bK d 1 * ∑ᶠ E ∈ T.G.edgeSet, T.len E *
          ((∑ v, if T.Prec E (T.mark v) then q v else 0) *
            ((∑ v, if T.Prec E (T.mark v) then q v else 0) - 1)))))) := by
  sorry

open Classical in
/-- Corollary 3.4(a), separated cells, normalized mixed moments in `e.moments.fusion`. -/
theorem tendsto_moments_fusion (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n₂ N + 2) ≤ R) (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂))
    (e : Vec d) (he : vnorm e = 1) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cells d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cells d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let b : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      vnorm (Matrix.mulVec (genealogyMatrix (ν N) (m N) (latticePt (n₂ N) y) (n₂ N) ω) e)
    let E : ℕ → ((Fin d → ℤ) × (Fin d → ℤ) → Env d → ℝ) → ℝ≥0∞ := fun N f ↦
      ∫⁻ ω, ENNReal.ofReal (avg (cells d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, f c ω) / Nat.card (Pairs N p)) ∂(P N)
    Tendsto (fun N ↦ E N (fun c ω ↦ b N c.1 ω ^ p * b N c.2 ω ^ q) /
        (E N (fun c ω ↦ b N c.1 ω ^ p) * E N (fun c ω ↦ b N c.2 ω ^ q))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (bK d 1 * p * q * lam₁)))) := by
  sorry

open Classical in
/-- Corollary 3.5(a), the two limits in `e.dissipation.equi` and the positive-viscosity limit in `e.dissipation.rs`. -/
theorem tendsto_dissipation_equipartition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : vnorm e = 1) :
    Tendsto (fun N ↦ ∫ ω, e ⬝ᵥ
      (cellPair (P N) (μE N) (ν N) (m N) 0 (m N - 2) ω).2 *ᵥ e ∂P N) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        let X := cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω
        |e ⬝ᵥ X.2 *ᵥ e - Real.exp (-lam) * vnorm (X.1 *ᵥ e) ^ 2|) ∂P N) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        |vnorm (cellMatrix (ν N) (m N) (cube (latticePt (n N) y) (n N)) ω *ᵥ e) ^ 2 -
          (3 : ℝ) ^ (-2 * n N) * ((3 : ℝ) ^ (2 * n N) / effectiveDiffusivity (P N) (ν N) (n N)) *
            dissipation (ν N) (m N) (cube (latticePt (n N) y) (n N)) e ω|) ∂P N)
      (atTop ⊓ 𝓟 {N | 0 < ν N}) (𝓝 0) := by
  sorry

open Classical in
/-- Corollary 3.5(b), pair dissipation at intermediate separation in `e.dissipation.pair`. -/
theorem tendsto_dissipation_pair (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : vnorm e = 1) :
    let A : ℕ → (Fin d → ℤ) → Set (Vec d × Vec d) := fun N y ↦
      {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        pairEnergy (P N) (μE N) (ν N) (m N) e ω (A N y) / (volume (A N y)).toReal) ∂(P N))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (4 * bK d 1 * lam)))) := by
  sorry

open Classical in
/-- Corollary 3.6, spherical-harmonic observables in `e.isotropy.general`. -/
theorem tendsto_isotropy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : vnorm η = 1) (p : ℝ) (hp : 0 < p) (j : ℕ)
    (h : (Fin d → ℝ) → ℝ) (hh : IsSphericalHarmonic j h) :
    let B : ℕ → (Fin d → ℤ) → Env d → Mat d := fun N y ω ↦
      genealogyMatrix (ν N) (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ Matrix.mulVec A η) ∨ (Z = fun A ↦ Matrix.mulVec (Matrix.transpose A) η) →
      (∀ᶠ N in atTop, ∀ y ∈ cells d (n N) (m N - 2), Integrable (fun ω ↦ radialHarmonic p h (Z (B N y ω)))
        (P N)) ∧
      Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2))
          (fun y ↦ radialHarmonic p h (Z (B N y ω))) ∂(P N)) atTop
        (𝓝 (Real.exp (angularEigenvalue d p j * lam) *
          radialHarmonic p h η)) := by
  sorry

open Classical in
/-- Corollary 3.6, the quadratic and cubic ratios in `e.isotropy.sectors`. -/
theorem tendsto_isotropy_sectors (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : vnorm η = 1) (H : Mat d) (hH : H.transpose = H)
    (hH0 : Matrix.trace H = 0) (w : Vec d) (hw : vnorm w = 1) :
    let B : ℕ → (Fin d → ℤ) → Env d → Mat d := fun N y ω ↦
      genealogyMatrix (ν N) (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ Matrix.mulVec A η) ∨ (Z = fun A ↦ Matrix.mulVec (Matrix.transpose A) η) →
      let avg : ℕ → (Vec d → ℝ) → ℝ := fun N f ↦
        ∫ ω, avg (cells d (n N) (m N - 2)) (fun y ↦ f (Z (B N y ω))) ∂(P N)
      Tendsto (fun N ↦ avg N (fun z ↦ dotProduct z (Matrix.mulVec H z)) / avg N (fun z ↦ dotProduct z z))
        atTop (𝓝 (Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) *
          dotProduct η (Matrix.mulVec H η))) ∧
      Tendsto (fun N ↦ avg N (fun z ↦ dotProduct z z * dotProduct w z) /
          avg N (fun z ↦ dotProduct z z) ^ (3 / 2 : ℝ))
        atTop (𝓝 (Real.exp (-((d - 2) * lam / (2 * (d + 2)))) * dotProduct w η)) := by
  sorry

open Classical in
/-- Corollary 3.7, tree data and the Gaussian tests in `e.st.limit`. -/
theorem tendsto_separations (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 2 ≤ r) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (lamb : ℝ) (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, 0 < θ l ∧ θ l < lamb)
    (hlimb : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lamb))
    (hlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (hsθ : ∀ N l l', θ l = θ l' → s N l = s N l')
    (ξ : Vec d) (hξ : vnorm ξ = 1) (Φ : Fin r → ℝ → ℝ) (CΦ : ℝ) (LΦ : ℝ≥0)
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦl : ∀ i, LipschitzWith LΦ (Φ i)) :
    let lam₂ : Fin r → Fin r → ℝ := fun i j ↦ if i = j then lamb else
      ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l
    let x : ℕ → Vec d → (Fin (r - 1) → Vec d) → Fin r → Vec d := fun N x₁ G j ↦
      x₁ + Real.sqrt 2 • ∑ l : Fin (r - 1), if (l : ℕ) < j then (3 : ℝ) ^ s N l • G l else 0
    let gauss : Measure (Vec d) := Measure.pi fun _ ↦ gaussianReal 0 1
    let unif : ℕ → Measure (Vec d) := fun N ↦
      ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) • volume.restrict (cube 0 (m N - 2))
    IsTreeData (fun _ ↦ lamb) lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (_hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : RootedMetricTree r), T.height = (fun _ ↦ lamb) → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      IsEdgeFamily T P₁ Ξ P₀ (brownianSL P₀ G₀) →
      Tendsto (fun N ↦ ∫ ω, ∫ x₁, ∫ G, ∫ Z,
          (if ∀ j, x N x₁ G j ∈ cube 0 (m N - 2) then
            ∏ i, Φ i (Real.sqrt 2 * vnorm (Matrix.mulVec (genealogyMatrix (ν N) (m N)
              (latticePt (n N) (cellOf (n N) (x N x₁ G i))) (n N) ω) ξ) * Z i)
          else 0)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss)
          ∂unif N ∂(P N)) atTop
        (𝓝 (∫ ω, ∫ Z, ∏ i, Φ i (Real.sqrt 2 * vnorm
            (Matrix.mulVec (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ξ) * Z i)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  sorry

open Classical in
/-- Corollary 3.8(a), the one-environment limit in `e.lln.limit`. -/
theorem tendsto_cellAvg_L2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d), IsSlBrownian P₀ G₀ (1 / 2) (1 / 2) →
    ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      let X := brownianSL P₀ G₀ lam.toNNReal
      let Y := fun ω ↦ (X ω, Real.exp (-lam) • ((X ω).transpose * X ω))
      Integrable (fun ω ↦ g (Y ω)) P₀ ∧
      Tendsto (fun N ↦ eLpNorm (fun ω ↦ avg (cells d (n N) (m N - 2)) (fun y ↦
          g (cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω)) -
          ∫ ω₀, g (Y ω₀) ∂P₀) 2 (P N)) atTop (𝓝 0) := by
  sorry

open Classical in
/-- Corollary 3.8(b), the uniform variance bound in `e.lln.variance`. -/
theorem variance_cellAvg_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ R T : ℝ, ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ν : ℝ, 0 ≤ ν →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      height ν γ cstar m n ≤ T →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) →
    ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
      (∀ A B, |ψ A - ψ B| ≤ Lψ * opNorm (A - B)) →
      variance (fun ω ↦ avg (cells d n (m - 2)) fun y ↦
          w y * ψ (genealogyMatrix ν m (latticePt n y) n ω)) P ≤
        C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
  sorry

end IFD

end
end IntermittencyChallenge
end
