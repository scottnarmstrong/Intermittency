module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Inv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
/-! # The intermittent field of a self-similar random incompressible flow

*The intermittent field*, Theorem 3.2 (`t.C`), Corollary 3.3 (`c.cells`), and Corollary 3.4(b,c) (the wedge and angle
parts of `c.moments`).

* Theorem 3.2(a) and (b) → `tendsto_cells_translated` and `tendsto_cells_hierarchical`.
  These include tree data, joint convergence in law, polynomial tests and conditional `L²`.
* Corollary 3.3(a), (b), (c) → `tendsto_cell_uniform`, `tendsto_cells_nested` and `tendsto_cells_separated`, including
  energy tensors, polynomial tests, and in (b) coalescence at equal heights. `exists_iIndepFun_brownianSL` supplies
  the independent factors.
* Corollary 3.4(b), (c) → `tendsto_wedge`, `tendsto_log_sin_angle`. Part (a) belongs to IF-D.
* `cellOf_eq_of_mem` identifies the observed cell. The well-posedness and existence targets
  supply solutions, effective diffusivities, inviscid limits, energy measures, shell models,
  sampling laws and the Brownian and tree data.

The statements use compact Mathlib definitions because the library definitions exceed the
1,000-line limit for a standalone Challenge. *Matrix multiplicative chaos* is *Non-symmetric matrix multiplicative
chaos and isotropic stochastic flows*.
The model uses its law on `𝒥^ℤ`. Cells and shells have a product law. Conditional `L²` is the
squared error of the explicit integral over shells, integrated over the sampling law.
The cell pair uses the same formula for `ν ≥ 0` by selecting the positive-viscosity or inviscid
observables. The zero-viscosity energy law and measurability of the observed arrays are eventual.
The Brownian value is defined by the dyadic Euler limit of *Matrix multiplicative chaos*. Branch heights for
hierarchical sampling are the maxima over common ancestors.
The angle and wedge laws are tested on `EReal`, including `log 0 = -∞`.
Rounding at cell boundaries assigns an adjacent cell on a null set.
The coefficient field is `ν I` where the shell sum diverges. The epsilon values are arbitrary
where their predicates have no witness. The angle of a zero column is the fixed `θ₀`.
The convergence targets use the paper's scale range and sample cells inside the domain.
The growing-ceiling extensions in Remark 3.10 are outside the stated results.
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

/-! ### The Brownian motion and marked trees -/

namespace IFC

/-- `λ_Ω := 2 σ_Ω² / (d - 1)` [*Matrix multiplicative chaos*, e.tensor]. -/
noncomputable def lambdaOmega (d : ℕ) (σΩ2 : ℝ) : ℝ := 2 * σΩ2 / (d - 1)

/-- `λ_S := 2 d σ_S² / ((d - 1)(d + 2))` [*Matrix multiplicative chaos*, e.tensor]. -/
noncomputable def lambdaS (d : ℕ) (σS2 : ℝ) : ℝ := 2 * d * σS2 / ((d - 1) * (d + 2))

/-- The isotropic tensor `𝖢(σ_S², σ_Ω²)` of [*Matrix multiplicative chaos*, e.tensor], with the Kronecker deltas
written as `if`-expressions. -/
noncomputable def isoTensor (d : ℕ) (σS2 σΩ2 : ℝ) (i j k l : Fin d) : ℝ :=
  (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
    + (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (if i = l then 1 else 0)
      * (if j = k then 1 else 0)
    - lambdaS d σS2 / d * (if i = j then 1 else 0) * (if k = l then 1 else 0)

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

end

section
variable {Ω : Type*}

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

end

section
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `A n → L` in `L²(P)` along the filter `l`, entrywise: every entry of `L` is in `L²(P)` and
`‖A_n(·)_ij - L(·)_ij‖_{L²(P)} → 0` for all `i, j`. -/
def TendstoInL2 {ι : Type*} (P : Measure Ω) (A : ι → Ω → Matrix (Fin d) (Fin d) ℝ)
    (l : Filter ι) (L : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun ω => A n ω i j - L ω i j) 2 P) l (𝓝 0)

/-- The Brownian value on `SL(d)` at time `T`, the entrywise `L²` limit of the dyadic
Euler products for right multiplication, chosen modulo null sets. -/
def brownianSL {P : Measure Ω} {G : ℝ≥0 → Ω → Mat d}
    (_hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) : Ω →ₘ[P] Mat d :=
  Classical.epsilon (fun L : Ω →ₘ[P] Mat d ↦
    TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L)

end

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

/-- The conditions (e.tree.data) on numbers `λ_i` (`lam i`) and `λ_ij` (`lam₂ i j`):
`λ_ii = λ_i`, `0 ≤ λ_ij = λ_ji ≤ λ_i ∧ λ_j` and `λ_ik ≥ λ_ij ∧ λ_jk`. -/
def IsTreeData {m : ℕ} (lam : Fin m → ℝ) (lam₂ : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j k, lam₂ i i = lam i ∧ 0 ≤ lam₂ i j ∧ lam₂ i j = lam₂ j i ∧
    lam₂ i j ≤ min (lam i) (lam j) ∧ min (lam₂ i j) (lam₂ j k) ≤ lam₂ i k

namespace RootedMetricTree

variable {m : ℕ} (T : RootedMetricTree m)

/-- The path from the root to `v`, chosen from the proved uniqueness statement
`SimpleGraph.IsTree.existsUnique_path`. -/
noncomputable def path (v : T.V) : T.G.Walk T.root v :=
  (T.isTree.existsUnique_path T.root v).exists.choose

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

/-! ### Hierarchical sampling -/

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

/-- The centre of the ancestor at scale `l` of a cell indexed by `y` at scale `n ≤ l`,
in units of `3^n`. -/
def ancestorCentre (n l : ℤ) (y : Fin d → ℤ) : Fin d → ℤ := fun i ↦
  3 ^ (l - n).toNat * ((y i + 3 ^ (l - n).toNat / 2) / 3 ^ (l - n).toNat)

/-- The first coordinate of the cell pair, for observables that use only the cell matrix. -/
def cellValue (ν : ℝ) (m : ℤ) (c : Vec d) (n : ℤ) (ω : Env d) : Mat d :=
  if 0 < ν then cellMatrix ν m (cube c n) ω else inviscidCellMatrix m c n ω

/-- The finite set of ordered pairs of children of `p` separated by at least `α 3^n₁`. -/
def separatedPairs (α : ℝ) (n₁ n₂ : ℤ) (p : Fin d → ℤ) :
    Set ((Fin d → ℤ) × (Fin d → ℤ)) :=
  {c | c.1 - (3 : ℤ) ^ (n₁ - n₂).toNat • p ∈ cells d n₂ n₁ ∧
       c.2 - (3 : ℤ) ^ (n₁ - n₂).toNat • p ∈ cells d n₂ n₁ ∧
       α * (3 : ℝ) ^ n₁ ≤ ‖latticePt n₂ c.1 - latticePt n₂ c.2‖}

/-- The angle with the prescribed value when either column is zero. -/
def cellAngle (θ₀ : ℝ) (u v : Vec d) : ℝ :=
  if u = 0 ∨ v = 0 then θ₀ else
    InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

/-- The norm `|v_1 ∧ ⋯ ∧ v_k|` of a wedge product of vectors of `ℝ^d`: the square root of the
Gram determinant `det (v_a · v_b)_{a,b}`. -/
noncomputable def wedgeNorm {k : ℕ} (v : Fin k → Fin d → ℝ) : ℝ :=
  Real.sqrt (Matrix.of fun a b => v a ⬝ᵥ v b).det

/-- `a_k := d k (d - k) / (2 (d - 1)(d + 2))` [*Matrix multiplicative chaos*, e.akbk], for `0 ≤ k ≤ d`. -/
noncomputable def aK (d k : ℕ) : ℝ := d * k * ((d : ℝ) - k) / (2 * (d - 1) * (d + 2))

/-- `b_k := k (d - k) / ((d - 1)(d + 2))` [*Matrix multiplicative chaos*, e.akbk], for `0 ≤ k ≤ d`. -/
noncomputable def bK (d k : ℕ) : ℝ := k * ((d : ℝ) - k) / ((d - 1) * (d + 2))

end IFC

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

namespace IFC

/-- The effective diffusivity `σ̄_m(ν)` exists uniquely. -/
theorem existsUnique_effectiveDiffusivity (hd : 2 ≤ d) {P : Measure (Env d)}
    {γ cstar ν : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) (m : ℤ) :
    ∃! s, IsEffectiveDiffusivity P ν m s := by
  sorry

/-- The inviscid solution exists uniquely below a positive shell parameter threshold. -/
theorem existsUnique_isInviscidLimit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u := by
  sorry

/-- Existence of the energy law used to observe the zero-viscosity tensor. -/
theorem exists_isEnergyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ := by
  sorry

/-- The dyadic Euler limit exists uniquely. -/
theorem existsUnique_tendstoInL2_eulerProductRight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) :
    ∃! L : Ω →ₘ[P] Mat d, TendstoInL2 P (fun n : ℕ ↦ eulerProductRight G T (2 ^ n)) atTop L := by
  sorry

/-- Existence of the traceless Brownian driver with covariance `Ĉ`. -/
theorem exists_isSlBrownian (hd : 2 ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (G : ℝ≥0 → Ω → Mat d),
      IsProbabilityMeasure P ∧ IsSlBrownian P G (1 / 2) (1 / 2) := by
  sorry

/-- The unique simple path used in the tree product. -/
theorem existsUnique_rootPath {k : ℕ} (T : RootedMetricTree k) (v : T.V) :
    ∃! p : T.G.Walk T.root v, p.IsPath := by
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

/-- Existence of the joint law of hierarchical samples (Definition 3.1). -/
theorem exists_isSamplingLaw {V : ℕ} (S : SamplingTree d V) :
    ∃ π : PMF (Fin V → Fin d → ℤ), S.IsSamplingLaw π := by
  sorry

/-- Identification of the open cell containing a point. -/
theorem cellOf_eq_of_mem {n : ℤ} {x : Vec d} {z : Fin d → ℤ} (hx : x ∈ cube (latticePt n z) n) :
    cellOf n x = z := by
  sorry

/-- Independent factors for Corollary 3.3(b,c). -/
theorem exists_iIndepFun_brownianSL {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {G₀ : ℝ≥0 → Ω₀ → Mat d}
    (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)) {r : ℕ} (t : Fin r → ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (Xl : Fin r → Ω₁ → Mat d),
      IsProbabilityMeasure P₁ ∧ iIndepFun Xl P₁ ∧
        ∀ j, IdentDistrib (Xl j) (brownianSL hG₀ (t j)) P₁ P₀ := by
  sorry

/-- Theorem 3.2(a), translated cells. -/
theorem tendsto_cells_translated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m : ℕ → ℤ) (n : ℕ → Fin k → ℤ)
    (hn : ∀ N i, n N i ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N i, molecularRatio (ν N) (γ N) cstar (n N i + 2) ≤ R)
    (μ : ℕ → Measure (Vec d)) (hμ : ∀ N, IsProbabilityMeasure (μ N))
    (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) •
      volume.restrict (cube 0 (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr0 : ∀ N, r N ⟨0, hk⟩ = 0)
    (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube 0 (m N - 2))
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (r N i) (r N j) (n N i) (n N j))) atTop (𝓝 (lam i j))) :
    let X : ℕ → Vec d × Env d → Fin k → Mat d × Mat d := fun N p i ↦
      cellPair (P N) (μE N) (ν N) (m N)
        (latticePt (n N i) (cellOf (n N i) (p.1 + r N i))) (n N i) p.2
    IsTreeData (fun i ↦ lam i i) lam ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : RootedMetricTree k), T.height = (fun i ↦ lam i i) →
      T.branchHeight = lam →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀) →
      let Y : Ω₁ → Fin k → Mat d × Mat d := fun ω i ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i),
          Real.exp (-lam i i) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)))
      (∀ᶠ N in atTop, AEMeasurable (X N) ((μ N).prod (P N))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, Integrable (fun p ↦ g (X N p)) ((μ N).prod (P N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(μ N).prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin k → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ u, (∫ ω, g (X N (u, ω)) ∂(P N) -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂μ N) atTop (𝓝 0)) := by
  sorry

/-- Theorem 3.2(b), hierarchical sampling. -/
theorem tendsto_cells_hierarchical (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (V : ℕ) (R : ℝ) (Kb : ℕ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (S : ℕ → SamplingTree d V)
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hrule : ∀ N v, ((S N).addr v).isSome = ((S 0).addr v).isSome)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) ((S N).outer) (μE N))
    (hϱ : ∀ N v, molecularRatio (ν N) (γ N) cstar ((S N).scale v + 2) ≤ R)
    (lam : Fin V → ℝ)
    (hlim : ∀ v, Tendsto (fun N ↦ height (ν N) (γ N) cstar (S N).outer ((S N).scale v))
      atTop (𝓝 (lam v)))
    (π : ℕ → PMF (Fin V → Fin d → ℤ)) (hπ : ∀ N, (S N).IsSamplingLaw (π N)) :
    let lam₂ : Fin V → Fin V → ℝ := fun v w ↦
      ⨆ u : {u : Fin V // (∃ k : ℕ, (S 0).parent^[k] v = u) ∧ ∃ k : ℕ, (S 0).parent^[k] w = u},
        lam u
    let X : ℕ → (Fin V → Fin d → ℤ) × Env d → Fin V → Mat d × Mat d := fun N p v ↦
      cellPair (P N) (μE N) (ν N) (S N).outer
        (latticePt ((S N).scale v) (p.1 v)) ((S N).scale v) p.2
    IsTreeData lam lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : RootedMetricTree V), T.height = lam → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      IsEdgeFamily T P₁ Ξ P₀ (brownianSL hG₀) →
      let Y : Ω₁ → Fin V → Mat d × Mat d := fun ω v ↦
        (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v),
          Real.exp (-lam v) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)).transpose *
            T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)))
      (∀ᶠ N in atTop, AEMeasurable (X N) ((π N).toMeasure.prod (P N))) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop,
          Integrable (fun p ↦ g (X N p)) ((π N).toMeasure.prod (P N))) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ p, g (X N p) ∂(π N).toMeasure.prod (P N)) atTop
          (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin V → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ q, (∫ ω, g (X N (q, ω)) ∂(P N) -
            ∫ ω, g (Y ω) ∂P₁) ^ 2 ∂(π N).toMeasure) atTop (𝓝 0)) := by
  sorry

/-- Corollary 3.3(a), a uniform cell. -/
theorem tendsto_cell_uniform (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam)) :
    let X : ℕ → (Fin d → ℤ) → Env d → Mat d × Mat d := fun N y ω ↦
      cellPair (P N) (μE N) (ν N) (m N) (latticePt (n N) y) (n N) ω
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let Y : Ω₀ → Mat d × Mat d := fun ω ↦
        (brownianSL hG₀ lam.toNNReal ω, Real.exp (-lam) •
          ((brownianSL hG₀ lam.toNNReal ω).transpose *
            brownianSL hG₀ lam.toNNReal ω))
      (∀ᶠ N in atTop, ∀ y ∈ cells d (n N) (m N - 2), AEMeasurable (X N y) (P N)) ∧
      (∀ g : (Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) ∧
      (∀ g : Mat d × Mat d → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cells d (n N) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₀ ∧
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2)) (fun y ↦ g (X N y ω))
          ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₀))) := by
  sorry

/-- Corollary 3.3(b), nested cells. -/
theorem tendsto_cells_nested (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 1 ≤ r) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m : ℕ → ℤ) (n : ℕ → Fin r → ℤ)
    (hanti : ∀ N, Antitone (n N)) (hn : ∀ N, n N ⟨0, hr⟩ ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) Nat.zero_lt_one⟩ + 2) ≤ R)
    (lam : Fin r → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hlim : ∀ j, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N j)) atTop (𝓝 (lam j))) :
    let last : Fin r := ⟨r - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr) Nat.zero_lt_one⟩
    let X : ℕ → (Fin d → ℤ) → Env d → Fin r → Mat d × Mat d := fun N y ω j ↦
      cellPair (P N) (μE N) (ν N) (m N)
        (latticePt (n N last) (ancestorCentre (n N last) (n N j) y)) (n N j) ω
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin r → Ω₁ → Mat d), iIndepFun Xl P₁ →
      (∀ j : Fin r, IdentDistrib (Xl j) (brownianSL hG₀
        (lam j - if (j : ℕ) = 0 then 0 else lam ⟨(j : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).toNNReal) P₁ P₀) →
      let Y : Ω₁ → Fin r → Mat d × Mat d := fun ω j ↦
        ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod,
          Real.exp (-lam j) •
            ((((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod.transpose *
              (((List.finRange r).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod))
      (∀ᶠ N in atTop, ∀ y ∈ cells d (n N last) (m N - 2), AEMeasurable (X N y) (P N)) ∧
      (∀ g : (Fin r → Mat d × Mat d) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N last) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Fin r → Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ y ∈ cells d (n N last) (m N - 2), Integrable (fun ω ↦ g (X N y ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N last) (m N - 2))
          (fun y ↦ g (X N y ω)) ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ i j : Fin r, lam i = lam j → ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N last)
          (m N - 2)) fun y ↦ opNorm ((X N y ω i).1 - (X N y ω j).1) ^ p)
          ∂(P N)) atTop (𝓝 0)) := by
  sorry

/-- Corollary 3.3(c), separated cells. -/
theorem tendsto_cells_separated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2)
    (μE : ℕ → Env d → VectorMeasure (Vec d) (Mat d))
    (hμE : ∀ᶠ N in atTop, ν N = 0 → IsEnergyMeasure (P N) (m N) (μE N))
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n₂ N + 2) ≤ R) (lam₁ lam₂ : ℝ)
    (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂)) :
    let Pairs := fun N ↦ separatedPairs (d := d) α (n₁ N) (n₂ N)
    let X : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → Env d → (Mat d × Mat d) × (Mat d × Mat d) :=
      fun N c ω ↦
        (cellPair (P N) (μE N) (ν N) (m N) (latticePt (n₂ N) c.1) (n₂ N) ω,
          cellPair (P N) (μE N) (ν N) (m N) (latticePt (n₂ N) c.2) (n₂ N) ω)
    let E : ℕ → ((Mat d × Mat d) × (Mat d × Mat d) → ℝ) → Env d → ℝ := fun N g ω ↦
      avg (cells d (n₁ N) (m N - 2)) fun p ↦
        (∑ᶠ c : Pairs N p, g (X N c ω)) / Nat.card (Pairs N p)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin 3 → Ω₁ → Mat d), iIndepFun Xl P₁ →
      IdentDistrib (Xl 0) (brownianSL hG₀ lam₁.toNNReal) P₁ P₀ →
      IdentDistrib (Xl 1) (brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      IdentDistrib (Xl 2) (brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      let Y : Ω₁ → (Mat d × Mat d) × (Mat d × Mat d) := fun ω ↦
        ((Xl 1 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 1 ω * Xl 0 ω).transpose * (Xl 1 ω * Xl 0 ω))),
          (Xl 2 ω * Xl 0 ω, Real.exp (-lam₂) • ((Xl 2 ω * Xl 0 ω).transpose * (Xl 2 ω * Xl 0 ω))))
      (∀ᶠ N in atTop, ∀ p ∈ cells d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
        AEMeasurable (X N c) (P N)) ∧
      (∀ g : ((Mat d × Mat d) × (Mat d × Mat d)) →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) ∧
      (∀ g : (Mat d × Mat d) × (Mat d × Mat d) → ℝ, Continuous g →
        (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ p ∈ cells d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
          Integrable (fun ω ↦ g (X N c ω)) (P N)) ∧
        Integrable (fun ω ↦ g (Y ω)) P₁ ∧
        Tendsto (fun N ↦ ∫ ω, E N g ω ∂(P N)) atTop (𝓝 (∫ ω, g (Y ω) ∂P₁))) := by
  sorry

/-- Corollary 3.4(b), logarithmic wedge law and all nonnegative moments. -/
theorem tendsto_wedge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ d) (e : Fin k → Vec d)
    (he : ∀ a b, (e a ⬝ᵥ e b) = if a = b then 1 else 0) :
    let w : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      wedgeNorm fun a ↦ cellValue (ν N) (m N) (latticePt (n N) y) (n N) ω *ᵥ e a
    (∀ g : EReal →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2))
          (fun y ↦ g (ENNReal.log (ENNReal.ofReal (w N y ω)))) ∂(P N)) atTop
        (𝓝 (∫ x, g (x : EReal)
          ∂gaussianReal (aK d k * lam) (bK d k * lam).toNNReal))) ∧
    ∀ p : ℝ, 0 ≤ p →
      Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2))
          fun y ↦ w N y ω ^ p) ∂(P N)) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (k * (d - k) / (d - 1) * growthExponent d p * lam)))) := by
  sorry

/-- Corollary 3.4(c), law and limiting mean of the log-sine of the angle. -/
theorem tendsto_log_sin_angle (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 ≤ ν N)
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e₁ e₂ : Vec d) (he : (e₁ ⬝ᵥ e₁) = 1 ∧ (e₂ ⬝ᵥ e₂) = 1 ∧ (e₁ ⬝ᵥ e₂) = 0)
    (θ₀ : ℝ) (hθ₀ : 0 ≤ θ₀ ∧ θ₀ ≤ Real.pi) :
    let θQ : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      let B := cellValue (ν N) (m N) (latticePt (n N) y) (n N) ω
      cellAngle θ₀ (B *ᵥ e₁) (B *ᵥ e₂)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let θ : Ω₀ → ℝ := fun ω ↦
        cellAngle θ₀ (brownianSL hG₀ lam.toNNReal ω *ᵥ e₁)
          (brownianSL hG₀ lam.toNNReal ω *ᵥ e₂)
      (∀ g : EReal →ᵇ ℝ,
        Tendsto (fun N ↦ ∫ ω, avg (cells d (n N) (m N - 2))
            (fun y ↦ g (ENNReal.log (ENNReal.ofReal (Real.sin (θQ N y ω))))) ∂(P N))
          atTop (𝓝 (∫ ω, g (ENNReal.log (ENNReal.ofReal (Real.sin (θ ω)))) ∂P₀))) ∧
      Integrable (fun ω ↦ Real.log (Real.sin (θ ω))) P₀ ∧
      ∫ ω, Real.log (Real.sin (θ ω)) ∂P₀ = -(d * lam) / ((d - 1) * (d + 2)) := by
  sorry

end IFC

end
end IntermittencyChallenge
end
