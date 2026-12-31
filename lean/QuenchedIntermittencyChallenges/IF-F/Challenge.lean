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
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.Pi
/-! # The intermittent field of a self-similar random incompressible flow

*The intermittent field*, Theorem 3.11 (`t.F`), on the shell-law space `Ω = 𝒥^ℤ`. Viscosity is a separate positive
parameter. The statements use compact Mathlib definitions because the library definitions exceed the 1,000-line limit
for a standalone Challenge. *Matrix multiplicative chaos* is *Non-symmetric matrix multiplicative chaos and isotropic
stochastic flows*. The mixed response uses the zero-boundary weak Poisson equation, and distributional derivatives are
paired by integration by parts. The Fourier norm uses zero extension and a unit-vector matrix embedding.

* (a), `e.F.second` and its limit → `secondVariation_rate`, `tendsto_secondVariation`.
* (b), both composition orders and `e.F.difference` → `tendsto_composition_signedDerivative`,
  `coefficient_difference`.
* (c), `e.F.witness`, separation, `e.F.marked` and the composition limits →
  `markedMoment_witness`, `exists_markedMoment_ne`, `tendsto_markedMoment_gradMatrix`,
  `tendsto_markedMoment_composition`.
* *Quenched intermittency*, Proposition 3.7: the well-posedness of the inviscid field and its two law comparisons → `not_separableChaos`.

The limit clauses use errors along laws with fixed zero-shell marginal. The shell indices in
the limit clauses need only satisfy the stated ordering. The composition limits allow any
positive amplitude and require the extra inner map to live on its own independent product
factor. The moment bound suffices for that map. The law comparison is witnessed by a scalar
pairing. The zero-trace Poisson characterization retains the boundary condition.

Divergence of the shell series leaves `ν I`. Epsilon choices are arbitrary where their predicates
have no witness. The triadic formula gives zero if its normalizing expectation vanishes.
The well-posedness targets cover viscous solutions and the inviscid limit almost surely,
effective diffusivity for positive viscosity, weak responses for L² data, C¹ responses for
C² shell forcings, and the separable chaos at each point and finite cutoff. The existence
target gives isotropic shell models with one fixed zero-shell law. The columns of the mixed and
composition responses are gradients by their defining Poisson and potential formulas. The kernel
and noise existence results in *Matrix multiplicative chaos* include `exists_satisfiesK2`, `exists_isSepNoise` and
`exists_isTriadicNoise`. The joint version and cutoff limits are supplied there by `exists_isJointVersion_sepChaos`,
`exists_isSepChaosLimit` and `exists_tendsto_matPairing_triadicE`.

`IF-F.Solution` proves the targets from the library through the bridges.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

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

/-- The first coordinate vector `e₁`. -/
def e₁ (d : ℕ) : Vec d := fun i ↦ if (i : ℕ) = 0 then 1 else 0

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

/-! ### D. Cell gradients and effective diffusivity -/

/-- `J_m(x)`: the matrix whose `k`-th column is `∇u_m[e_k](x)`, `u_m[ξ]` the solution in `□_m` for
the field `𝐚_m` with the boundary values `ξ·x`. -/
def gradMatrix (ν : ℝ) (m : ℤ) (ω : Env d) (x : Vec d) : Mat d :=
  Matrix.of fun i k ↦ (solution (cube 0 m) (coeffField ν m ω) (Pi.single k 1)).2 x i

/-- `s = σ̄_m(ν)`, the effective diffusivity of `𝐚_m`: for every unit vector `ξ`, the mean energy of
the Dirichlet problem for `𝐚_m` in `□_L` with the boundary values `ξ·x` converges to `s`. -/
def IsEffectiveDiffusivity (P : Measure (Env d)) (ν : ℝ) (m : ℤ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ ξ : Vec d, vnorm ξ = 1 → Tendsto (fun L : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
    (⨍ x in cube 0 L, ν * vnorm ((solution (cube 0 L) (coeffField ν m ω) ξ).2 x) ^ 2) ∂P)
    atTop (𝓝 (ENNReal.ofReal s))

/-- The effective diffusivity `σ̄_m(ν)` of `𝐚_m` (`effectiveDiffusivity_wellPosed`). -/
def effectiveDiffusivity (P : Measure (Env d)) (ν : ℝ) (m : ℤ) : ℝ :=
  Classical.epsilon (IsEffectiveDiffusivity P ν m)

/-- The height `H_m(l) = ½ log ((ϱ_{l+2} + 3^{2γ(m-l-2)}) / (ϱ_{l+2} + 1))`, `l ≤ m - 2`.
The shared vocabulary introduces this logarithmic height here so Lean gives
auxiliary proofs the same names in the standalone file and in the Solution. -/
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

/-! ### H. The responses of single shells (IF, Theorem F) -/

/-- The unit shell `J^{[k]}(x) = 3^{-γ(m-k)} 𝐣_{m-k}(3^{m-k} x)`. -/
def unitShell (γ : ℝ) (m : ℤ) (k : ℕ) (ω : Env d) (x : Vec d) : Mat d :=
  (3 : ℝ) ^ (-(γ * ((m : ℝ) - k))) • ω (m - k) ((3 : ℝ) ^ (m - k : ℤ) • x)

/-- `s = (v, ∇v)`, where `v ∈ H¹₀(□_0)` is the weak solution of `-Δv = ∇·F`. -/
def IsResponse (F : Vec d → Vec d) (s : (Vec d → ℝ) × (Vec d → Vec d)) : Prop :=
  IsH10 (cube 0 0) s.1 s.2 ∧
    ∀ φ, IsTest (cube 0 0) φ → ∫ x in cube 0 0, (s.2 x + F x) ⬝ᵥ grad φ x = 0

/-- The gradient of the weak solution `v ∈ H¹₀(□_0)` of `-Δv = ∇·F`. -/
def responseGrad (F : Vec d → Vec d) : Vec d → Vec d := (Classical.epsilon (IsResponse F)).2

/-- `v` is the weak solution in `H¹₀(□_0) ∩ C¹(□̄_0)` of `-Δv = ∇·F`, extended by zero. -/
def IsC1Response (F : Vec d → Vec d) (v : Vec d → ℝ) : Prop :=
  ContDiffOn ℝ 1 v (closure (cube 0 0)) ∧ (∀ x ∉ closure (cube 0 0), v x = 0) ∧
    ∃ Dv, IsResponse F (v, Dv)

/-- The vector potential `ψ` of the field `J`: `ψ_a` is the `C¹` solution of `-Δψ_a = ∇·(J e_a)`. -/
def shellPotential (J : Vec d → Mat d) (x : Vec d) : Vec d :=
  fun a ↦ Classical.epsilon (IsC1Response fun y ↦ J y *ᵥ Pi.single a 1) x

/-- `ψ₁ · ∇v_{0,e}`, with `ψ₁` the potential of `J₁` and `-Δv_{0,e} = ∇·(J₀ e)`. -/
def compositionPotential (J₀ J₁ : Vec d → Mat d) (e : Vec d) (x : Vec d) : ℝ :=
  shellPotential J₁ x ⬝ᵥ grad (Classical.epsilon (IsC1Response fun y ↦ J₀ y *ᵥ e)) x

theorem flipShell_skew (J : Shell d) (x : Vec d) : (-J x)ᵀ = -(-J x) := by
  simp [J.skew x]

/-- The shells, with the sign of `𝐣_k` changed. -/
def flipShell (k : ℤ) (ω : Env d) : Env d :=
  Function.update ω k ⟨fun x ↦ -ω k x, (ω k).contDiff.neg, flipShell_skew (ω k)⟩

/-- `δB = ¼ ∑_{s₀,s₁ = ±} s₀ s₁ B_{s₀ s₁}`, `B(x) = J_m(3^m x)`, where `𝐣_{m-k_i}` is replaced by
`s_i 𝐣_{m-k_i}`. -/
def secondVariation (ν : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : Env d) (x : Vec d) : Mat d :=
  let B (ω' : Env d) : Mat d := gradMatrix ν m ω' ((3 : ℝ) ^ m • x)
  (1 / 4 : ℝ) • (B ω - B (flipShell (m - k₁) ω) - B (flipShell (m - k₀) ω) +
    B (flipShell (m - k₁) (flipShell (m - k₀) ω)))

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

namespace SecondOrder

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `C¹(D̄)` potential of a single forcing, extended by zero as in `IsC1Response`. -/
def responseC1 (F : Vec d → Vec d) : Vec d → ℝ := Classical.epsilon (IsC1Response F)

/-- The second coordinate vector in dimension at least two. -/
def e₂ (d : ℕ) (hd : 2 ≤ d) : Vec d := Pi.single ⟨1, Nat.lt_of_succ_le hd⟩ 1

/-- The Fourier formula for the squared matrix Hˢ norm. -/
def sobolevNormSq (s : ℝ)
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ∑ i, ∑ j, ‖FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin d) => ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2

/-- The dual H⁻ˢ norm, using matrix test functions. -/
def sobolevNegNorm (s : ℝ)
    (L : (Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) → ℝ) : ℝ≥0∞ :=
  ⨆ (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (_ : sobolevNormSq s Φ ≤ 1), ‖L Φ‖ₑ

/-- Evaluate a matrix of scalar test functions. -/
def testMatrix
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => Φ i j x

/-- The Jacobian for vector fields in Euclidean coordinates. -/
def jacobian (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i

/-- Skew-sector coefficient of the isotropic covariance. -/
def lambdaOmega (d : ℕ) (σΩ2 : ℝ) : ℝ := 2 * σΩ2 / (d - 1)

/-- Symmetric-sector coefficient of the isotropic covariance. -/
def lambdaS (d : ℕ) (σS2 : ℝ) : ℝ := 2 * d * σS2 / ((d - 1) * (d + 2))

/-- The isotropic trace-free covariance tensor. -/
def isoTensor (d : ℕ) (σS2 σΩ2 : ℝ) (i j k l : Fin d) : ℝ :=
  (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0) * (if j = l then 1 else 0)
    + (lambdaS d σS2 - lambdaOmega d σΩ2) / 2 * (if i = l then 1 else 0)
      * (if j = k then 1 else 0)
    - lambdaS d σS2 / d * (if i = j then 1 else 0) * (if k = l then 1 else 0)

/-- The integrated scale covariance. -/
def kernelK (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..t, k₀ (Real.exp s • (x - y))

/-- The (K2) convolution kernel condition of *Matrix multiplicative chaos*. -/
def SatisfiesK2 (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < κ₀ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ (∀ z, 0 ≤ φ z) ∧
    tsupport φ ⊆ Metric.ball 0 (1 / 2) ∧ ∫ z, φ z ^ 2 = 1 ∧
    ∀ z, k₀ z = κ₀ * ∫ y, φ y * φ (y - z)

/-- The Gaussian driving field of the continuous separable chaos. -/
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

/-- The independent Gaussian driving fields of the triadic chaos. -/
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

/-- An increment on the uniform time mesh. -/
def meshIncrement (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (T : ℝ≥0) (N j : ℕ)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  G ((j + 1) * T / N) ω - G (j * T / N) ω

/-- The Euler product, with the latest increment on the left. -/
def eulerProduct (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (T : ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((List.range N).reverse.map fun j => 1 + β • meshIncrement G T N j ω).prod

/-- Entrywise convergence in L² of a matrix-valued random variable. -/
def TendstoInL2 {ι : Type*} (P : Measure Ω) (A : ι → Ω → Matrix (Fin d) (Fin d) ℝ)
    (l : Filter ι) (L : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, MemLp (fun ω => L ω i j) 2 P) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun ω => A n ω i j - L ω i j) 2 P) l (𝓝 0)

/-- The expectation of the normalized trace of the one-step exponential. -/
def mBeta (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Mat d) (β : ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (β • X 0 ω 0)).trace ∂P

/-- The ordered triadic product, with the latest exponential on the left. -/
def triadicE (P : Measure Ω) (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Mat d) (β : ℝ) (N : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  mBeta P X β ^ (-((N : ℤ) + 1)) •
    ((List.range (N + 1)).reverse.map fun k => NormedSpace.exp (β • X k ω x)).prod

/-- The pointwise ordered-chaos limit, as a class modulo equality almost surely. -/
def sepChaos (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d) (β : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) : Ω →ₘ[P] Mat d :=
  Classical.epsilon (fun L : Ω →ₘ[P] Mat d ↦
    TendstoInL2 P (fun n : ℕ ↦ eulerProduct (fun s ω ↦ X s ω x) β t (2 ^ n)) atTop L)

/-- A jointly measurable version of the ordered chaos at each time. -/
def IsJointVersion (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d) : Prop :=
  (∀ t, Measurable (Function.uncurry (E' t))) ∧
    ∀ t x, (fun ω ↦ E' t ω x) =ᵐ[P] sepChaos P X β t x

/-- The C¹ norm on a compact set. -/
def c1NormOn (K : Set (Vec d)) (f : Vec d → Vec d) : ℝ≥0∞ :=
  (⨆ x ∈ K, ‖f x‖ₑ) + ⨆ x ∈ K, ‖fderiv ℝ f x‖ₑ

/-- The two signed maps of a single shell, with independent auxiliary randomness. -/
def IsSingleShellMap (P : ℕ → Measure (Env d)) (γ : ℕ → ℝ) (m : ℕ → ℤ) (k : ℕ)
    (c₀ : ℝ) {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Φ : ℕ → Bool → Env d → Ω' → Vec d → Vec d) : Prop :=
  0 < c₀ ∧
  (∀ N b, Measurable fun q : (Env d × Ω') × Vec d ↦ Φ N b q.1.1 q.1.2 q.2) ∧
  (∀ N b ω ω', Set.MapsTo (Φ N b ω ω') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0)) ∧
  (∀ N b ω ω', ContDiffOn ℝ 1 (Φ N b ω ω') (cube (0 : Vec d) 0)) ∧
  ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube (0 : Vec d) 0 → ∀ p : ℝ, 1 ≤ p → ∀ b : Bool,
    Tendsto (fun N ↦ ∫⁻ q, c1NormOn K' (fun x ↦
        (γ N) ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x) - (if b then c₀ else -c₀) •
          shellPotential (fun y ↦ unitShell (γ N) (m N) k q.1 ((3 : ℝ) ^ k • y)) x) ^ p
        ∂((P N).prod Q)) atTop (𝓝 0)

/-- The zero-extended inviscid gradient paired with a test matrix. -/
def signedGradientPairing (ω : Env d)
    (Φ : EuclideanSpace ℝ (Fin d) → Mat d) : ℝ :=
  (∑ i, ∑ k, -∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
      (Pi.single k 1 ⬝ᵥ WithLp.ofLp x)) *
        fderiv ℝ (fun y ↦ Φ y i k) x (EuclideanSpace.single i 1)) +
    ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Φ x k k

end SecondOrder

open SecondOrder

/-- Isotropic models satisfying Definition 2.1 exist for sufficiently small positive `cstar`.
The shell assumptions are Assumptions 2.1 and 2.2 of [AZ], *Anomalous scaling of structure functions in self-similar random incompressible flows*. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  sorry

/-- At sufficiently small positive `cstar`, the same zero-shell law is realized by isotropic
models at every `γ ∈ (0, 1/4]`. -/
theorem exists_fixed_law (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∃ μ₀ : Measure (Shell d), ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ P : Measure (Env d),
        IsShellModel P γ cstar ∧ IsRotationInvariant P ∧ P.map (fun ω ↦ ω 0) = μ₀ := by
  sorry

/-- The shell series converges almost surely at every point and scale. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  sorry

/-- The viscous Dirichlet solution exists almost surely and its value and gradient are unique modulo null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  sorry

/-- The effective diffusivity is the unique positive limit in its defining characterization. -/
theorem effectiveDiffusivity_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar ν : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar)
    (hν : 0 < ν) (m : ℤ) :
    IsEffectiveDiffusivity P ν m (effectiveDiffusivity P ν m) ∧
      ∀ s, IsEffectiveDiffusivity P ν m s → s = effectiveDiffusivity P ν m := by
  sorry

/-- The weak Poisson response exists, and the potential and gradient are unique modulo null sets. -/
theorem responseGrad_wellPosed [NeZero d] (F : Vec d → Vec d)
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    ∃ v, IsResponse F (v, responseGrad F) ∧
      ∀ s, IsResponse F s → s.1 =ᵐ[volume.restrict (cube (0 : Vec d) 0)] v ∧
        s.2 =ᵐ[volume.restrict (cube (0 : Vec d) 0)] responseGrad F := by
  sorry

/-- The C¹ response to a C² shell times a vector exists and is unique, including its values used in the marks. -/
theorem responseC1_wellPosed [NeZero d] (J : Vec d → Mat d) (hJ : ContDiff ℝ 2 J) (e : Vec d) :
    IsC1Response (fun x ↦ J x *ᵥ e) (responseC1 fun x ↦ J x *ᵥ e) ∧
      ∀ v, IsC1Response (fun x ↦ J x *ᵥ e) v → v = responseC1 fun x ↦ J x *ᵥ e := by
  sorry

/-- Existence and uniqueness of the continuous separable ordered chaos at each point and finite cutoff. -/
theorem sepChaos_wellPosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Mat d)
    (σS2 σΩ2 : ℝ) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    let IsLimit := fun L : Ω →ₘ[P] Mat d ↦
      TendstoInL2 P (fun n : ℕ ↦ eulerProduct (fun s ω ↦ X s ω x) β t (2 ^ n)) atTop L
    IsLimit (sepChaos P X β t x) ∧ ∀ L, IsLimit L → L = sepChaos P X β t x := by
  sorry

/-- Theorem 3.11(a), (e.F.second). The mixed second variation has an O(γ³ᐟ²) remainder. -/
theorem secondVariation_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (K : ℕ) (hK : 2 ≤ K) :
    ∀ q : ℝ, 2 ≤ q → ∃ C γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ k₀ k₁ : ℕ, k₀ < k₁ → k₁ < K →
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ν : ℝ, 0 < ν → ∀ (m : ℤ) (e : Vec d), e ⬝ᵥ e = 1 →
        let J : ℕ → Env d → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let t : ℕ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * ((m : ℝ) - k)) / effectiveDiffusivity P ν m
        let V : ℕ → Env d → Vec d → Vec d := fun k ω ↦
          responseGrad (fun x ↦ J k ω x *ᵥ e)
        let A : Env d → Vec d → Vec d := fun ω ↦
          responseGrad (fun x ↦ J k₀ ω x *ᵥ V k₁ ω x + J k₁ ω x *ᵥ V k₀ ω x)
        (∫⁻ ω, sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
            (cube (0 : Vec d) 0).indicator
              (fun y ↦ secondVariation ν m k₀ k₁ ω y *ᵥ e - (t k₀ * t k₁) • A ω y)
              (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) ^ q ∂P) ^ (1 / q) ≤
          ENNReal.ofReal (C * γ ^ (3 / 2 : ℝ)) := by
  sorry

/-- Theorem 3.11(a), second sentence. The rescaled variation converges to the mixed response. -/
theorem tendsto_secondVariation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N))
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (m N)) atTop (𝓝 ρ₀))
    (e : Vec d) (he : e ⬝ᵥ e = 1) (q : ℝ) (hq : 2 ≤ q) :
    let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → Env d → Vec d → Vec d := fun N k ω ↦
      responseGrad (fun x ↦ J N k ω x *ᵥ e)
    let A : ℕ → Env d → Vec d → Vec d := fun N ω ↦
      responseGrad (fun x ↦ J N k₀ ω x *ᵥ V N k₁ ω x + J N k₁ ω x *ᵥ V N k₀ ω x)
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    Tendsto (fun N ↦ ∫⁻ ω, sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x,
        (cube (0 : Vec d) 0).indicator
          (fun y ↦ (γ N)⁻¹ • (secondVariation (ν N) (m N) k₀ k₁ ω y *ᵥ e) -
            c₀ ^ 2 • A N ω y)
          (WithLp.ofLp x) ⬝ᵥ (testMatrix Φ x *ᵥ e)) ^ q ∂(P N))
      atTop (𝓝 0) := by
  sorry

/-- Theorem 3.11(b). The signed derivative of the composition converges in both orders. -/
theorem tendsto_composition_signedDerivative (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ k₁ : ℕ) (hk : k₀ < k₁) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    ∀ {Ω₀ Ω₁ : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] (Q₀ : Measure Ω₀) (Q₁ : Measure Ω₁)
      [IsProbabilityMeasure Q₀] [IsProbabilityMeasure Q₁]
      (Φ₀ : ℕ → Bool → Env d → Ω₀ → Vec d → Vec d)
      (Φ₁ : ℕ → Bool → Env d → Ω₁ → Vec d → Vec d),
      IsSingleShellMap P γ m k₀ c₀ Q₀ Φ₀ → IsSingleShellMap P γ m k₁ c₀ Q₁ Φ₁ →
    ∀ (e : Vec d) (p : ℝ), 1 ≤ p →
    ∀ w : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
      tsupport w ⊆ cube (0 : Vec d) 0 →
      let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
        unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
      let divw : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ w y l) x (Pi.single l 1)
      let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x, e ⬝ᵥ F x * divw x
      let δ : ((Bool → Bool → Vec d → Vec d)) → Vec d → Vec d := fun U x ↦
        (1 / 4 : ℝ) • (U true true x - U true false x - U false true x + U false false x)
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₀ N s₀ q.1 q.2.1 ∘ Φ₁ N s₁ q.1 q.2.2) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₀ q.1) (J N k₁ q.1) e x * divw x‖ₑ ^ p
          ∂((P N).prod (Q₀.prod Q₁))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫⁻ q, ‖(γ N)⁻¹ * pairD (δ fun s₀ s₁ ↦
            Φ₁ N s₁ q.1 q.2.2 ∘ Φ₀ N s₀ q.1 q.2.1) +
          c₀ ^ 2 * ∫ x, compositionPotential (J N k₁ q.1) (J N k₀ q.1) e x * divw x‖ₑ ^ p
          ∂((P N).prod (Q₀.prod Q₁))) atTop (𝓝 0) := by
  sorry

/-- Theorem 3.11(b), (e.F.difference). The difference is the gradient of the zero-trace Poisson solution. -/
theorem coefficient_difference [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : Env d)
    (e : Vec d) :
    let J : ℕ → Vec d → Mat d := fun k x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)
    let v : ℕ → Vec d → ℝ := fun k ↦ responseC1 fun x ↦ J k x *ᵥ e
    let ψ₁ : Vec d → Vec d := shellPotential (J k₁)
    let b : ℕ → Vec d → Vec d := fun k x a ↦ ∑ l, fderiv ℝ (fun y ↦ J k y l a) x (Pi.single l 1)
    let V : ℕ → Vec d → Vec d := fun k ↦ responseGrad fun x ↦ J k x *ᵥ e
    let A : Vec d → Vec d :=
      responseGrad fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x
    let zc : Vec d → ℝ := compositionPotential (J k₀) (J k₁) e
    let f : Vec d → ℝ := fun x ↦
      2 * ∑ a, ∑ l, fderiv ℝ (fun y ↦ ψ₁ y a) x (Pi.single l 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (v k₀) y (Pi.single a 1)) x (Pi.single l 1) -
        ψ₁ x ⬝ᵥ (fun l ↦ fderiv ℝ (fun y ↦ b k₀ y ⬝ᵥ e) x (Pi.single l 1)) +
        b k₀ x ⬝ᵥ (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))
    MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) ∧
    ∃ (z : Vec d → ℝ) (Dz : Vec d → Vec d), IsH10 (cube 0 0) z Dz ∧
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), Dz x = A x - grad zc x) ∧
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsH10 (cube 0 0) u Du →
        (∫ x in cube (0 : Vec d) 0, Dz x ⬝ᵥ Du x) =
          ∫ x in cube (0 : Vec d) 0, f x * u x := by
  sorry

/-- Theorem 3.11(c), (e.F.witness). The marked moments have different leading orders. -/
theorem markedMoment_witness (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (Shell d)) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∃ I₀₁ : ℝ, 0 < I₀₁ ∧
      ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
        HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
        (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
      ∃ C : ℝ, ∀ k₀ : ℕ, ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        P.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → Env d → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → Env d → Vec d → Vec d := fun k ω ↦
          responseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → Env d → ℝ := fun k ω ↦
          fderiv ℝ (responseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (e₂ d hd)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            responseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂P
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂P
        let r : ℝ := ((3 : ℝ) ^ k₀)⁻¹
        let d₀₁ : ℝ := 2 * (d + 1) * (d + 3) / ((3 : ℝ) ^ d * d * (d + 2) * (d + 4))
        |𝔐A + d₀₁ * I₀₁ * r ^ d| ≤ C * r ^ (d + 1) ∧
          |𝔐C k₀ (k₀ + 1)| + |𝔐C (k₀ + 1) k₀| ≤ C * r ^ (d + 2) := by
  sorry

/-- Theorem 3.11(c), consequence of (e.F.witness). Both marked composition moments differ from the response. -/
theorem exists_markedMoment_ne (d : ℕ) (hd : 2 ≤ d) (μ₀ : Measure (Shell d)) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∃ kstar : ℕ, ∀ k₀ : ℕ, kstar ≤ k₀ → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        P.map (fun ω ↦ ω 0) = μ₀ → ∀ m : ℤ,
        let J : ℕ → Env d → Vec d → Mat d := fun k ω x ↦
          unitShell γ m k ω ((3 : ℝ) ^ k • x)
        let V : ℕ → Env d → Vec d → Vec d := fun k ω ↦
          responseGrad fun x ↦ J k ω x *ᵥ e₁
        let L : ℕ → Env d → ℝ := fun k ω ↦
          fderiv ℝ (responseC1 fun x ↦ J k ω x *ᵥ e₁) xstar (e₂ d hd)
        let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
        let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
        let 𝔐A : ℝ := ∫ ω, (∫ x in cube (0 : Vec d) 0,
            responseGrad (fun y ↦ J k₀ ω y *ᵥ V (k₀ + 1) ω y + J (k₀ + 1) ω y *ᵥ V k₀ ω y) x ⬝ᵥ
              φ x) * L k₀ ω * L (k₀ + 1) ω ∂P
        let 𝔐C : ℕ → ℕ → ℝ := fun i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
            compositionPotential (J i ω) (J j ω) e₁ x * lap𝔥 x) * L k₀ ω * L (k₀ + 1) ω
              ∂P
        𝔐A ≠ 𝔐C k₀ (k₀ + 1) ∧ 𝔐A ≠ 𝔐C (k₀ + 1) k₀ := by
  sorry

/-- Theorem 3.11(c), (e.F.marked). Signed and unsigned marked expectations agree and converge after rescaling. -/
theorem tendsto_markedMoment_gradMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (P N))
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (ρ₀ : ℝ) (hρ₀ : 0 ≤ ρ₀)
    (hϱ : Tendsto (fun N ↦ molecularRatio (ν N) (γ N) cstar (m N)) atTop (𝓝 ρ₀)) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let V : ℕ → ℕ → Env d → Vec d → Vec d := fun N k ω ↦
      responseGrad fun x ↦ J N k ω x *ᵥ e₁
    let L : ℕ → ℕ → Env d → ℝ := fun N k ω ↦
      fderiv ℝ (responseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (e₂ d hd)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let markB : ℕ → Env d → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (gradMatrix (ν N) (m N) ω ((3 : ℝ) ^ (m N) • x) *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let markδB : ℕ → Env d → ℝ := fun N ω ↦
      (∫ x in cube (0 : Vec d) 0, (secondVariation (ν N) (m N) k₀ (k₀ + 1) ω x *ᵥ e₁) ⬝ᵥ
        φ x) * L N k₀ ω * L N (k₀ + 1) ω
    let 𝔐A : ℕ → ℝ := fun N ↦ ∫ ω, (∫ x in cube (0 : Vec d) 0,
        responseGrad (fun y ↦ J N k₀ ω y *ᵥ V N (k₀ + 1) ω y + J N (k₀ + 1) ω y *ᵥ V N k₀ ω y) x ⬝ᵥ
          φ x) * L N k₀ ω * L N (k₀ + 1) ω ∂(P N)
    let c₀ : ℝ := (cstar * (1 + ρ₀)) ^ (-(1 / 2 : ℝ))
    (∀ N, Integrable (markB N) (P N) ∧ Integrable (markδB N) (P N) ∧
      ∫ ω, markB N ω ∂(P N) = ∫ ω, markδB N ω ∂(P N)) ∧
    Tendsto (fun N ↦ (γ N)⁻¹ * ∫ ω, markB N ω ∂(P N) - c₀ ^ 2 * 𝔐A N)
      atTop (𝓝 0) := by
  sorry

/-- Theorem 3.11(c). The marked composition limits hold for either order, also with the extra inner map. -/
theorem tendsto_markedMoment_composition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (k₀ : ℕ) (μ₀ : Measure (Shell d))
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (hP : ∀ N, IsShellModel (P N) (γ N) cstar)
    (hlaw : ∀ N, (P N).map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (c₀ : ℝ) :
    let e₁ : Vec d := IntermittencyChallenge.e₁ d
    ∀ xstar ∈ cube (0 : Vec d) (-2), ∀ 𝔥 : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) 𝔥 →
      HasCompactSupport 𝔥 → tsupport 𝔥 ⊆ cube (0 : Vec d) (-2) →
      (∃ c : ℝ, ∀ᶠ x in 𝓝 xstar, 𝔥 x = e₁ ⬝ᵥ x + c) →
    ∀ (n : ℕ) (ι : Fin n → ℕ), Function.Injective ι → ∀ j₀ j₁ : Fin n, ι j₀ = k₀ → ι j₁ = k₀ + 1 →
    ∀ {Ω' : Fin n → Type} [∀ j, MeasurableSpace (Ω' j)] (Q : ∀ j, Measure (Ω' j))
      [∀ j, IsProbabilityMeasure (Q j)]
      (Φ : ∀ j, ℕ → Bool → Env d → Ω' j → Vec d → Vec d),
      (∀ j, IsSingleShellMap P γ m (ι j) c₀ (Q j) (Φ j)) →
    let J : ℕ → ℕ → Env d → Vec d → Mat d := fun N k ω x ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • x)
    let L : ℕ → ℕ → Env d → ℝ := fun N k ω ↦
      fderiv ℝ (responseC1 fun x ↦ J N k ω x *ᵥ e₁) xstar (e₂ d hd)
    let φ : Vec d → Vec d := fun x l ↦ fderiv ℝ 𝔥 x (Pi.single l 1)
    let lap𝔥 : Vec d → ℝ := fun x ↦ ∑ l, fderiv ℝ (fun y ↦ φ y l) x (Pi.single l 1)
    let 𝔐C : ℕ → ℕ → ℕ → ℝ := fun N i j ↦ ∫ ω, (-∫ x in cube (0 : Vec d) 0,
        compositionPotential (J N i ω) (J N j ω) e₁ x * lap𝔥 x) * L N k₀ ω * L N (k₀ + 1) ω
          ∂(P N)
    let U : ℕ → Bool → Bool → Env d → (∀ j, Ω' j) → Vec d → Vec d :=
      fun N s₀ s₁ ω ω' ↦ (List.ofFn fun j : Fin n ↦
        Φ j N (if j = j₀ then s₀ else if j = j₁ then s₁ else true) ω (ω' j)).foldl
          (fun F g ↦ g ∘ F) id
    let δ : (Bool → Bool → Vec d → Vec d) → Vec d → Vec d := fun F x ↦
      (1 / 4 : ℝ) • (F true true x - F true false x - F false true x + F false false x)
    let pairD : (Vec d → Vec d) → ℝ := fun F ↦ -∫ x in cube (0 : Vec d) 0, e₁ ⬝ᵥ F x * lap𝔥 x
    (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((P N).prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
    (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦ U N s₀ s₁ q.1 q.2) *
        L N k₀ q.1 * L N (k₀ + 1) q.1 ∂((P N).prod (Measure.pi Q)) -
        c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) ∧
    ∀ {Ω'' : Type} [MeasurableSpace Ω''] (R : Measure Ω'') [IsProbabilityMeasure R]
      (Ψ : ℕ → Ω'' → Vec d → Vec d),
      (∀ N, Measurable fun q : Ω'' × Vec d ↦ Ψ N q.1 q.2) →
      (∀ N ω'', Set.MapsTo (Ψ N ω'') (cube (0 : Vec d) 0) (cube (0 : Vec d) 0)) →
      (∃ p : ℝ, 2 < p ∧ ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube (0 : Vec d) 0 →
        ∃ C : ℝ, ∀ N, lintegral (volume.restrict K') (fun x ↦ lintegral R (fun ω'' ↦ ‖Ψ N ω'' x - x‖ₑ ^ p)) ≤
          ENNReal.ofReal (C * γ N ^ (p / 2))) →
      (j₁ < j₀ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((P N).prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N k₀ (k₀ + 1)) atTop (𝓝 0)) ∧
      (j₀ < j₁ → Tendsto (fun N ↦ (γ N)⁻¹ * ∫ q, pairD (δ fun s₀ s₁ ↦
          U N s₀ s₁ q.1 q.2.1 ∘ Ψ N q.2.2) * L N k₀ q.1 * L N (k₀ + 1) q.1
          ∂((P N).prod ((Measure.pi Q).prod R)) -
          c₀ ^ 2 * 𝔐C N (k₀ + 1) k₀) atTop (𝓝 0)) := by
  sorry

/-- *Quenched intermittency*, Proposition 3.7. Divergence-free tests distinguish the inviscid field from each of the two chaoses. -/
theorem not_separableChaos (d : ℕ) (hd : 2 ≤ d) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      (∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d),
          IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) ∧
            ∀ u, IsInviscidLimit m ξ ω u → u = inviscidSolution m ξ ω) ∧
      ∃ b : ℝ, 0 < b ∧ (∀ i j : Fin d,
        ∫ ω, inviscidCellMatrix 0 0 (-2) ω i j ∂P = b * (1 : Mat d) i j) ∧
      let pair : Env d → (EuclideanSpace ℝ (Fin d) → Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
        fun ω w e ↦ b⁻¹ * signedGradientPairing ω (fun x ↦ Matrix.vecMulVec (w x) e)
      (∀ᵐ ω ∂P, ∀ (e : Fin d → ℝ) (w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) w → HasCompactSupport w →
        tsupport w ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
        (∀ x, (jacobian w x).trace = 0) → pair ω w e = 0) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U → U.Nonempty →
        U ⊆ WithLp.ofLp ⁻¹' cube (0 : Vec d) 0 →
      ∃ w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧
        tsupport w ⊆ U ∧ (∀ x, (jacobian w x).trace = 0) ∧ w ≠ 0 ∧
        ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
          (∀ β : ℝ, β ≠ 0 → β ^ 2 < d →
            ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
              (E' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              IsSepNoise P' X (1 / 2) (1 / 2) k₀ →
              IsJointVersion P' X β E' →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun t : ℝ≥0 ↦
                eLpNorm (fun ω' ↦ (∫ x, w x ⬝ᵥ (E' t ω' x *ᵥ e)) - Z ω') 2 P') atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z P P') ∧
          ∀ k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
            ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
              (X : ℕ → Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
              IsTriadicNoise P' X (1 / 2) (1 / 2) k₀ →
              (∀ k, @Measurable _ _ _ Matrix.instMeasurableSpace (Function.uncurry (X k))) →
            ∀ β : ℝ, 0 < |β| → |β| < α₀ →
            ∀ Z : Ω' → ℝ, MemLp Z 2 P' →
              Tendsto (fun N : ℕ ↦ eLpNorm (fun ω' ↦
                (∫ x, w x ⬝ᵥ (triadicE P' X β N ω' x *ᵥ e)) - Z ω') 2 P')
                atTop (𝓝 0) →
              ¬ IdentDistrib (fun ω ↦ pair ω w e) Z P P' := by
  sorry

end
end IntermittencyChallenge
end
