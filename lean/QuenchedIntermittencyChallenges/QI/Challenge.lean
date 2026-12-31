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
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Conditional
/-! # Quenched intermittency

The compact definitions restate the formal library's vocabulary using Mathlib alone.
The library's definitions and supporting infrastructure would exceed the 1,000-line
Challenge limit. [AZ] is Armstrong and Zahedi's *Anomalous scaling of structure
functions in self-similar random incompressible flows*. [AZ3] is their *The
intermittent field of a self-similar random incompressible flow*. This file covers the principal results of §3. It leaves out the
auxiliary estimates used in their proofs and the setup for other papers. The two
cache resets keep Lean's generated proof names aligned with the separate vocabulary
modules imported by the Solution.

* `lower_bounds_and_quenched_exponents` gives Theorems 4.1 and 4.3 and Corollaries
  3.2 and 3.8. The positive-viscosity bounds share `C₁` and `γstar`, and the two
  viscosity regimes share the order-range constant `cflat`. Corollary 4.8(c) writes
  the strict sublevel of the infimum as existence of a unit slope in that sublevel.
* `flat_zone_prob_le` gives Proposition 4.4. `laws_with_propertyAN` gives all three
  cases of Proposition 4.6, using standard Borel conditional laws in the atomless case.
* `no_flat_zones` gives Theorem 4.7(a)–(c). Positivity on every open subset gives
  the closed-support assertion in (c). `centralNinthLimit_not_mem` gives the
  final sentence. The two full-measure events can be intersected.
* `separation` gives Theorem 4.10(a)–(c), for both viscosity regimes. The target
  `gaussianComponent_of_gaussian` gives its Gaussian-shell specialization.
* `exists_isShellModel` and `exists_model_AN_gaussian` witness the model assumptions.
  The summability and well-posedness targets validate the underlying objects.

The structure-function and dissipation integrals use almost-everywhere measurable
integrands under the model assumptions. The complements of the lower-bound events
can be replaced with measurable hulls of equal outer measure. Exponent choices take
proofs of existence and uniqueness on their ranges. The extended-real logarithm
takes the value `-∞` at zero. The pointwise coefficient series uses `ν I` at points of
divergence. The cell formulas are used for contained cells, and the initial depths
below two do not affect the logarithmic limits.

`QI.Solution` proves the targets from the library through correspondence lemmas.
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Distributions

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

/-! ### B. The shell model of [AZ], Assumptions 2.1 and 2.2 -/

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

/-- The block length `h = ⌈κ |log₃ γ|⌉`. -/
def blockLength (κ γ : ℝ) : ℤ := ⌈κ * |Real.logb 3 γ|⌉

/-- `A_d(p) = p(p + d) / (2(d + 2))`. -/
def growthExponent (d : ℕ) (p : ℝ) : ℝ := p * (p + d) / (2 * (d + 2))

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

/-! ### D. Cell matrices, energies and the effective diffusivity -/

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

-- Keeping this shared definition preserves the auxiliary proof names used by the inviscid cell matrix.
/-- The height `H_m(l) = ½ log ((ϱ_{l+2} + 3^{2γ(m-l-2)}) / (ϱ_{l+2} + 1))`, `l ≤ m - 2`. -/
def height (ν γ cstar : ℝ) (m l : ℤ) : ℝ :=
  1 / 2 * Real.log ((molecularRatio ν γ cstar (l + 2) + (3 : ℝ) ^ (2 * γ * (m - l - 2))) /
    (1 + molecularRatio ν γ cstar (l + 2)))

/-- The structure function `𝒮_p(m; n) = E ⨍_{Q ∈ 𝒞_n(□_{m-2})} |𝔹_Qᵗ e'|^p`. -/
def structureFn (P : Measure (Env d)) (ν : ℝ) (e' : Vec d) (p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun z ↦
    vnorm ((cellMatrix ν m (cube (latticePt n z) n) ω)ᵀ *ᵥ e') ^ p) ∂P

/-! ### E. The inviscid limit -/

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

/-- The inviscid structure function `𝒮⁰_p(N)`, at the outer scale `0` and cells of scale `-N`. -/
def inviscidStructureFn (P : Measure (Env d)) (e' : Vec d) (p : ℝ) (N : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d (-N) (-2)) fun z ↦
    vnorm ((inviscidCellMatrix 0 (latticePt (-N) z) (-N) ω)ᵀ *ᵥ e') ^ p) ∂P

/-! ### F. The sphere -/

/-- The uniform probability measure `σ` on the unit sphere `𝕊^{d-1}`. -/
def sphereProb (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-! ### G. The energy measure -/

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

/-- `𝒟_q(N) = E ⨍_{Q ∈ 𝒞_{-N}(□_{-2})} ∫ (ξ·𝕐_Q ξ)^q dσ(ξ)`, `𝕐_Q = |Q|⁻¹ M_γ(Q)`, for the energy
measure `μ` at the outer scale `0`. -/
def dissipationMoment (P : Measure (Env d)) (μ : Env d → VectorMeasure (Vec d) (Mat d)) (q : ℝ)
    (N : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d (-N) (-2)) fun z ↦
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (ξ.1.ofLp ⬝ᵥ
      ((volume (cube (latticePt (-N) z) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) z) (-N))) *ᵥ
        ξ.1.ofLp) ^ q ∂sphereProb d) ∂P

/-! ### J. Exponents and the property (AN) -/

/-- `x = ξ_p`: for every unit vector `e'`, `N⁻¹ log₃ 𝒮⁰_p(N) → x` as `N → ∞`. -/
def IsInviscidExponent (P : Measure (Env d)) (p x : ℝ) : Prop :=
  ∀ e' : Vec d, vnorm e' = 1 → Tendsto (fun N : ℕ ↦
    ENNReal.log (inviscidStructureFn P e' p N) * ((N * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))

/-- `x = μ_q`: for every energy measure, `N⁻¹ log₃ 𝒟_q(N) → x` as `N → ∞`. -/
def IsDissipationExponent (P : Measure (Env d)) (q x : ℝ) : Prop :=
  ∀ μ, IsEnergyMeasure P 0 μ → Tendsto (fun N : ℕ ↦
    ENNReal.log (dissipationMoment P μ q N) * ((N * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))

/-- The spatial average `X_{m,n}(p; ξ) = ⨍_{Q ∈ 𝒞_n(□_{m-2})} |𝔹_Q ξ|^p`. -/
def spatialAvg (ν p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : Env d) : ℝ :=
  avg (cells d n (m - 2)) fun z ↦ vnorm (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ) ^ p

/-- The spatial average at `ν = 0`. -/
def inviscidSpatialAvg (p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : Env d) : ℝ :=
  avg (cells d n (m - 2)) fun z ↦ vnorm (inviscidCellMatrix m (latticePt n z) n ω *ᵥ ξ) ^ p

/-- A centred Gaussian field. -/
def IsCentredGaussian {Ω T : Type*} [MeasurableSpace Ω] (X : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsGaussianProcess X P ∧ ∀ t, ∫ ω, X t ω ∂P = 0

/-- The law `P` has a Gaussian component of strength `c_G`: `𝐣 = 𝐠 + 𝐫` in law, with `𝐠` and `𝐫`
independent, `𝐠` a centred Gaussian field whose law satisfies Assumptions 2.1 and 2.2 with `c_G` in
place of `c*`. -/
def HasGaussianComponent (P : Measure (Env d)) (γ cG : ℝ) : Prop :=
  ∃ Pg Pr : Measure (Env d), IsShellModel Pg γ cG ∧ IsRotationInvariant Pg ∧
    IsProbabilityMeasure Pr ∧
    IsCentredGaussian (fun (t : ℤ × Vec d × Fin d × Fin d) (ω : Env d) ↦
      ω t.1 t.2.1 t.2.2.1 t.2.2.2) Pg ∧
    P.map (fun ω k ↦ (ω k).1) = (Pg.prod Pr).map fun q k x ↦ q.1 k x + q.2 k x

/-- The closed unit cube `D̄`. -/
abbrev UnitCube (d : ℕ) := Metric.closedBall (0 : Vec d) (1 / 2)

/-- Triples `(b, ∂b, ∂²b)` of continuous arrays on `D̄`, with the maximum of the sup norms. -/
abbrev C2Triple (d : ℕ) := C(UnitCube d, Fin d → Fin d → ℝ) ×
  C(UnitCube d, Fin d → Fin d → Fin d → ℝ) × C(UnitCube d, Fin d → Fin d → Fin d → Fin d → ℝ)

/-- `(b, ∂b, ∂²b) ∈ 𝓑 = C²(D̄; ℝ^{d×d}_skew)`: `b` is skew, and in the interior of `D̄` the arrays
`(∂_l b)_l` and `(∂_m ∂_l b)_{l,m}` are the derivatives of `b` and of `∂b`. -/
def IsSkewC2 (b : C2Triple d) : Prop :=
  (∀ x i k, b.1 x i k = -b.1 x k i) ∧ ∀ (x : UnitCube d), x.1 ∈ Metric.ball (0 : Vec d) (1 / 2) →
    HasFDerivAt (Function.extend Subtype.val b.1 0)
      (∑ l, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) l).smulRight
        (b.2.1 x l)) x.1 ∧
    HasFDerivAt (Function.extend Subtype.val b.2.1 0)
      (∑ m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m).smulRight
        (fun l ↦ b.2.2 x l m)) x.1

/-- `f` is real analytic: near every `b₀`, `f(b) = ∑_k P_k(b - b₀)`, absolutely convergent, where
`P_k` is a continuous homogeneous polynomial of degree `k`. -/
def IsRealAnalytic {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : B → ℝ) : Prop :=
  ∀ b₀, ∃ U ∈ 𝓝 b₀, ∃ p : FormalMultilinearSeries ℝ B ℝ, ∀ b ∈ U,
    Summable (fun k ↦ ‖p k fun _ ↦ b - b₀‖) ∧ HasSum (fun k ↦ p k fun _ ↦ b - b₀) (f b)

/-- The property (AN): for `L ≥ 1` and every real analytic `f` on `𝓑` with `f(0) ≠ 0`, almost
surely `f(𝐊_L) ≠ 0`, `𝐊_L = ∑_{n=-L+1}^0 𝐣_n|_{D̄}`. The Banach space `𝓑` is any Banach space `B`
with a linear isometry `ι` onto the triples of `IsSkewC2`. -/
def HasPropertyAN (P : Measure (Env d)) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (ι : B →ₗᵢ[ℝ] C2Triple d),
    Set.range ι = {b | IsSkewC2 b} → ∀ L : ℕ, 1 ≤ L → ∀ f : B → ℝ, IsRealAnalytic f → f 0 ≠ 0 →
      ∀ᵐ ω ∂P, ∀ b : B, (∀ x i k, (ι b).1 x i k = ∑ n ∈ Finset.range L, ω (-n) x.1 i k) → f b ≠ 0

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

namespace QI

/-- A random matrix-valued measure, with the point-space σ-algebra fixed by the vocabulary. -/
abbrev EnergyMeasure (d : ℕ) := Env d → VectorMeasure (Vec d) (Mat d)

theorem shellTopology_one_le_two : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num

theorem shellTopology_one_ne_zero : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero

/-- The locally uniform `C²` topology of the shells, used for the support of a shell law. -/
noncomputable instance shellTopology (d : ℕ) : TopologicalSpace (Shell d) :=
  TopologicalSpace.induced (fun j : Shell d ↦
    letI : NormedAddCommGroup (Vec d →L[ℝ] Mat d) := ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ (Vec d →L[ℝ] Mat d) := ContinuousLinearMap.toNormedSpace
    let h₁ : ContDiff ℝ 1 (fderiv ℝ j.1) := j.contDiff.fderiv_right shellTopology_one_le_two
    ((⟨j.1, j.contDiff.continuous⟩ : C(Vec d, Mat d)),
      (⟨fderiv ℝ j.1, h₁.continuous⟩ : C(Vec d, Vec d →L[ℝ] Mat d)),
      (⟨fderiv ℝ (fderiv ℝ j.1), h₁.continuous_fderiv shellTopology_one_ne_zero⟩ :
        C(Vec d, Vec d →L[ℝ] Vec d →L[ℝ] Mat d)))) inferInstance

/-- Local Bessel-potential membership, tested by all smooth cutoffs supported in `U`. -/
def MemLocalSobolev (s : ℝ) (U : TopologicalSpace.Opens (Vec d)) (u : Vec d → ℝ) : Prop :=
  let E := EuclideanSpace ℝ (Fin d)
  ∀ ζ : 𝓓(U, ℝ), ∃ (v w : Lp ℂ 2 (volume : Measure E)),
    (∀ᵐ x ∂(volume : Measure E), v x = Complex.ofReal (ζ (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧
    TemperedDistribution.besselPotential E ℂ s (Lp.toTemperedDistribution v) =
      Lp.toTemperedDistribution w

/-- `ξ_p` is used only when its defining limit exists and is unique. -/
def inviscidExponent (P : Measure (Env d)) (p : ℝ) (h : ∃! x, IsInviscidExponent P p x) : ℝ :=
  Classical.choose h

/-- `μ_q` is used only when its defining limit exists and is unique. -/
def dissipationExponent (P : Measure (Env d)) (q : ℝ)
    (h : ∃! x, IsDissipationExponent P q x) : ℝ :=
  Classical.choose h

/-- Spatial average of the inviscid dissipation to order `q` in the central ninth. -/
def inviscidDissipationAvg (μ : Env d → VectorMeasure (Vec d) (Mat d)) (q : ℝ)
    (N : ℤ) (ξ : Vec d) (ω : Env d) : ℝ :=
  avg (cells d (-N) (-2)) fun y ↦
    let Q := cube (latticePt (-N) y) (-N)
    (ξ ⬝ᵥ ((volume Q).toReal⁻¹ • μ ω Q) *ᵥ ξ) ^ q

/-- The normalized base-three logarithm, with `log 0 = -∞`. -/
def logRate (N : ℝ) (x : ℝ≥0∞) : EReal :=
  ENNReal.log x * ((N * Real.log 3)⁻¹ : ℝ)

/-- Smooth compactly supported matrix tests on Euclidean space. -/
abbrev NinthTest (d : ℕ) :=
  Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

/-- The squared Sobolev norm of a matrix test, with Mathlib's Fourier normalization. -/
def ninthSobolevNormSq (s : ℝ) (Φ : NinthTest d) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s) *
    ∑ i, ∑ j, ‖FourierTransform.fourier
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((Φ i j x : ℝ) : ℂ)) ξ‖ₑ ^ 2

/-- The dual `H^{-s}` norm, with value `⊤` when the functional is unbounded on the unit ball. -/
def ninthSobolevNegNorm (s : ℝ) (T : NinthTest d → ℝ) : ℝ≥0∞ :=
  iSup fun Φ : NinthTest d ↦ iSup fun _h : ninthSobolevNormSq s Φ ≤ 1 ↦ ‖T Φ‖ₑ

/-- Pair the test with the viscous gradient matrix restricted to the central ninth. -/
def ninthPairing (ν : ℝ) (ω : Env d) (Φ : NinthTest d) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    ((Matrix.of (fun i j ↦ Φ i j x))ᵀ *
      (cube (0 : Vec d) (-2)).indicator (gradMatrix ν 0 ω) (WithLp.ofLp x)).trace

/-- The central-ninth limit in every `L^p(P; H^{-s})` with `p ≥ 1` and `s > γ/2`. -/
def IsNinthLimit (P : Measure (Env d)) (γ : ℝ) (T : Env d → NinthTest d → ℝ) : Prop :=
  (∀ ω, IsLinearMap ℝ (T ω)) ∧ ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p →
    (∀ ν : {v : ℝ // 0 < v}, AEMeasurable (fun ω ↦
      ninthSobolevNegNorm s (fun Φ ↦ ninthPairing ν.1 ω Φ - T ω Φ)) P) ∧
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
      ninthSobolevNegNorm s (fun Φ ↦ ninthPairing ν.1 ω Φ - T ω Φ) ^ p ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)

end QI

/-- Model non-vacuity for sufficiently small positive normalization. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  sorry

/-- Almost-sure summability for all scales and points. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  sorry

/-- Almost-sure well-posedness of the Dirichlet solution, up to null sets. -/
theorem solution_wellPosed (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (ν : ℝ) (m : ℤ) (U : Set (Vec d)) (ξ : Vec d), 0 < ν →
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      IsSolution U (coeffField ν m ω) ξ (solution U (coeffField ν m ω) ξ) ∧
      ∀ s, IsSolution U (coeffField ν m ω) ξ s →
        s.1 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).1 ∧
        s.2 =ᵐ[volume.restrict U] (solution U (coeffField ν m ω) ξ).2 := by
  sorry

namespace QI

/-- Existence and uniqueness of the effective diffusivity. -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) {P : Measure (Env d)}
    {γ cstar ν : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar)
    (hP : IsShellModel P γ cstar) (hν : 0 < ν) (m : ℤ) :
    ∃! s, IsEffectiveDiffusivity P ν m s := by
  sorry

/-- Existence and uniqueness of the inviscid solutions, and existence of energy measures. -/
theorem inviscid_wellPosed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        (∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u) ∧
        ∀ m : ℤ, ∃ μ, IsEnergyMeasure P m μ := by
  sorry

/-- Theorems 4.1 and 4.3 and Corollaries 4.2 and 4.8, with a common order range and shared lower-bound constants. -/
theorem lower_bounds_and_quenched_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ Cexp Cα C₆ C₁ Cn : ℝ) (k₀ Δ : ℕ),
      0 < cflat ∧ cflat ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      1 ≤ Cexp ∧ 1 ≤ Cα ∧ 1 ≤ C₆ ∧ 1 ≤ C₁ ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
      (∀ Cmol : ℝ, 0 ≤ Cmol →
        ∃ cs cn γstar : ℝ, 0 < cs ∧ cs ≤ 1 ∧ 0 < cn ∧ cn ≤ 1 ∧ 0 < γstar ∧ γstar ≤ 1 / 4 ∧
        -- Theorem 4.1
        (∀ γ : ℝ, 0 < γ → γ ≤ γstar →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ ν : ℝ, 0 < ν →
        ∀ e' : Vec d, vnorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        let kin : ℤ := max 2 ⌈C₆ * p / h⌉ * blockLength κ γ + 2
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ (m m' : ℤ) (y : Fin d → ℤ),
          cube (latticePt m' y) m' ⊆ cube 0 (m - 2) → (k₀ : ℤ) + kin ≤ m' - n →
        ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
        ∃ G : Set (Env d),
          P Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
          ∀ η : ℝ, 0 < η →
            C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
                ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                  (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, vnorm ξ = 1 →
            η ≤ ξ ⬝ᵥ (energyTensor P ν m (cube (latticePt m' y) m') ω *ᵥ ξ) →
            ENNReal.ofReal (cs ^ p * η ^ (p / 2) *
                (3 : ℝ) ^ (-(γ * (growthExponent d p * (1 + Cexp / h) - p / 2) *
                  ((m - m' + k : ℤ) : ℝ)))) * structureFn P ν e' p m n ≤
              ENNReal.ofReal (avg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'}
                fun z ↦ vnorm
                  (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ) ^ p)) ∧
        -- Corollary 4.2
        (∀ γ : ℝ, 0 < γ → γ ≤ γstar →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ η : ℝ, 0 < η → η ≤ 1 →
        (∃ N₀ : ℕ,
          ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
          ∀ ν : ℝ, 0 < ν →
        ∀ e' : Vec d, vnorm e' = 1 →
          ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
          ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
          ∃ G : Set (Env d),
            P Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
            ∀ ω ∈ G, ∀ ξ : Vec d, vnorm ξ = 1 →
              η ≤ ξ ⬝ᵥ (energyTensor P ν (n + N) (cube 0 (n + N - 2)) ω *ᵥ ξ) →
              ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                  ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
                structureFn P ν e' p (n + N) n ≤
                ENNReal.ofReal (spatialAvg ν p (n + N) n ξ ω)) ∧
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ ν : ℝ, 0 < ν →
        ∀ e' : Vec d, vnorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, 2 ≤ N →
          ∀ ξ : Vec d, vnorm ξ = 1 →
            η ≤ ξ ⬝ᵥ (energyTensor P ν (n + N) (cube 0 (n + N - 2)) ω *ᵥ ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn P ν e' p (n + N) n ≤
              ENNReal.ofReal (spatialAvg ν p (n + N) n ξ ω))) ∧
      ∃ γq γB γA : ℝ, 0 < γq ∧ γq ≤ γB ∧ γB ≤ γA ∧ γA ≤ 1 / 4 ∧
        -- Theorem 4.3
        (∀ γ : ℝ, 0 < γ → γ ≤ γq →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent P p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent P q x),
        ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
        ∀ᵐ ω ∂P, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
            (hq' : q ≤ pflat / 2),
          ∀ ξ : Vec d, vnorm ξ = 1 →
            0 < ξ ⬝ᵥ (μ ω (cube 0 (-2)) *ᵥ ξ) →
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop
              (𝓝 (inviscidExponent P p (hξ p hp hp') : EReal)) ∧
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidDissipationAvg μ q ((k : ℤ) + 2) ξ ω))) atTop
              (𝓝 (dissipationExponent P q (hμ q hq hq') : EReal))) ∧
        -- Corollary 4.8(a)
        (∀ γ : ℝ, 0 < γ → γ ≤ γq →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
        ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent P p x)
          (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent P q x),
        ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
        ∀ᵐ ω ∂P, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
            (hq' : q ≤ pflat / 2),
          ∀ ξ : Vec d, vnorm ξ = 1 →
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop
              (𝓝 (inviscidExponent P p (hξ p hp hp') : EReal)) ∧
            Tendsto (fun k : ℕ ↦
                logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidDissipationAvg μ q ((k : ℤ) + 2) ξ ω))) atTop
              (𝓝 (dissipationExponent P q (hμ q hq hq') : EReal))) ∧
        -- Corollary 4.8(b)
        (∀ γ : ℝ, 0 < γ → γ ≤ γB →
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
        ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ p : ℝ, 2 ≤ p →
          Tendsto (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg 2 0 (-((k : ℤ) + 2)) ξ ω))) atTop (𝓝 (γ : EReal)) ∧
          ((p * γ / 2 : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
              logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) ξ ω))) atTop) ∧
        -- Corollary 4.8(c)
        (∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
        ∀ μ : EnergyMeasure d, IsEnergyMeasure P 0 μ →
        ∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ cube 0 (-2) →
          Tendsto (fun ε : ℝ ↦ P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
              ξ ⬝ᵥ (μ ω (Metric.ball c r) *ᵥ ξ) < ε}) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε : ℝ ↦ P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
              Real.sqrt (⨍ x in Metric.ball c r, (inviscidSolution 0 ξ ω x -
                ⨍ y in Metric.ball c r, inviscidSolution 0 ξ ω y) ^ 2) < ε}) (𝓝[>] 0) (𝓝 0)) := by
  sorry

/-- Proposition 4.4. Quantitative probability bound for a prescribed flat cube. -/
theorem flat_zone_prob_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c γA : ℝ, 0 < c ∧ 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (x₀ : Vec d) (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 / 9 → Metric.ball x₀ (ℓ / 2) ⊆ cube 0 (-2) →
        P {ω | ∃ ξ : Vec d, vnorm ξ = 1 ∧
            ∃ a : ℝ, ∀ x ∈ Metric.ball x₀ (ℓ / 2), inviscidSolution 0 ξ ω x = a} ≤
          ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(c * ℓ ^ (2 + d) / γ))) := by
  sorry

/-- Theorem 4.7(a)–(c). Nonconstancy, local Sobolev failure and positive definite energy. -/
theorem no_flat_zones (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∀ μ : ℤ → EnergyMeasure d,
        (∀ m, IsEnergyMeasure P m (μ m)) →
      ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), vnorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < ξ ⬝ᵥ (μ m ω V *ᵥ ξ) ∧ (μ m ω V).PosDef := by
  sorry

/-- Theorem 4.7, last sentence. Along every unit slope, the central-ninth gradient limit
of [AZ3, Remark 4.3] fails the endpoint Sobolev bound almost surely.
The matrix pairing represents the rank-one readout `(T ξ) ξᵀ`. -/
theorem centralNinthLimit_not_mem (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P → HasPropertyAN P →
      ∃ T : Env d → NinthTest d → ℝ, IsNinthLimit P γ T ∧
        ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 →
          ninthSobolevNegNorm (γ / 2)
            (fun Φ ↦ T ω (fun i j ↦ ξ j • ∑ k, ξ k • Φ i k)) = ⊤ := by
  sorry

/-- Theorem 4.10(a)–(c). Annealed and quenched logarithmic rates at both viscosities. -/
theorem separation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ cG : ℝ, 0 < cG →
    ∃ a b Λstar : ℝ, 0 < a ∧
    ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 → ∀ Λ : ℝ, Λstar ≤ Λ → ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let h : ℝ := blockLength κ γ
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
        HasGaussianComponent P γ cG →
      -- (a), positive viscosity
      (∀ (ν : ℝ), 0 < ν → ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' : Vec d, vnorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (structureFn P ν e' p (n + 2 + k) n)) atTop) ∧
      -- (a), zero viscosity
      (∀ e' : Vec d, vnorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (inviscidStructureFn P e' p ((k : ℤ) + 2))) atTop) ∧
      -- (b), positive viscosity
      (∀ ν : ℝ, 0 < ν → ∀ᵐ ω ∂P, ∀ (n : ℤ) (ξ : Vec d), vnorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (ENNReal.ofReal (spatialAvg ν r (n + 2 + k) n ξ ω))) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (b), zero viscosity, `m = 0`
      (∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          logRate ((k : ℝ) + 2) (ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) ξ ω))) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (c)
      Creg * Λ < a * Λ ^ 2 - b ∧
      ∀ r : ℝ, p ≤ r →
        (∀ (ν : ℝ), 0 < ν → ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          ∀ e' : Vec d, vnorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            logRate ((k : ℝ) + 2) (structureFn P ν e' r (n + 2 + k) n)) atTop) ∧
        (∀ e' : Vec d, vnorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            logRate ((k : ℝ) + 2) (inviscidStructureFn P e' r ((k : ℤ) + 2))) atTop) ∧
        Creg * Real.sqrt γ * r < r / p * (a * Λ ^ 2 - b) := by
  sorry

/-- Proposition 4.6(a)–(c). Gaussian shells, Gaussian addition with support containment, and locally finite expansions with conditionally independent atomless weights, respectively. -/
theorem laws_with_propertyAN (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 4)
    (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (hrot : IsRotationInvariant P) :
    (IsCentredGaussian
      (fun (t : Vec d × Fin d × Fin d) (ω : Env d) ↦ (ω 0).1 t.1 t.2.1 t.2.2)
      P →
      HasPropertyAN P) ∧
    (∀ (Ω' : Type) [_mΩ : MeasurableSpace Ω'] (P' : Measure Ω') [_prob : IsProbabilityMeasure P']
    (j g r : Ω' → Shell d) (_hj : Measurable j) (_hg : Measurable g) (_hr : Measurable r)
    (_hlaw : P'.map j = P.map (fun ω ↦ ω 0))
    (_hsum : ∀ ω' x, (j ω').1 x = (g ω').1 x + (r ω').1 x)
    (_hindep : IndepFun g r P')
    (_hG : IsCentredGaussian
      (fun (t : Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω').1 t.1 t.2.1 t.2.2) P')
    (_hsupp : (P'.map r).support ⊆ (P'.map g).support),
      HasPropertyAN P) ∧
    (∀ (Ω' : Type) [_mΩ : MeasurableSpace Ω'] [_borelΩ : StandardBorelSpace Ω'] (P' : Measure Ω')
    [_prob : IsProbabilityMeasure P'] (I : Type) [_countI : Countable I] (W : I → Ω' → ℝ)
    (F : I → Ω' → Shell d) (j : Ω' → Shell d) (_hW : ∀ i, Measurable (W i))
    (hF : Measurable fun ω' i ↦ F i ω') (_hj : Measurable j)
    (_hlaw : P'.map j = P.map (fun ω ↦ ω 0))
    (_hfin : ∀ᵐ ω' ∂P', ∀ R : ℝ, {i | ∃ x : Vec d, ‖x‖ ≤ R ∧ (F i ω').1 x ≠ 0}.Finite)
    (_hsum : ∀ᵐ ω' ∂P', ∀ x : Vec d, (j ω').1 x = ∑' i, W i ω' • (F i ω').1 x)
    (_hcond : iCondIndepFun (MeasurableSpace.comap (fun ω' i ↦ F i ω') inferInstance)
      hF.comap_le W P')
    (_hatom : ∀ i, ∀ᵐ ω' ∂P', NullSingletonClass (condDistrib (W i) (fun ω' i ↦ F i ω') P' fun i ↦ F i ω')),
      HasPropertyAN P) := by
  sorry

/-- Theorem 4.10, last sentence. Gaussian shells give a Gaussian component of strength `cstar`. -/
theorem gaussianComponent_of_gaussian {P : Measure (Env d)} {γ cstar : ℝ}
    (hP : IsShellModel P γ cstar) (hR : IsRotationInvariant P)
    (h0 : IsCentredGaussian (fun (t : Vec d × Fin d × Fin d) (ω : Env d) ↦
      (ω 0).1 t.1 t.2.1 t.2.2) P) : HasGaussianComponent P γ cstar := by
  sorry

/-- For sufficiently small positive `cstar`, a rotation-invariant shell law satisfies (AN)
and has a Gaussian component of strength `cstar`. -/
theorem exists_model_AN_gaussian (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ P : Measure (Env d), IsShellModel P γ cstar ∧
        IsRotationInvariant P ∧ HasPropertyAN P ∧ HasGaussianComponent P γ cstar := by
  sorry

end QI

end
end IntermittencyChallenge
end
