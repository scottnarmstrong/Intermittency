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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
/-! # Lagrangian intermittency and refined similarity in self-similar random incompressible flows

*Lagrangian intermittency*. The shell law, weak Dirichlet solution, cell observables and path laws use compact Mathlib
definitions because the library's vocabulary would exceed the 1,000-line limit. The depth range keeps observation
cells inside the Dirichlet domain. Viscosity is positive throughout. The choices have arbitrary values where their
predicates have no witness. The shell sum is zero at points where it diverges. Extended logarithms encode `log 0 = -∞`
in the exponent targets.

* Theorem 3.1, Corollary 3.3 and Corollary 3.8 → `lagStructureFn_moments_fixed_and_averaged`.
* Corollary 3.2 molecular bounds and time exponent → `lagStructureFn_molecular`.
* Theorem 3.5 → `lagStructureFn_two_near_two`.
* Corollary 3.7 three estimates and the generalized ratio → `log_structureFn_ess`, `tendsto_ess_ratio`.
* Theorem 3.9 general and molecular estimates → `log_dissipation_moment_sub_le`.
* Theorem 3.11 (a), (b) → `wings_fixed`, `wings_joint`, each for all five observables.
* Corollary 3.12 both limits → `tendsto_share_intense`, parametrized by the normal quantile `z`.
* Theorem 3.13 → `pointwiseGradMoment_peclet`.
* Theorem 3.15 (a), (b) → `quenchedExponent_floor`, `quenchedExponent_range`.
* Proposition 3.10, Proposition 3.14, Proposition 3.16 → `refined_similarity_cell`, `face_increment_moment`,
  `annealedExponent_floor`.

The limsup estimates use their equivalent eventual ε-form. The joint wings impose
γ ≤ 1/32 at every index, the range used to define the cutoff diffusion. Since γ tends
to zero, this restriction can always be achieved by discarding finitely many indices.
The paper's Lemma 10.2 (`aemeasurable_quenchedLag`) gives almost-sure measurability for
the path observables, so their lower integrals give the stated expectations.
The cutoff diffusion has an arbitrary value on the exceptional set.
The estimates quantify their own witnesses for constants cited from other papers, including
the regularity constant of [SS, Proposition 2.2] and the range constants of [AZ, Theorem 1.1].
The estimates provide these bounds without identifying their witnesses with the constants of the cited results. Part
(b) of Theorem 3.15 supplies its regularity witness after κ is fixed, so the three exponent estimates use separate
witnesses.
Theorem 3.18 through Theorem 3.21, including the two corollaries, are in LAG-L.
Proposition 3.17 needs the full-shell inviscid diffusion and its resolvent on the
broader J0–J4 model, which would exceed the line limit. Remark 3.22 is outside the
formalized scope because it concerns random waiting times.

`exists_isShellModel` witnesses Assumptions 2.1 and 2.2 of [AZ] for sufficiently small c*.
`ae_summable_shells` checks the shell sum. `solution_wellPosed` and the three
`existsUnique_*` targets check the choices of weak solution, effective diffusivity,
cutoff diffusion and continuous representative.

`LAG-AE.Solution` proves the targets through the bridges and the theorems.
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

/-- Shell models satisfying Assumptions 2.1 and 2.2 of [AZ] exist for sufficiently small c*. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  sorry

/-- The coefficient field `𝐚_m = ν I + 𝐤_m`, `𝐤_m = ∑_{k ≤ m} 𝐣_k`. The series converges almost
surely at every point (`ae_summable_shells`); the exceptional set is null. -/
def coeffField (ν : ℝ) (m : ℤ) (ω : Env d) (x : Vec d) : Mat d :=
  ν • (1 : Mat d) + ∑' r : ℕ, ω (m - r) x

/-- The series `∑_{k ≤ m} 𝐣_k(x)` converges, almost surely for all `m` and `x`. -/
theorem ae_summable_shells (hd : 2 ≤ d) {P : Measure (Env d)} {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (m : ℤ) (x : Vec d), Summable fun r : ℕ ↦ ω (m - r) x := by
  sorry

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

/-- The height `H_m(l) = ½ log ((ϱ_{l+2} + 3^{2γ(m-l-2)}) / (ϱ_{l+2} + 1))`, `l ≤ m - 2`. -/
def height (ν γ cstar : ℝ) (m l : ℤ) : ℝ :=
  1 / 2 * Real.log ((molecularRatio ν γ cstar (l + 2) + (3 : ℝ) ^ (2 * γ * (m - l - 2))) /
    (1 + molecularRatio ν γ cstar (l + 2)))

/-- The structure function `𝒮_p(m; n) = E ⨍_{Q ∈ 𝒞_n(□_{m-2})} |𝔹_Qᵗ e'|^p`. -/
def structureFn (P : Measure (Env d)) (ν : ℝ) (e' : Vec d) (p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun z ↦
    vnorm ((cellMatrix ν m (cube (latticePt n z) n) ω)ᵀ *ᵥ e') ^ p) ∂P

/-! ### E. The inviscid limit (IF, QI) -/

/-! ### F. The sphere, cells and scales (IF, LAG, QI) -/

/-- The uniform probability measure `σ` on the unit sphere `𝕊^{d-1}`. -/
def sphereProb (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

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
/-- The continuous solution `u_m[ξ]` (`existsUnique_continuousSolution`). -/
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

/-- `A_t = ∫_0^{t ∧ T(U)} 2ν |∇u(X_s)|² ds`, `g` being a representative of `∇u`. -/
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

/-! ### K. The observables of the wings (LAG) -/

/-- The five observables `Z` of the wings: `|𝔹_Q ξ|`, `D_Q[ξ] / σ̄_m`, and the three of the path,
`3^{-n} |𝖬_{τ_n}|`, `3^{-n} 𝖬*_{τ_n}` and `A_{τ_n} / (2 τ_n σ̄_m)`. -/
inductive WingObs | grad | cellDiss | path (o : PathObs)

/-- `F(t) = 2bt(t - 1)`, `t₀ = 1` for the two dissipations; `F = A_d`, `t₀ = 2` for the others. -/
def WingObs.isDiss : WingObs → Bool
  | grad => false
  | cellDiss => true
  | path o => match o with | .diss => true | _ => false

/-- `F'(t)`, with `a = d/(2(d+2))` and `b = 1/(d+2)`. -/
def WingObs.slope (o : WingObs) (d : ℕ) (t : ℝ) : ℝ :=
  if o.isDiss then 2 / (d + 2) * (2 * t - 1) else d / (2 * (d + 2)) + t / (d + 2)

/-- The Legendre transform `I`: `(x + 2b)²/(8b)` for the dissipations, `(x - a)²/(2b)` else. -/
def WingObs.rate (o : WingObs) (d : ℕ) (x : ℝ) : ℝ :=
  if o.isDiss then (x + 2 / (d + 2)) ^ 2 * (d + 2) / 8
  else (x - d / (2 * (d + 2))) ^ 2 * (d + 2) / 2

/-- The smallest order `t₀`. -/
def WingObs.start (o : WingObs) : ℝ := if o.isDiss then 1 else 2

/-- The law of the slope: a fixed unit vector for the observables of a cell; `σ`, or a fixed vector
`±e_i`, for the observables of a path. -/
def WingObs.IsSlopeLaw (o : WingObs) (π : Measure (Vec d)) : Prop :=
  match o with
  | path _ => (π = (sphereProb d).map fun ξ ↦ ξ.1.ofLp) ∨
      ∃ i : Fin d, π = Measure.dirac (Pi.single i 1) ∨ π = Measure.dirac (-Pi.single i 1)
  | _ => ∃ ξ : Vec d, vnorm ξ = 1 ∧ π = Measure.dirac ξ

/-- The probability of `Z ≥ y` given the shells `q.1` and the slope `q.2`: the cell is uniform in
`𝒞_n(□_{m-2})`, the starting point of the path uniform in `□_{m-2}`. -/
def WingObs.prob (o : WingObs) (P : Measure (Env d)) (ν : ℝ) (m n : ℤ) (y : ℝ)
    (q : Env d × Vec d) : ℝ≥0∞ :=
  match o with
  | grad => ENNReal.ofReal (avg (cells d n (m - 2)) fun z ↦
      {v | y ≤ vnorm v}.indicator 1 (cellMatrix ν m (cube (latticePt n z) n) q.1 *ᵥ q.2))
  | cellDiss => ENNReal.ofReal (avg (cells d n (m - 2)) fun z ↦ (Set.Ici y).indicator 1
      (dissipation ν m (cube (latticePt n z) n) q.2 q.1 / effectiveDiffusivity P ν m))
  | path o => startAverage (diffusion ν m q.1) (cube 0 (m - 2)) fun w ↦
      (Set.Ici (ENNReal.ofReal y)).indicator 1 (match o with
        | .diss => o.val ν 2 m q.2 (diffusiveTime P ν n) q.1 w /
            ENNReal.ofReal (2 * diffusiveTime P ν n * effectiveDiffusivity P ν m)
        | _ => ENNReal.ofReal ((3 : ℝ) ^ (-n)) * o.val ν 1 m q.2 (diffusiveTime P ν n) q.1 w)

-- Lean names the proofs of instance arguments in a definition `_proof_i` and, within one file, reuses such a proof
-- for a later definition that needs the same proposition; it does not reuse one from another module. The Solution
-- imports this vocabulary as separate modules, so this line clears that cache of proof names here, where a module
-- ends, to give the same names. It changes no definition and no statement.
run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

/-! ### Observables specific to the moment and exponent results -/

/-- The height error profile `B_R(H)`. -/
def heightError (R H : ℝ) : ℝ :=
  min ((1 + R) * H) (H + 1 / 2 * Real.log (1 + R))

/-- The order-p flatness of the stopped increment. -/
def lagFlatness (P : Measure (Env d)) (ν p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  lagAvg .inc P ν p m n / lagAvg .inc P ν 2 m n ^ (p / 2)

/-- The normalized dissipation of one cell. -/
def cellDissipationRatio (P : Measure (Env d)) (ν : ℝ) (m n : ℤ)
    (ξ : Vec d) (z : Fin d → ℤ) (ω : Env d) : ℝ :=
  dissipation ν m (cube (latticePt n z) n) ξ ω / effectiveDiffusivity P ν m

/-- The cube-scale Péclet number. -/
def pecletNumber (P : Measure (Env d)) (ν : ℝ) (m : ℤ) : ℝ :=
  effectiveDiffusivity P ν m / ν

/-- The moment of the pointwise gradient averaged over the starting cube and the slope. -/
def pointwiseGradMoment (P : Measure (Env d)) (ν p : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (volume (cube (0 : Vec d) (m - 2)))⁻¹ * (∫⁻ x in cube 0 (m - 2),
      ENNReal.ofReal (vnorm ((solution (cube 0 m) (coeffField ν m ω) ξ.1.ofLp).2 x) ^ p))
    ∂sphereProb d) ∂P

/-- Root-mean-square oscillation about the average on a cube. -/
def cellOscillation (Q : Set (Vec d)) (u : Vec d → ℝ) : ℝ :=
  Real.sqrt (⨍ x in Q, (u x - ⨍ y in Q, u y) ^ 2)

/-- The normalized cell-gradient moment in one environment. -/
def cellGradientSum (ν p : ℝ) (m n : ℤ) (ξ : Vec d) (ω : Env d) : ℝ :=
  avg (cells d n (m - 2)) fun z ↦
    ((3 : ℝ) ^ (-(m - n)) * vnorm (cellMatrix ν m (cube (latticePt n z) n) ω *ᵥ ξ)) ^ p

/-- The lower exponent of the cell-gradient moment in one environment. -/
def quenchedExponent (ν p : ℝ) (n : ℤ) (ξ : Vec d) (ω : Env d) : EReal :=
  Filter.liminf (fun m : ℤ ↦ -ENNReal.log (ENNReal.ofReal (cellGradientSum ν p m n ξ ω)) *
    ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

/-- The lower exponent of the expected cell-gradient moment. -/
def annealedExponent (P : Measure (Env d)) (ν p : ℝ) (n : ℤ) (ξ : Vec d) : EReal :=
  Filter.liminf (fun m : ℤ ↦
    -ENNReal.log (∫⁻ ω, ENNReal.ofReal (cellGradientSum ν p m n ξ ω) ∂P) *
      ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop

/-! ### Further well-posedness targets -/

/-- Existence and uniqueness of the effective diffusivity. -/
theorem existsUnique_effectiveDiffusivity (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar)
    (ν : ℝ) (hν : 0 < ν) (m : ℤ) : ∃! s, IsEffectiveDiffusivity P ν m s := by
  sorry

/-- Almost-sure existence and uniqueness of the cutoff diffusion. -/
theorem existsUnique_diffusion (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ) (hν : 0 < ν) (m : ℤ) :
    ∀ᵐ ω ∂P, ∃! L, IsDiffusion (coeffField ν m ω) L := by
  sorry

/-- Almost-sure existence and uniqueness of the continuous Dirichlet solution. -/
theorem existsUnique_continuousSolution (d : ℕ) (hd : 2 ≤ d) (γ cstar : ℝ)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hcstar : 0 < cstar) (P : Measure (Env d)) (hP : IsShellModel P γ cstar) (ν : ℝ)
    (hν : 0 < ν) (m : ℤ) : ∀ᵐ ω ∂P, ∀ ξ, ∃! u, IsContinuousSolution ν m ξ ω u := by
  sorry

/-! ### Main results -/

/-- Theorem 3.1 and Corollaries 3.3 and 3.8, with a shared moment range. -/
theorem lagStructureFn_moments_fixed_and_averaged (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C Cflat γ₁ : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ Cflat ∧
    0 < γ₁ ∧ γ₁ ≤ 1 / 32 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ ξ : Vec d, vnorm ξ = 1 →
      ENNReal.ofReal (c * (diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m) ≤ lag .inc P ν 2 m n ξ ∧
      lag .inc P ν 2 m n ξ = lag .diss P ν 2 m n ξ ∧
      lag .inc P ν 2 m n ξ ≤ ENNReal.ofReal (C * (diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m)) ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ γ₁ ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lagAvg .inc P ν p m n ∧
          lagAvg .inc P ν p m n ≤ lagAvg .max P ν p m n ∧
          s * lagAvg .max P ν p m n ≤
            ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
          ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lagAvg .diss P ν p m n ∧
          s * lagAvg .diss P ν p m n ≤
            ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep))) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        s * lag .max P ν p m n ξ ≤
            ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
          s * lag .diss P ν p m n ξ ≤
            ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep))) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ (i : Fin d), ∀ ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)),
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lag .inc P ν p m n ξ ∧
          ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
            s * lag .diss P ν p m n ξ) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ᵐ ω ∂P,
        ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ R →
          Filter.limsup (fun m : ℤ ↦
              ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) *
                  quenchedLag .max P ν p m n ξ ω) *
                ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / blockLength κ γ) : ℝ) : EReal)) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
        ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
        ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
        ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          let H := height ν γ cstar m n
          let F := lagFlatness P ν p m n
          0 < F ∧ F < ⊤ ∧
          |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
            Cflat / blockLength κ γ * growthExponent d p * heightError R H + Cflat * p * Real.log (1 + p)) ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℕ → ℝ), (∀ N, 0 < ν N) → IsShellModel P γ cstar →
      IsRotationInvariant P → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
      (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ R) →
      Tendsto (fun N ↦ height (ν N) γ cstar (m N) (n N)) atTop atTop →
        let psharp : ℝ := csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
        let h : ℝ := blockLength κ γ
        let δ : ℝ → ℝ := fun r ↦ growthExponent d r - r / 2
        let H : ℕ → ℝ := fun N ↦ height (ν N) γ cstar (m N) (n N)
        let LF : ℝ → ℕ → ℝ := fun r N ↦
          Real.log (lagFlatness P (ν N) r (m N) (n N)).toReal
        (∀ p q : ℝ, 2 < p → p ≤ psharp → 2 < q → q ≤ psharp → Cflat / h * growthExponent d q < δ q →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
            (δ p - Cflat / h * growthExponent d p) / (δ q + Cflat / h * growthExponent d q) - ε ≤
                LF p N / LF q N ∧
              LF p N / LF q N ≤
                (δ p + Cflat / h * growthExponent d p) / (δ q - Cflat / h * growthExponent d q) + ε) ∧
        ∀ p : ℝ, 2 < p → p ≤ psharp → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          LF p N / H N ≤ δ p * (1 + Cflat / Real.sqrt h) + ε) := by
  sorry

/-- Corollary 3.2, e.A.mol and e.A.time. Molecular moment bounds and the time exponent. -/
theorem lagStructureFn_molecular (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (hCmol : 0 ≤ Cmol) :
    ∃ csharp c C γ₁ : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
      γ₁ ≤ 1 / 32 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let G : ℝ → ℝ := fun σ ↦
          (3 : ℝ) ^ (γ * growthExponent d p * (m - n) * (1 + σ * C / blockLength κ γ))
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagAvg .inc P ν p m n ∧
          lagAvg .inc P ν p m n ≤ lagAvg .max P ν p m n ∧
          s * lagAvg .max P ν p m n ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p * G 1) ∧
          ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagAvg .diss P ν p m n ∧
          s * lagAvg .diss P ν p m n ≤ ENNReal.ofReal ((C * p) ^ p * G 1)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ (P : Measure (Env d)) (ν : ℕ → ℝ), (∀ N, 0 < ν N) → IsShellModel P γ cstar →
    IsRotationInvariant P → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ Cmol / blockLength κ γ) →
    Tendsto (fun N ↦ m N - n N) atTop atTop →
      let ϑ : ℝ := (p - γ * growthExponent d p) / (2 - γ)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        |Real.log ((3 : ℝ) ^ (-(m N : ℝ) * p) * (lagAvg .inc P (ν N) p (m N) (n N)).toReal) /
            Real.log ((diffusiveTime P (ν N) (n N) : ℝ) / (diffusiveTime P (ν N) (m N) : ℝ)) - ϑ| ≤
          C * γ * growthExponent d p / blockLength κ γ + ε := by
  sorry

/-- Theorem 3.5, e.C. The mean dissipation constant at large depth. -/
theorem lagStructureFn_two_near_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∃ γε : ℝ, 0 < γε ∧ γε ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γε →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → n + N₀ ≤ m → ∀ ξ : Vec d, vnorm ξ = 1 →
      lag .inc P ν 2 m n ξ < ⊤ ∧
      |(lag .inc P ν 2 m n ξ).toReal / ((diffusiveTime P ν n : ℝ) * effectiveDiffusivity P ν m) - 2| ≤ ε := by
  sorry

/-- Corollary 3.7, e.E.ess, e.E.gess and e.E.profile. Three logarithmic cell-gradient estimates. -/
theorem log_structureFn_ess (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hflat : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hflat ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hflat * (1 + R) ≤ blockLength κ γ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, vnorm e' = 1 →
    ∀ m : ℤ, n + 2 ≤ m →
      let H := height ν γ cstar m n
      let X : ℝ → ℝ := fun q ↦ Real.log ((structureFn P ν e' q m n).toReal /
        (structureFn P ν e' q (n + 2) n).toReal)
      0 < structureFn P ν e' p m n ∧ structureFn P ν e' p m n < ⊤ ∧
      |X p - growthExponent d p * X 2| ≤
          C * growthExponent d p * Real.sqrt γ +
            C * (1 + R) / blockLength κ γ * growthExponent d p * |X 2| ∧
      |X p - p / 2 * X 2 - (growthExponent d p - p / 2) * H| ≤
          C * p * Real.sqrt γ + C * (1 + R) / blockLength κ γ * growthExponent d p * H ∧
      |Real.log (structureFn P ν e' p m n).toReal - growthExponent d p * H| ≤
          C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ * heightError R H := by
  sorry

/-- Corollary 3.7, e.E.ratio. The ratio of generalized excess logarithms. -/
theorem tendsto_ess_ratio (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R p q : ℝ) (hp : 2 < p) (hq : 2 < q)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N) / Real.sqrt (γ N)) atTop atTop)
    (e' : Vec d) (he' : vnorm e' = 1) :
    let X : ℝ → ℕ → ℝ := fun r N ↦ Real.log ((structureFn (P N) (ν N) e' r (m N) (n N)).toReal /
      (structureFn (P N) (ν N) e' r (n N + 2) (n N)).toReal)
    Tendsto (fun N ↦ (X p N - p / 2 * X 2 N) / (X q N - q / 2 * X 2 N)) atTop
      (𝓝 (p * (p - 2) / (q * (q - 2)))) := by
  sorry

/-- Theorem 3.9, e.F.moments. Cell dissipation moments under a ceiling and in the molecular regime. -/
theorem log_dissipation_moment_sub_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧
    (∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γR →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ R →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height ν γ cstar m n
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
          (cellDissipationRatio P ν m n ξ y ω) ^ q) ∂P
        (∀ y ∈ cells d n (m - 2),
          AEMeasurable (fun ω ↦ dissipation ν m (cube (latticePt n y) n) ξ ω) P) ∧
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * H| ≤
          CR * (q + q ^ 2 * H / blockLength κ γ)) ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₁ C : ℝ, 0 < γ₁ ∧ 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ ξ : Vec d, vnorm ξ = 1 →
      ∀ q : ℝ, 1 ≤ q → q ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let Y : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
          (cellDissipationRatio P ν m n ξ y ω) ^ q) ∂P
        0 < Y ∧ Y < ⊤ ∧
        |Real.log Y.toReal - 2 * q * (q - 1) / (d + 2) * (γ * (m - n) * Real.log 3)| ≤
          C * (q + q ^ 2 * γ * (m - n) / blockLength κ γ) := by
  sorry

/-- Theorem 3.11(a), e.wings.fixed. Fixed-law bounds for all five observables. -/
theorem wings_fixed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (o : WingObs) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ p : ℝ, o.start ≤ p →
    p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ P : Measure (Env d), IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ (ν : ℕ → ℝ) (n m : ℕ → ℤ), (∀ N, 0 < ν N) → (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (ν N) γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (ν N) γ cstar (m N) (n N)) atTop atTop →
    ∀ π : Measure (Vec d), o.IsSlopeLaw π →
      let H : ℕ → ℝ := fun N ↦ height (ν N) γ cstar (m N) (n N)
      let x : ℝ := o.slope d p
      let Z : ℕ → Env d × Vec d → ℝ≥0∞ := fun N ↦
        o.prob P (ν N) (m N) (n N) (Real.exp (x * H N))
      (∀ N, AEMeasurable (Z N) (P.prod π)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-o.rate d x * (1 + CR / √(blockLength κ γ)) - ε))) ≤
          (∫⁻ q, Z N q ∂P.prod π) ∧ (∫⁻ q, Z N q ∂P.prod π) ≤
        ENNReal.ofReal (Real.exp (H N * (-o.rate d x * (1 - CR / blockLength κ γ) + ε))) := by
  sorry

/-- Theorem 3.11(b), e.wings.joint. The joint limit for all five observables. -/
theorem wings_joint (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (o : WingObs) (γ ν : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hν : ∀ N, 0 < ν N) (P : ℕ → Measure (Env d))
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hrot : ∀ N, IsRotationInvariant (P N))
    (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop atTop)
    (π : Measure (Vec d)) (hπ : o.IsSlopeLaw π) (x : ℝ) (hx : o.slope d o.start ≤ x) :
    let H : ℕ → ℝ := fun N ↦ height (ν N) (γ N) cstar (m N) (n N)
    let Z : ℕ → Env d × Vec d → ℝ≥0∞ := fun N ↦
      o.prob (P N) (ν N) (m N) (n N) (Real.exp (x * H N))
    (∀ N, AEMeasurable (Z N) ((P N).prod π)) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ENNReal.ofReal (Real.exp (H N * (-o.rate d x - ε))) ≤ (∫⁻ q, Z N q ∂(P N).prod π) ∧
        (∫⁻ q, Z N q ∂(P N).prod π) ≤ ENNReal.ofReal (Real.exp (H N * (-o.rate d x + ε))) := by
  sorry

/-- Corollary 3.12, e.share. The fraction and dissipation share of the intense cells. -/
theorem tendsto_share_intense (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 4) (hγ0 : Tendsto γ atTop (𝓝 0))
    (P : ℕ → Measure (Env d)) (ν : ℕ → ℝ) (hν : ∀ N, 0 < ν N)
    (hP : ∀ N, IsShellModel (P N) (γ N) cstar) (hRot : ∀ N, IsRotationInvariant (P N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (ν N) (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 < lam)
    (hlim : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : vnorm ξ = 1) (z : ℝ) :
    let b : ℝ := 1 / (d + 2)
    let s : ℝ := Real.exp (-2 * b * lam - 2 * Real.sqrt (b * lam) * z)
    let Y : ℕ → (Fin d → ℤ) → Env d → ℝ := fun N y ω ↦
      cellDissipationRatio (P N) (ν N) (m N) (n N) ξ y ω
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
        if s < Y N y ω then 1 else 0) ∂P N) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) z))) ∧
    Tendsto (fun N ↦ (∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦
          if s < Y N y ω then Y N y ω else 0) ∂P N) /
        ∫⁻ ω, ENNReal.ofReal (avg (cells d (n N) (m N - 2)) fun y ↦ Y N y ω)
          ∂P N) atTop
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (z + 2 * Real.sqrt (b * lam))))) := by
  sorry

/-- Theorem 3.13, e.G. Pointwise gradient bounds in terms of the Péclet number. -/
theorem pointwiseGradMoment_peclet (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cG C C₀ γ₁ : ℝ, 0 < cG ∧ cG ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C₀ ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ p : ℝ, 2 ≤ p → p ≤ cG * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∃ cγp Cγp : ℝ, 0 < cγp ∧ cγp ≤ Cγp ∧
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ m : ℤ, C₀ ≤ pecletNumber P ν m →
      ENNReal.ofReal (cγp * pecletNumber P ν m ^ (growthExponent d p * (1 - C / blockLength κ γ))) ≤
          pointwiseGradMoment P ν p m ∧
        pointwiseGradMoment P ν p m ≤
          ENNReal.ofReal (Cγp * pecletNumber P ν m ^ (growthExponent d p * (1 + C / blockLength κ γ))) := by
  sorry

/-- Theorem 3.15(a), e.H.floor. The almost-sure floor and strict deviation from the quadratic law. -/
theorem quenchedExponent_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ᵐ ω ∂P, ∀ ξ : Vec d, vnorm ξ = 1 → ∀ n : ℤ, ∀ p : ℝ, 0 < p →
      (((1 - Creg * Real.sqrt γ) * p : ℝ) : EReal) ≤ quenchedExponent ν p n ξ ω ∧
      (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d < p →
        ((p - γ * growthExponent d p : ℝ) : EReal) < quenchedExponent ν p n ξ ω) := by
  sorry

/-- Theorem 3.15(b), e.H.range and e.H.beyond. The floor in the moment range and its continuation. -/
theorem quenchedExponent_range (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Creg γSS c : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS → γ ≤ γ₀ →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ξ : Vec d, vnorm ξ = 1 →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := c * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ᵐ ω ∂P,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ n : ℤ, molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          ((p - γ * growthExponent d p * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent ν p n ξ ω) ∧
        (2 ≤ pstar → ∀ p : ℝ, pstar ≤ p → ∀ n : ℤ,
          molecularRatio ν γ cstar (n + 2) ≤ Cmol / h →
          (((1 - Creg * Real.sqrt γ) * (p - pstar) + pstar -
              γ * growthExponent d pstar * (1 + C / (h * Real.log 3)) : ℝ) : EReal) ≤
            quenchedExponent ν p n ξ ω) := by
  sorry

/-- Proposition 3.14, e.faces. Moments of increments between opposite faces. -/
theorem face_increment_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio ν γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let i₁ : Fin d := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hd⟩
      let e₁ : Vec d := Pi.single i₁ 1
      let E : ℝ≥0∞ := ∫⁻ ω, (∫⁻ ξ, ENNReal.ofReal (avg (cells d n (m - 2)) fun y ↦
          ∫ t in cube (0 : Vec d) 0,
            |(3 : ℝ) ^ (-n) * (continuousSolution ν m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
                (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2) + (3 : ℝ) ^ n • e₁) -
              continuousSolution ν m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
                (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2)))| ^ p)
          ∂sphereProb d) ∂P
      0 < E ∧ E < ⊤ ∧
      |Real.log E.toReal - growthExponent d p * γ * (m - n) * Real.log 3| ≤
        C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n) := by
  sorry

/-- Proposition 3.10, e.ratios. Three normalized comparison ratios in a cell. -/
theorem refined_similarity_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ y ∈ cells d n (m - 2), ∀ ξ : Vec d, vnorm ξ = 1 →
      let Q := cube (latticePt n y) n
      let Qhat := cube (latticePt n y) (n + 2)
      let TD : Env d → ℝ := fun ω ↦ (diffusiveTime P ν n : ℝ) * dissipation ν m Q ξ ω
      let r₁ : Env d → ℝ := fun ω ↦
        (3 : ℝ) ^ n * vnorm (cellMatrix ν m Q ω *ᵥ ξ) / Real.sqrt (TD ω)
      let r₂ : Env d → ℝ := fun ω ↦
        cellOscillation Q (continuousSolution ν m ξ ω) / Real.sqrt (TD ω)
      let r₃ : Env d → ℝ := fun ω ↦
        Real.sqrt (TD ω) / cellOscillation Qhat (continuousSolution ν m ξ ω)
      ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
        AEMeasurable r₁ P ∧ AEMeasurable r₂ P ∧
        AEMeasurable r₃ P ∧
        eLpNorm r₁ (ENNReal.ofReal r) P ≤ ENNReal.ofReal C ∧
        eLpNorm r₂ (ENNReal.ofReal r) P ≤ ENNReal.ofReal C ∧
        eLpNorm r₃ (ENNReal.ofReal r) P ≤ ENNReal.ofReal C := by
  sorry

/-- Proposition 3.16, e.H.annealed. Lower bounds for the exponent of the expected cell moment. -/
theorem annealedExponent_floor (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γSS →
    ∀ (P : Measure (Env d)) (ν : ℝ), 0 < ν → IsShellModel P γ cstar → IsRotationInvariant P →
    ∀ ξ : Vec d, vnorm ξ = 1 → ∀ n : ℤ,
      (∀ p : ℝ, 0 < p → p < 2 / (Creg * γ * Real.log 3) →
        ((p - max (Creg * Real.sqrt γ * p) (Creg * Real.log 3 / 2 * γ * p ^ 2) : ℝ) : EReal) ≤
          annealedExponent P ν p n ξ) ∧
      (∀ p : ℝ, (Creg * γ * Real.log 3)⁻¹ ≤ p →
        (((2 * Creg * γ * Real.log 3)⁻¹ : ℝ) : EReal) ≤ annealedExponent P ν p n ξ) := by
  sorry

end
end IntermittencyChallenge
end
