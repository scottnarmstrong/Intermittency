module
public import QuenchedIntermittencyChallenges.Shared.Vocabulary
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.Pi
/-! # Mathlib vocabulary specific to *The intermittent field*, Theorem 3.11 -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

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

end
end IntermittencyChallenge
end
