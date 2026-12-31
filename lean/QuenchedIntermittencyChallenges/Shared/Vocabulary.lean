module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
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
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.Compact
/-! # The shared vocabulary of IF, LAG, QI (sections D-K) on top of the AS vocabulary -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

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

/-- The structure function `𝒮_p(m; n) = E ⨍_{Q ∈ 𝒞_n(□_{m-2})} |𝔹_Qᵗ e'|^p`. -/
def structureFn (P : Measure (Env d)) (ν : ℝ) (e' : Vec d) (p : ℝ) (m n : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d n (m - 2)) fun z ↦
    vnorm ((cellMatrix ν m (cube (latticePt n z) n) ω)ᵀ *ᵥ e') ^ p) ∂P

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

/-- The inviscid structure function `𝒮⁰_p(N)`, at the outer scale `0` and cells of scale `-N`. -/
def inviscidStructureFn (P : Measure (Env d)) (e' : Vec d) (p : ℝ) (N : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d (-N) (-2)) fun z ↦
    vnorm ((inviscidCellMatrix 0 (latticePt (-N) z) (-N) ω)ᵀ *ᵥ e') ^ p) ∂P

/-! ### F. The sphere, cells and scales (IF, LAG, QI) -/

/-- The uniform probability measure `σ` on the unit sphere `𝕊^{d-1}`. -/
def sphereProb (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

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

/-- `𝒟_q(N) = E ⨍_{Q ∈ 𝒞_{-N}(□_{-2})} ∫ (ξ·𝕐_Q ξ)^q dσ(ξ)`, `𝕐_Q = |Q|⁻¹ M_γ(Q)`, for the energy
measure `μ` at the outer scale `0`. -/
def dissipationMoment (P : Measure (Env d)) (μ : Env d → VectorMeasure (Vec d) (Mat d)) (q : ℝ)
    (N : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (avg (cells d (-N) (-2)) fun z ↦
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (ξ.1.ofLp ⬝ᵥ
      ((volume (cube (latticePt (-N) z) (-N))).toReal⁻¹ • μ ω (cube (latticePt (-N) z) (-N))) *ᵥ
        ξ.1.ofLp) ^ q ∂sphereProb d) ∂P

/-- The pair `(𝔹_Q, 𝕐_Q)` of the cell `Q = c + □_n`. At `ν = 0`, `𝔹_Q` is the inviscid cell matrix
and `𝕐_Q = |Q|⁻¹ μ(Q)`, `μ` being the energy measure. -/
def cellPair (P : Measure (Env d)) (μ : Env d → VectorMeasure (Vec d) (Mat d)) (ν : ℝ) (m : ℤ)
    (c : Vec d) (n : ℤ) (ω : Env d) : Mat d × Mat d :=
  if 0 < ν then (cellMatrix ν m (cube c n) ω, energyTensor P ν m (cube c n) ω)
  else (inviscidCellMatrix m c n ω, (volume (cube c n)).toReal⁻¹ • μ ω (cube c n))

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

/-- The continuous solution `u_m[ξ]` (`existsUnique_continuousSolution`). -/
def continuousSolution (ν : ℝ) (m : ℤ) (ξ : Vec d) (ω : Env d) : Vec d → ℝ :=
  Classical.epsilon (IsContinuousSolution ν m ξ ω)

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

/-- The expectation of `G(ω, X)`: the shells with the law `P`, `X_0` uniform in `□_{m-2}` and
independent of them, and `X` with the law `P^{X_0}_ω`. -/
def lagExpect (P : Measure (Env d)) (ν : ℝ) (m : ℤ) (G : Env d → Path d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, startAverage (diffusion ν m ω) (cube 0 (m - 2)) (G ω) ∂P

/-- `W` is the Wiener measure: the coordinates are independent real Brownian motions. -/
def IsWiener (W : Measure (Path d)) : Prop :=
  IsProbabilityMeasure W ∧ iIndepFun (fun (i : Fin d) (w : Path d) (t : ℝ≥0) ↦ w t i) W ∧
    ∀ i, IsBrownianReal (fun (t : ℝ≥0) (w : Path d) ↦ w t i) W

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

/-! ### J. Exponents and the property (AN) (QI) -/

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

end
end IntermittencyChallenge
end
