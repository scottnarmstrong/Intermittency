module

public import MatrixChaos.Spectra.Defs
public import MatrixChaos.Frozen.Defs.gridCube
public import MatrixChaos.Frozen.Defs.IsContJointVersion
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.tensorH
public import MatrixChaos.Frozen.Defs.matrixOpNorm
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The random objects of §12

Source: *Matrix multiplicative chaos*, `sections/12-spectra.tex`.

* `IsSmoothContVersion`: "the spatially smooth version" of `E` (`12-spectra.tex:49`): a
  `IsContJointVersion` (jointly measurable, continuous in `t`) which is smooth in `x` and
  invertible;
* `detOneFlow` `Γ_t := e^{β² h(𝖢) t/2} E_t` and `bandFlow` `Γ_{s,t} := Γ_t Γ_s⁻¹`
  (`12-spectra.tex:49`);
* `qrLog`, `qrFrame`: the log-diagonal `(L_1, …, L_d)` of `R` and the factor `O` in the QR
  decomposition `G = O R` (`12-spectra.tex:51`), by Gram–Schmidt on the columns of `G`;
* `IsDriftedBrownian`: a Brownian motion with drift `m` and covariance `S` (`12-spectra.tex:56`);
* `tiltWeight` `w^θ_t(x)` (`12-spectra.tex:70`) and `IsTiltLimit`, the tilted measure `σ_{θ,Ξ}` as
  the a.s. vague limit of `w_j(x) dx` (`12-spectra.tex:76`), in the form of `IsEnergyLimit`;
* `bandModulus` `Υ_i(x)` (`12-spectra.tex:49`) and `IsBadCube`, a `(θ, δ)`-bad cube
  (`12-spectra.tex:128`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `E'` is a spatially smooth version of the separable ordered chaos (Proposition 4.3(i), used
in `12-spectra.tex:49`): a version which is jointly measurable and continuous in `t`
(`IsContJointVersion`), spatially smooth and everywhere invertible. -/
def IsSmoothContVersion (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsContJointVersion hX β E' ∧
  (∀ t ω i j, ContDiff ℝ (⊤ : ℕ∞) fun x => E' t ω x i j) ∧
  ∀ t ω x, (E' t ω x).det ≠ 0

/-- `Γ_t(x) := e^{β² h(𝖢) t / 2} E_t(x)`, for a version `E'` of `E` (`12-spectra.tex:49`). -/
noncomputable def detOneFlow {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • E' t ω x

/-- The band `Γ_{s,t}(x) := Γ_t(x) Γ_s(x)⁻¹` (`12-spectra.tex:49`). -/
noncomputable def bandFlow {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (s t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) (_hst : s ≤ t)
    (_hs : (detOneFlow σS2 σΩ2 β E' s ω x).det ≠ 0) : Matrix (Fin d) (Fin d) ℝ :=
  detOneFlow σS2 σΩ2 β E' t ω x * (detOneFlow σS2 σΩ2 β E' s ω x)⁻¹

/-- `(L_1, …, L_d)`: the logarithms of the diagonal entries of `R` in the QR decomposition
`G = O R` (`R` upper triangular with positive diagonal), that is, of the norms of the Gram–Schmidt
vectors of the columns of `G` (`12-spectra.tex:51`). For `G = Γ_t(x) Ξ(x)` this is `L(t, x)`. -/
noncomputable def qrLog (G : Matrix (Fin d) (Fin d) ℝ) (_hG : G.det ≠ 0) : Fin d → ℝ :=
  fun i => Real.log ‖InnerProductSpace.gramSchmidt ℝ (WithLp.toLp 2 ∘ G.col) i‖

/-- The orthogonal factor `O` in the QR decomposition `G = O R`: its columns are the normalized
Gram–Schmidt vectors of the columns of `G` (`12-spectra.tex:51`). -/
noncomputable def qrFrame (G : Matrix (Fin d) (Fin d) ℝ) (_hG : G.det ≠ 0) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a j => (InnerProductSpace.gramSchmidtNormed ℝ (WithLp.toLp 2 ∘ G.col) j).ofLp a

/-- `Y` is a Brownian motion with drift `m` and covariance `S`: a Gaussian process with
`E Y_t = t m`, `Cov(Y_s, Y_t) = (s ∧ t) S` and almost surely continuous paths (`12-spectra.tex:56`). -/
def IsDriftedBrownian (Y : ℝ≥0 → Ω → Fin d → ℝ) (m : Fin d → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (P : Measure Ω) : Prop :=
  IsGaussianProcess (fun p : ℝ≥0 × Fin d => fun ω => Y p.1 ω p.2) P ∧
    (∀ t i, ∫ ω, Y t ω i ∂P = t * m i) ∧
    (∀ s t i j, ∫ ω, (Y s ω i - s * m i) * (Y t ω j - t * m j) ∂P = min s t * S i j) ∧
    ∀ᵐ ω ∂P, Continuous fun t => Y t ω

variable {hX : IsSepNoise P X σS2 σΩ2 k₀}

/-- Invertibility of the normalized flow of the smooth version. -/
theorem detOneFlow_det_ne_zero {β : ℝ}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (detOneFlow σS2 σΩ2 β E' t ω x).det ≠ 0 := by
  rw [detOneFlow, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) (hE'.2.2 t ω x)

/-- Invertibility of the normalized flow applied to an orthogonal frame. -/
theorem detOneFlow_mul_frame_det_ne_zero {β : ℝ}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E')
    (hΞo : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero (detOneFlow_det_ne_zero hE' t ω x)
    ((Matrix.UnitaryGroup.det_isUnit ⟨Ξ x, hΞo x⟩).ne_zero)

/-- The tilt `w^θ_t(x) := exp(θ · (L(t,x) - ℓ t) - I_θ t)`, `I_θ = I(ℓ + kθ)`, for a frame field
`Ξ` and `L(t, x) = qrLog (Γ_t(x) Ξ(x))` (`12-spectra.tex:70`); `v = energyExponent d σS2 β`. -/
noncomputable def tiltWeight {Ω : Type*} (σS2 σΩ2 β : ℝ)
    (E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β)
    (θ : Fin d → ℝ) (_hθ : θ ∈ sumZero d)
    (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (_hΞm : Measurable Ξ) (_hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d))
    (hG : (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x).det ≠ 0) : ℝ :=
  let v := energyExponent d σS2 β
  Real.exp (θ ⬝ᵥ (qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x) hG -
    (t : ℝ) • qrDrift d hd v) - qrRate d hd v hv0 (tiltPoint d hd v θ _hθ) * t)

/-- `σ` is the tilted measure `σ_{θ,Ξ}` of Lemma 12.5(b) (`12-spectra.tex:76`): for every `ω` a
Radon measure, a.e. measurable as a random measure, with `w_j(x) dx → σ` vaguely along the integers
for each smooth invertible version of `E`. The finite-depth densities are a.s. locally integrable. -/
def IsTiltLimit (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (hd : 2 ≤ d) (hv0 : 0 < energyExponent d σS2 β) (θ : Fin d → ℝ)
    (Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (σ : Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (hθ : θ ∈ sumZero d) (hΞm : Measurable Ξ)
    (hΞo : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ),
    let v := energyExponent d σS2 β
    v < 2 * d ∧ qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d ∧
    (∃ E', IsSmoothContVersion hX β E') ∧
    AEMeasurable σ P ∧ (∀ ω, IsLocallyFiniteMeasure (σ ω)) ∧
    ∀ E' (hE' : IsSmoothContVersion hX β E'),
      let w := fun (t : ℝ≥0) ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞo t ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞo t ω x)
      (∀ j : ℕ, ∀ᵐ ω ∂P, LocallyIntegrable (w j ω) volume) ∧
      ∀ᵐ ω ∂P, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j : ℕ => ∫ x, f x * w j ω x) atTop (𝓝 (∫ x, f x ∂σ ω))

/-- `Υ_i(x) := sup {|Γ_{i,i+1}(y)| + |Γ_{i,i+1}(y)⁻¹| + e^{-i} |∇Γ_{i,i+1}(y)| :
|y - x| ≤ 3√d e^{-i}}`
(`12-spectra.tex:49`), in `ℝ≥0∞`; the derivative is that of `y ↦ Γ_{i,i+1}(y)` as a map into the
operators on `ℝ^d` with the operator norm. -/
noncomputable def bandModulus {β : ℝ}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsSmoothContVersion hX β E') (i : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  let B := fun y => bandFlow σS2 σΩ2 β E' i (i + 1) ω y (le_add_of_nonneg_right zero_le_one)
    (detOneFlow_det_ne_zero hE' i ω y)
  ⨆ y ∈ Metric.closedBall x (3 * Real.sqrt d * Real.exp (-(i : ℝ))),
    ENNReal.ofReal (matrixOpNorm (B y) + matrixOpNorm (B y)⁻¹ +
      Real.exp (-(i : ℝ)) * ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (B y')) y‖)

/-- The cube `Q = gridCube a r k` of a grid of side `r = e^{-t} ≤ 1` is `(θ, δ)`-bad for `μ` and
the tilted measure `σ = σ_θ` (`12-spectra.tex:128`), with `α = α_θ`, `I = I_θ`: `log μ(Q') ∉ [-(α +
δ)t, -(α - δ)t]` for `Q' = Q` or `Q' = 3Q`, or `σ(3Q) > e^{-(d - I - δ)t}`; here `e^{-ct} = r^c`. -/
def IsBadCube (μ σ : Measure (EuclideanSpace ℝ (Fin d))) (α I δ : ℝ) (_hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (_hrle : r ≤ 1)
    (k : Fin d → ℤ) : Prop :=
  let Q := gridCube a r hr k
  let Q' := tripleCube (a + WithLp.toLp 2 (fun i => r * k i)) r hr
  ¬ (ENNReal.ofReal (r ^ (α + δ)) ≤ μ Q ∧ μ Q ≤ ENNReal.ofReal (r ^ (α - δ))) ∨
    ¬ (ENNReal.ofReal (r ^ (α + δ)) ≤ μ Q' ∧ μ Q' ≤ ENNReal.ofReal (r ^ (α - δ))) ∨
    ENNReal.ofReal (r ^ ((d : ℝ) - I - δ)) < σ Q'

theorem qrFrame_mem_orthogonalGroup (G : Matrix (Fin d) (Fin d) ℝ) (hG : G.det ≠ 0) :
    qrFrame G hG ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  let f : Fin d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ∘ G.col
  have hf : LinearIndependent ℝ f :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hG).map'
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective)
  have hO := orthonormal_iff_ite.mp (InnerProductSpace.gramSchmidtNormed_orthonormal hf)
  apply (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).2
  ext i j
  simpa [f, qrFrame, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, RCLike.inner_apply,
    mul_comm] using hO i j

end MatrixChaos
