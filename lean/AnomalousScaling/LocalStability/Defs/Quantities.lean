module

public import AnomalousScaling.LocalStability.Defs.Field
public import AnomalousScaling.Prelim.Defs.Size
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.Geometry.OverlapCube
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The quantities on the Whitney cubes

AZ `sections/12-local-stability.tex:115-120` and `:259-267`. For a Whitney cube `Q` of scale
`l` (`3^k Q = cube (cubeCenter Q) (l + k)`):

* `σ_Q = σbar (l + 2)`; `H_Q = cubeSkew ν L Q ω`, `H⁺_Q = cubeSkew ν m Q ω`;
* `Ψ_Q = patchPsi … L L`, `Ψ⁺_Q = patchPsi … L m`;
* `E_Q = patchSmoothSize γ (M_·(27Q)) l m`; `F = shellSum γ (M_·(W)) L m`;
* `ē_Q = patchBarError E₁₆ Q`; `p_Q = patchFactor M₀ ē E`, `e_Q = patchError M₀ ē E`;
* `𝔐[x; F] = whitneySum`, `𝔐^δ = whitneyForcingSum`, `ε_far² = farEnergySq`.

The shell sizes `M_k(S)` of `(e.root.shell)` enter as a function `Msh : ℤ → ℝ`, and the errors
at the cutoff `ℰ_{1/16}(z + □_i; L)` as a function `E16 : Vec d → ℤ → ℝ`. The sums over the
Whitney family are in `ℝ≥0∞`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- The triadic dilate `3^k Q` of a cube is the cube of scale `l + k` with the same centre. -/
theorem dilatedCube_zpow_eq_cube (Q : TriadicCube d) (k : ℤ) :
    dilatedCube ((3 : ℝ) ^ k) Q = cube (cubeCenter Q) (Q.scale + k) := by
  have h : cube (cubeCenter Q) (Q.scale + k) =
      Metric.ball (cubeCenter Q) ((3 : ℝ) ^ k * cubeRadius Q) := by
    have h0 : openCubeSet (originCube d (Q.scale + k)) =
        Metric.ball 0 ((3 : ℝ) ^ k * cubeRadius Q) := by
      rw [← ball_cubeCenter_eq_openCubeSet]
      congr 1
      · funext i
        simp [cubeCenter, originCube]
      · simp only [cubeRadius, cubeScaleFactor, originCube, zpow_add₀ (three_ne_zero' ℝ)]
        ring
    rw [cube, h0, Metric.vadd_ball, vadd_eq_add, add_zero]
  rw [h, dilatedCube]

/-- The constant skew matrix `(k_m - k_{l+2})_{9Q}`: `H_Q` at `m = L`, and `H⁺_Q`. -/
@[expose] noncomputable def cubeSkew (ν : ℝ) (m : ℤ) (Q : TriadicCube d)
    (ω : ℤ → ShellField d) : Mat d :=
  volumeAverageMat (cube (cubeCenter Q) (Q.scale + 2))
    fun y ↦ coeffField ν m ω y - coeffField ν (Q.scale + 2) ω y

/-- `Ψ_Q` (at `m = L`) and `Ψ⁺_Q`: the constant `(k_m - k_{l+2})_{9Q} + σ_Q I` minus the
modified field of cutoff `m`. -/
@[expose] noncomputable def patchPsi (ν : ℝ) (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' L m : ℤ)
    (Q : TriadicCube d) (ω : ℤ → ShellField d) : CoeffField d := fun x ↦
  cubeSkew ν m Q ω + σbar (Q.scale + 2) • (1 : Mat d) - patchCoeffFine ν σbar W' L' L m ω x

/-- At `m = L` the fine modified field is `ã_L`. -/
theorem patchCoeffFine_self (ν : ℝ) (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' L : ℤ)
    (ω : ℤ → ShellField d) :
    patchCoeffFine ν σbar W' L' L L ω = patchCoeff ν σbar W' L' L ω := by
  funext x
  simp [patchCoeffFine]

/-- `∑_{l < k ≤ m} 3^{-(1-γ)(k-l)} M_k`: the variable `F` of the source at `l = L`. -/
@[expose] noncomputable def shellSum (γ : ℝ) (Msh : ℤ → ℝ) (l m : ℤ) : ℝ :=
  ∑ k ∈ Finset.Ioc l m, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) * Msh k

/-- `E_Q = γ |log γ|² + √γ ∑_{l < k ≤ m} 3^{-(1-γ)(k-l)} M_k(27Q)`. -/
@[expose] noncomputable def patchSmoothSize (γ : ℝ) (Msh : ℤ → ℝ) (l m : ℤ) : ℝ :=
  γ * |Real.log γ| ^ 2 + Real.sqrt γ * shellSum γ Msh l m

/-- `ē_Q = ℰ_{1/16}(9Q; L) + ℰ_{1/16}(81Q; L)`. -/
@[expose] noncomputable def patchBarError (E16 : Vec d → ℤ → ℝ) (Q : TriadicCube d) : ℝ :=
  E16 (cubeCenter Q) (Q.scale + 2) + E16 (cubeCenter Q) (Q.scale + 4)

/-- `p_Q = (1 + ē_Q + E_Q)^{M₀}`. -/
@[expose] def patchFactor (M₀ : ℕ) (ebar E : ℝ) : ℝ := (1 + ebar + E) ^ M₀

/-- `e_Q = p_Q (ē_Q + E_Q)`. -/
@[expose] def patchError (M₀ : ℕ) (ebar E : ℝ) : ℝ := patchFactor M₀ ebar E * (ebar + E)

/-- `𝔐[x; F] = ∑_Q (|Q| / |W'|) x_Q² M(81Q; F)²` over the Whitney cubes. -/
@[expose] noncomputable def whitneySum (W' : Set (Vec d)) (L' : ℤ) (x : TriadicCube d → ℝ)
    (F : Vec d → ℝ) : ℝ≥0∞ :=
  ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 / (volume W').toReal * x Q.1 ^ 2 *
    cubeOscillation (cube (cubeCenter Q.1) (Q.1.scale + 4)) (Q.1.scale + 4) F ^ 2)

/-- `𝔐^δ = ∑_Q (|Q| / |W'|) p_Q² δ_{l_Q+4}(81Q; g)²` over the Whitney cubes. -/
@[expose] noncomputable def whitneyForcingSum (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' : ℤ)
    (p : TriadicCube d → ℝ) (g : Vec d → Vec d) : ℝ≥0∞ :=
  ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1 / (volume W').toReal * p Q.1 ^ 2) *
    sizeDelta σbar (Q.1.scale + 4) (cube (cubeCenter Q.1) (Q.1.scale + 4)) g ^ 2

/-- `ε_far² = σ̄_{L'} |W'| ∑_Q |Q| ⨍_{5Q} σ_Q |∇ψ|²`, with `Dψ` the gradient of `ψ`. -/
@[expose] noncomputable def farEnergySq (σbar : ℤ → ℝ) (W' : Set (Vec d)) (L' : ℤ)
    (Dψ : Vec d → Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (σbar L' * (volume W').toReal) *
    ∑' Q : whitneyCubes W' L', ENNReal.ofReal (cubeVolume Q.1) *
      ⨍⁻ x in dilatedCube 5 Q.1,
        ENNReal.ofReal (σbar (Q.1.scale + 2) * vecNormSq (Dψ x)) ∂volume

end AnomalousScaling.LocalStability
