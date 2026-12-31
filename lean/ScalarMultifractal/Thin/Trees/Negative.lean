module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.sigmaOneLegendre
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
public import ScalarMultifractal.Frozen.Defs.traceMeasure
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.SigmaOne.Law.Main
import ScalarMultifractal.SigmaOne.Rate.Legendre
import ScalarMultifractal.SigmaOne.Rate.Main
import ScalarMultifractal.SigmaOne.Rate.Minimum
import ScalarMultifractal.Thin.Trees.TreeConsequences

/-! # The trace at negative orders (Proposition 9.1)

Source: `sections/09-thin.tex:11-20`. The statement. The large deviation bounds are Lemma 9.4(a),
the comparison of `K_d` with its quadratic form is Lemma 9.3, and the bound of `T̄(q)` is Lemma
9.11(b) at one exponent `x > -1` with `qx - J(x)` close to `K_d(q)`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

variable {d : ℕ}

/-- An exponent `x > -1` at which `qx - J(x)` is close to `K_d(q)`. -/
private theorem exists_near_legendre [NeZero d] (hd : 2 ≤ d) (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : ℝ) (hx : -1 < x), sigmaOneLegendre hd q - ε < q * x - sigmaOneRate hd x hx.le := by
  have : Nonempty {x : ℝ // -1 ≤ x} := ⟨⟨-1, le_rfl⟩⟩
  obtain ⟨⟨x, hx⟩, h⟩ := exists_lt_of_lt_ciSup
    (show sigmaOneLegendre hd q - ε / 2 < sigmaOneLegendre hd q by linarith)
  have hc : Continuous fun y : Set.Ici (-1 : ℝ) ↦ q * y.1 - sigmaOneRate hd y.1 y.2 :=
    (continuous_const.mul continuous_subtype_val).sub (SigmaOne.Rate.continuous_sigmaOneRate hd)
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 hc ⟨x, hx⟩ (ε / 2) (by positivity)
  have hx' : -1 < x + δ / 2 := by linarith
  have h1 := hc ⟨x + δ / 2, hx'.le⟩ (by
    rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  rw [Real.dist_eq] at h1
  refine ⟨x + δ / 2, hx', ?_⟩
  have h2 := (abs_lt.1 h1).1
  dsimp only at h h2
  linarith

/-- Proposition 9.1 (the trace at negative orders, `09-thin.tex:11–20`). `J` is the rate function of
`t⁻¹ log(e^{−t} σ₁(F_t)²)` (the bounds of Lemma 9.4(a)), `J = J_e` on `[x_*, ∞)`, and
`d(q − 1) − γK_d(q)` equals `T₀(q)` for `−1/2 ≤ q < 0` and exceeds `T₀(q)` for `q < −1/2`. For every
`q < 0` and `ε > 0`, `γ₀` is an existential constant of the data, `q`, `ε`: for every `γ ≤ γ₀`,
every law and every energy measure, almost surely on `{τ(A_*) > 0}`,
`T̄(q; τ, A_*) ≤ d(q − 1) − γK_d(q) + εγ`. -/
theorem trace_negative_orders (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let xs : ℝ := -(2 / ((d : ℝ) + 2))
    (∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
      let Z : ℝ≥0 → Ω₀ → ℝ := fun t ω ↦ (t : ℝ)⁻¹ * Real.log (Real.exp (-(t : ℝ)) *
        Book.Ch02.matrixOperatorNorm (MatrixChaos.brownianSL hG₀ t ω) ^ 2)
      (∀ C : Set ℝ, IsClosed C →
        limsup (fun t : ℝ≥0 ↦ ENNReal.log (P₀ {ω | Z t ω ∈ C}) * (((t : ℝ)⁻¹ : ℝ) : EReal))
            atTop ≤
          -⨅ (x : ℝ) (hx : -1 ≤ x) (_ : x ∈ C), ((sigmaOneRate (d := d) hd x hx : ℝ) : EReal)) ∧
      ∀ O : Set ℝ, IsOpen O →
        -⨅ (x : ℝ) (hx : -1 ≤ x) (_ : x ∈ O), ((sigmaOneRate (d := d) hd x hx : ℝ) : EReal) ≤
          liminf (fun t : ℝ≥0 ↦ ENNReal.log (P₀ {ω | Z t ω ∈ O}) * (((t : ℝ)⁻¹ : ℝ) : EReal))
            atTop) ∧
    (∀ (x : ℝ) (hx : -1 ≤ x), xs ≤ x →
      sigmaOneRate (d := d) hd x hx = ((d : ℝ) + 2) / 8 * (x - xs) ^ 2) ∧
    (∀ γ : ℝ, 0 < γ → ∀ q : ℝ, q < 0 →
      let a : ℝ := 2 * γ / ((d : ℝ) + 2)
      let T0 : ℝ := d * (q - 1) - a * q * (q - 1)
      (-(1 / 2) ≤ q → d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q = T0) ∧
      (q < -(1 / 2) → T0 < d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q)) ∧
    ∀ q : ℝ, ∀ hq : q < 0, ∀ ε : ℝ, 0 < ε → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        0 < traceMeasure (μ ω) hA (cube 0 (-2)) →
        limsup (fun N : ℕ ↦ partitionExponent (traceMeasure (μ ω) hA) q
            (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne
            (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop ≤
          ((d * (q - 1) - γ * sigmaOneLegendre (d := d) hd q + ε * γ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro xs
  refine ⟨fun Ω₀ _ P₀ _ G₀ hG₀ ↦ ?_, (sigmaOneRate_props d hd).2.2.2.2.2.1, fun γ hγ q hq ↦ ?_,
    fun q hq ε hε ↦ ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := sigmaOne_rates d hd Ω₀ P₀ G₀ hG₀
    exact ⟨h1, h2⟩
  · intro a T0
    obtain ⟨h1, h2⟩ := (sigmaOneRate_props d hd).2.2.2.2.2.2 q hq
    have e : d * (q - 1) - γ * (2 * q * (q - 1) / ((d : ℝ) + 2)) = T0 := by
      simp only [T0, a]
      ring
    refine ⟨fun h ↦ by rw [h2.2 h, e], fun h ↦ ?_⟩
    have h3 := lt_of_le_of_ne h1 fun h' ↦ absurd (h2.1 h') (not_le.2 h)
    rw [← e]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left h3 hγ) _
  · obtain ⟨x, hx, hxK⟩ := exists_near_legendre hd q (half_pos hε)
    obtain ⟨γ₀, hγ₀, H⟩ := tree_consequences d hd cstar hcstar κ hκ {x} isCompact_singleton (ε / 4)
      (by positivity)
    refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hR μ hμ ↦ ?_⟩
    filter_upwards [(H γ hγ hle M hM hR μ hμ).1 (Set.singleton_subset_iff.2 hx)] with ω ⟨hA, hω⟩
    refine ⟨hA, fun hpos ↦ ?_⟩
    obtain ⟨-, -, h, -⟩ := hω hpos x rfl
    refine (h q hq.ne).trans (EReal.coe_le_coe_iff.2 ?_)
    have h1 := mul_lt_mul_of_pos_left hxK hγ
    linarith only [h1]

end ScalarMultifractal
