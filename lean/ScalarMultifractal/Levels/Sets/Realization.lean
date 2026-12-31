module

public import AnomalousScaling.Frozen.Defs.cube
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Levels.Parent.Statement
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Levels.Sets.LevelTree
import ScalarMultifractal.Levels.Sets.Orders
import ScalarMultifractal.Levels.Sets.Start

/-!
# The level sets on one almost sure event

Source: `sections/07-levels.tex:140-160` (proof of Theorem 3.7). Suppose that the almost sure assertion of
Proposition 7.5 holds for every compact `K ⊂ D`, every differentiability order `b ∈ (q₀, q₁)` of the concave
`T` and every `η > 0`. On one event, for every measure `μ` of the family, every open `V ⊆ D` with `μ(V) > 0`,
every `b ∈ (q₀, q₁)` and every supergradient `t` of `T` at `b`, a measure of dimension at least `b t - T(b)`
lives on a compact subset of the level set of `t` in `V`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Levels.Sets

open Parent

variable {d : ℕ}

private theorem Eligible.congr {H : ℝ} {μ μ' : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ}
    (h : ∀ (q : Vec d) (n : ℤ), μ (cube q n) = μ' (cube q n)) (he : Eligible H μ c m) : Eligible H μ' c m := by
  unfold Eligible at he ⊢
  rwa [← h, ← h]

private theorem HasChildren.congr {μ μ' : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ} {r t δ κ : ℝ}
    (h : ∀ (q : Vec d) (n : ℤ), μ (cube q n) = μ' (cube q n)) (hc : HasChildren μ c m r t δ κ) :
    HasChildren μ' c m r t δ κ := by
  unfold HasChildren at hc ⊢
  simpa only [h] using hc

/-- Children at the slope `t'` with the tolerance `η` are children at the slope `t` with a larger
tolerance. -/
private theorem HasChildren.shift {μ : Set (Vec d) → ℝ≥0∞} {c : Vec d} {m : ℕ} {r r' t t' η ε κ : ℝ}
    (h : HasChildren μ c m r t' η κ) (hr : r' ≤ r) (ht : |t' - t| + η ≤ ε) :
    HasChildren μ c m r' t ε κ := by
  obtain ⟨h1, h2⟩ := abs_le.1 (by linarith : |t' - t| ≤ ε - η)
  obtain ⟨𝒬, hcard, hdisj, hQ⟩ := h.mono hr le_rfl le_rfl
  have hL : (0 : ℝ) ≤ parentDepth m := Nat.cast_nonneg _
  refine ⟨𝒬, hcard, hdisj, fun z hz ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hQ z hz
  refine ⟨a1, a2, (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hL)))).trans a3,
    a4.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hL)))), a5⟩

/-- The compact sets which exhaust `D`. -/
private def closedCell (d ι : ℕ) : Set (Vec d) := Metric.closedBall 0 (1 / 2 - 1 / ((ι : ℝ) + 3))

private theorem closedCell_subset (ι : ℕ) : closedCell d ι ⊆ cube 0 0 := by
  rw [IntermittentField.Dimension.cube_eq_ball, zpow_zero]
  have : (0 : ℝ) < 1 / ((ι : ℝ) + 3) := by positivity
  exact Metric.closedBall_subset_ball (by linarith)

/-- An open set `V ⊆ D` of positive measure has an open part of positive measure in one of the compact
sets. -/
private theorem exists_open_part {μ : Measure (Vec d)} {V : Set (Vec d)} (hV : IsOpen V) (hVD : V ⊆ cube 0 0)
    (h : 0 < μ V) : ∃ (ι : ℕ) (U : Set (Vec d)), IsOpen U ∧ U ⊆ V ∧ U ⊆ closedCell d ι ∧ 0 < μ U := by
  have hcov : V ⊆ ⋃ ι : ℕ, V ∩ Metric.ball 0 (1 / 2 - 1 / ((ι : ℝ) + 3)) := by
    intro x hx
    have hx' := hVD hx
    rw [IntermittentField.Dimension.cube_eq_ball, zpow_zero, Metric.mem_ball] at hx'
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx')
    refine Set.mem_iUnion.2 ⟨n, hx, Metric.mem_ball.2 ?_⟩
    have : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by gcongr; norm_num
    linarith
  obtain ⟨ι, hι⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ (h.trans_le (measure_mono hcov)).ne' h0)
  exact ⟨ι, _, hV.inter Metric.isOpen_ball, Set.inter_subset_left,
    Set.inter_subset_right.trans Metric.ball_subset_closedBall, hι⟩

/-- **The event of Theorem 3.7.** The hypothesis `hpar` is the almost sure assertion of Proposition 7.5.
The measure `ϖ` is used in Theorem 3.7 and for the tilted measures. -/
theorem ae_exists_measure_exactLevelSet {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {μ : Ω → VectorMeasure (Vec d) (Mat d)} {T : ℝ → ℝ} {a₀ a₁ q₀ q₁ H : ℝ}
    (hT : ConcaveOn ℝ (Set.Icc a₀ a₁) T) (h₀ : a₀ < q₀) (h₁ : q₁ < a₁)
    (hH : (d : ℝ) + (⨆ b : Set.Ioo q₀ q₁, |derivWithin T (Set.Ioi (b : ℝ)) b - d|) < H)
    (hpar : ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∀ b ∈ Set.Ioo q₀ q₁, DifferentiableAt ℝ T b →
      ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂Pr, ∀ᶠ m : ℕ in atTop, ∀ z : Fin d → ℤ, latticePt (-(m : ℤ)) z ∈ K →
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          Eligible H (energyCellMass s (μ ω)) (latticePt (-(m : ℤ)) z) m →
            HasChildren (energyCellMass s (μ ω)) (latticePt (-(m : ℤ)) z) m
              (b * deriv T b - T b - η) (deriv T b) η (doublingConst d)) :
    ∀ᵐ ω ∂Pr, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, IsFiniteMeasure (energyMeasureOf s (μ ω) hA) →
      (∀ (n : ℤ) (z : Fin d → ℤ), energyMeasureOf s (μ ω) hA (frontier (cube (latticePt n z) n)) = 0) →
      ∀ (V : Set (Vec d)) (hV : IsOpen V), V ⊆ cube 0 0 → 0 < energyMeasureOf s (μ ω) hA V →
      ∀ b ∈ Set.Ioo q₀ q₁, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t → t ≤ derivWithin T (Set.Iio b) b →
        ∃ (ϖ : Measure (Vec d)) (Λ : Set (Vec d)), IsCompact Λ ∧ ϖ Λ = 1 ∧
          Λ ⊆ exactLevelSet (energyMeasureOf s (μ ω) hA) t V hV ∧
          ∀ r : ℝ, r < b * t - T b →
            ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ Λ, ϖ (Metric.ball x ρ) ≤ ENNReal.ofReal ρ ^ r := by
  obtain ⟨S, hSc, hS, hSd⟩ := exists_countable_orders hT h₀ h₁
  have key : ∀ᵐ ω ∂Pr, ∀ b ∈ S, ∀ ι n : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : Fin d → ℤ,
      latticePt (-(m : ℤ)) z ∈ closedCell d ι →
        ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          Eligible H (energyCellMass s (μ ω)) (latticePt (-(m : ℤ)) z) m →
            HasChildren (energyCellMass s (μ ω)) (latticePt (-(m : ℤ)) z) m
              (b * deriv T b - T b - 1 / ((n : ℝ) + 1)) (deriv T b) (1 / ((n : ℝ) + 1)) (doublingConst d) :=
    (ae_ball_iff hSc).2 fun b hb ↦ ae_all_iff.2 fun ι ↦ ae_all_iff.2 fun n ↦
      hpar _ (isCompact_closedBall _ _) (closedCell_subset ι) b (hS b hb).1 (hS b hb).2 _ (by positivity)
  filter_upwards [key] with ω hω hA s hfin hface V hV hVD hpos b hb t ht₁ ht₂
  have happ (q : Vec d) (n : ℤ) : energyMeasureOf s (μ ω) hA (cube q n) = energyCellMass s (μ ω) (cube q n) :=
    energyMeasureOf_apply s hA (measurableSet_cube q n)
  obtain ⟨ι, U, hU, hUV, hUK, hUpos⟩ := exists_open_part hV hVD hpos
  have hdH := leftDeriv_le_iSup hT h₀ h₁ hb d
  have h0 : 0 ≤ ⨆ b : Set.Ioo q₀ q₁, |derivWithin T (Set.Ioi (b : ℝ)) b - d| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  refine exists_measure_exactLevelSet (energyMeasureOf s (μ ω) hA) ht₁ ht₂ (H := H) (by linarith) hV hUV
    (R := U) (fun u hu ε hε ↦ ?_)
    (eventually_exists_eligible hface hU (hUV.trans hVD) hUpos (by linarith)).frequently
  obtain ⟨b', hb', hd1, hd2⟩ := hSd b hb u hu (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [hω b' hb' ι n] with m hm z hz he
  have h2 := hm z (hUK hz) s (Eligible.congr happ he)
  refine HasChildren.congr (fun q n ↦ (happ q n).symm) (HasChildren.shift h2 ?_ (by linarith))
  linarith [(abs_lt.1 hd2).1]

end ScalarMultifractal.Levels.Sets
