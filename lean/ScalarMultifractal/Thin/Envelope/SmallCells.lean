module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.sigmaOneRate
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Frozen.cubeCells_measurableSet
import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Thin.Envelope.PositiveMass
import ScalarMultifractal.Thin.Envelope.Rates
import ScalarMultifractal.Thin.Trees.TreeConsequences

/-! # Probabilities of small cells (Proposition 9.13)

Source: `sections/09-thin.tex:156-166`. On `{τ(A_*) > 0}` the trees give the proportion of the small
cells; the event has probability at least `3/4`, so the mean proportion has the same lower rate. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

/-- Proposition 9.13 (probabilities of small cells, `09-thin.tex:156–164`). For every `x > −1` and
`ε > 0`, `γ₀` is an existential constant of the data, `x`, `ε`. For every `γ ≤ γ₀`, every law, every
energy measure and every `A < d − γx`:
`liminf_N N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{−N}(A_*)} ℙ[τ(Q) < 3^{−AN}] ≥ −γ(J(x) + ε)`; in particular, if
`γ(J(x) + ε) < d`, no bound `ℙ[τ(Q) < 3^{−AN}] ≤ ε_N 3^{−dN}` with `∑_N ε_N < ∞` holds uniformly in
the cells `Q ∈ 𝒞_{−N}(A_*)` (depth `N + 2`; `τ(Q)` is the cell mass `tr M_γ(ω)(Q)`). -/
theorem small_cell_prob (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ x : ℝ, ∀ hx : -1 < x, ∀ ε : ℝ, 0 < ε →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ A : ℝ, A < d - γ * x →
        let event : ℕ → Set (Vec d) → Set (ℤ → ShellField d) := fun N Q ↦
          {ω | energyCellMass none (μ ω) Q < ENNReal.ofReal ((3 : ℝ) ^ (-(A * ((N : ℝ) + 2))))}
        let pr : ℕ → Set (Vec d) → ℝ≥0∞ := fun N Q ↦ M.P.toMeasure (event N Q)
        let Jx : ℝ := sigmaOneRate (d := d) hd x hx.le
        (∀ N : ℕ, ∀ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
          MeasurableSet (event N Q)) ∧
        ((-(γ * (Jx + ε)) : ℝ) : EReal) ≤ lowerLogRate (fun N : ℕ ↦
          (∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega), pr N Q) /
            ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) ∧
        (γ * (Jx + ε) < d → ¬ ∃ εN : ℕ → ℝ, Summable εN ∧
          ∀ N : ℕ, ∀ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
            pr N Q ≤ ENNReal.ofReal (εN N * (3 : ℝ) ^ (-((d : ℝ) * ((N : ℝ) + 2))))) := by
  have : NeZero d := ⟨by omega⟩
  intro x hx ε hε
  obtain ⟨γ1, h1, H1⟩ := tree_consequences d hd cstar hcstar κ hκ {x} isCompact_singleton (ε / 2)
    (by positivity)
  obtain ⟨γ2, h2, H2⟩ := positive_mass_prob d hd cstar hcstar κ hκ
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot μ hμ A hA ↦ ?_⟩
  intro event pr Jx
  have hev (N : ℕ) (Q : Set (Vec d)) (hQ : Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)) :
      MeasurableSet (event N Q) :=
    Pressure.Energy.measurable_energyCellMass hμ.2.1 none (cubeCells_measurableSet _ _ _ _ Q hQ)
      measurableSet_Iio
  have hrate : ((-(γ * (Jx + ε)) : ℝ) : EReal) ≤ lowerLogRate (fun N : ℕ ↦
      (∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega), pr N Q) /
        ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) := by
    let X (N : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
      (∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega),
        (event N Q).indicator 1 ω) /
        ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞)
    have hm (N : ℕ) (Q) (hQ : Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)) :
        Measurable fun ω ↦ (event N Q).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω :=
      measurable_one.indicator (hev N Q hQ)
    have hX (N : ℕ) : ∫⁻ ω, X N ω ∂M.P.toMeasure =
        (∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega), pr N Q) /
          ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞) := by
      simp only [X, div_eq_mul_inv]
      rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ (hm N)), lintegral_finsetSum _ (hm N)]
      congr 1
      exact Finset.sum_congr rfl fun Q hQ ↦ lintegral_indicator_one (hev N Q hQ)
    obtain ⟨hA1, hA2⟩ := H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ none
    simp only [← hX]
    refine Thin.Envelope.le_lowerLogRate_lintegral
      (fun N ↦ ((Finset.measurable_fun_sum _ (hm N)).div_const _).aemeasurable) hA1 hA2 ?_
    filter_upwards [(H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ).1
      (Set.singleton_subset_iff.2 hx)] with ω ⟨hP, hω⟩ hpos
    have hpos' : 0 < traceMeasure (μ ω) hP (cube 0 (-2)) := by
      rw [show traceMeasure (μ ω) hP (cube 0 (-2)) = _ from
        energyMeasureOf_apply none hP (measurableSet_cube _ _)]
      exact hpos
    obtain ⟨-, -, -, -, h⟩ := hω hpos' x rfl
    have h3 := h A hA
    rw [show 2 * (ε / 2) = ε by ring] at h3
    refine h3.trans_eq (congrArg lowerLogRate (funext fun N ↦ congrArg (· / _)
      (Finset.sum_congr rfl fun Q hQ ↦ ?_)))
    have e : traceMeasure (μ ω) hP Q = energyCellMass none (μ ω) Q :=
      energyMeasureOf_apply none hP (cubeCells_measurableSet _ _ _ _ Q hQ)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, event, e, Pi.one_apply]
  refine ⟨hev, hrate, fun hlt ⟨εN, hs, hb⟩ ↦ ?_⟩
  obtain ⟨t, ht1, ht2⟩ := exists_between (neg_lt_neg hlt)
  obtain ⟨N, hN1, hN2⟩ := ((Thin.Envelope.eventually_rpow_le hrate ht2).and
    (hs.tendsto_atTop_zero.eventually (ge_mem_nhds one_pos))).exists
  have hc : ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos.ne'
  have h3 : (∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega), pr N Q) /
      ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℝ) * ((N : ℝ) + 2)))) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun Q hQ ↦ (hb N Q hQ).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_left (by positivity) hN2
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hN1.trans h3)
  rw [Real.rpow_le_rpow_left_iff (by norm_num)] at h4
  have h5 := mul_lt_mul_of_pos_right ht1 (show (0 : ℝ) < (N : ℝ) + 2 by positivity)
  linarith

end ScalarMultifractal
