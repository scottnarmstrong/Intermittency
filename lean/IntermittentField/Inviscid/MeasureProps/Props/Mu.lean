module

public import IntermittentField.Inviscid.MeasureProps.Props.Trace
public import IntermittentField.Inviscid.MeasureProps.Props.Ball
import IntermittentField.Inviscid.Uniqueness.Approximation

/-!
# The energy measure of a ball and of its frontier, in `L^p(ℙ)` (Step 2 of Theorem 3.1(d))

Let `Q = B(c, r)`. From `‖τ^ν(N_δ(∂Q))‖_{L^p} ≤ ε(δ)` for all `ν` (`ivmeasA_faces_moments`):
* `ivprop_lp_last`: `‖ |∫ φ_n dμ - μ(Q)| ‖_{L^p} ≤ d ε(δ)` for `n ≥ 1/δ`;
* `ivprop_frontier_null`: `μ_ω(∂Q) = 0` almost surely (`p = 1`, `δ → 0`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

variable [NeZero d]

/-- **The `μ`-side error of the cutoff**: `‖ |∫ φ_n dμ - μ(Q)| ‖_{L^p} ≤ d ε`. -/
theorem ivprop_lp_last (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {c : Vec d} {r : ℝ} {δ : ℝ} {n : ℕ} (hn : 0 < n)
    (hδ : 1 / (n : ℝ) ≤ δ) {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0∞}
    (hε : ∀ ν : {v : ℝ // 0 < v}, ivprop_lp M.P.toMeasure p
      (fun ω ↦ ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ)) ≤ ε) :
    ivprop_lp M.P.toMeasure p (fun ω ↦ ENNReal.ofReal (ivprop_S
      (∫ᵛ x, ivprop_phi (ball c r) n x ∂•μ ω - μ ω (ball c r)))) ≤ ENNReal.ofReal d * ε := by
  have hK : IsCompact (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.isCompact_closure
  have hsupp := hμ.1
  refine ivprop_lp_le_of_ae_tendsto (X := fun j ω ↦ ENNReal.ofReal (ivprop_S
    (∫ᵛ x, (ivprop_phi (ball c r) (n + j) x - ivprop_phi (ball c r) n x) ∂•μ ω))) (by linarith)
    (fun j ↦ ?_) (Eventually.of_forall fun ω ↦ ?_) (fun j ↦ ?_)
  · exact ((ivprop_continuous_S.measurable.comp (ivprop_measurable_Z M hμ
      ((ivprop_continuous_phi _ _).sub (ivprop_continuous_phi _ _)))).ennreal_ofReal).aemeasurable
  · have h1 := ivprop_tendsto_integral_indicator (ν := μ ω) (G := fun m x ↦ ivprop_phi (ball c r) m x)
      (fun m ↦ ivprop_continuous_phi _ m) (fun m x ↦ by
        rw [abs_of_nonneg (ivprop_phi_nonneg _ m x)]; exact ivprop_phi_le_one _ m x)
      measurableSet_ball (ivprop_tendsto_phi isOpen_ball (nonempty_compl.2 (ivprop_ball_ne_univ c r)))
    have h2 := (h1.comp (tendsto_add_atTop_nat n)).sub_const (∫ᵛ x, ivprop_phi (ball c r) n x ∂•μ ω)
    have h3 := ((ENNReal.continuous_ofReal.tendsto _).comp
      ((ivprop_continuous_S.tendsto _).comp h2))
    have e : ivprop_S (∫ᵛ x, ivprop_phi (ball c r) n x ∂•μ ω - μ ω (ball c r)) =
        ivprop_S (μ ω (ball c r) - ∫ᵛ x, ivprop_phi (ball c r) n x ∂•μ ω) := by
      rw [← ivprop_S_neg, neg_sub]
    rw [e]
    refine h3.congr fun j ↦ ?_
    simp only [Function.comp]
    rw [ivmex_integral_sub hK (hsupp ω) (ivprop_continuous_phi _ _) (ivprop_continuous_phi _ _), add_comm n j]
  · refine ivprop_lp_S_le M hμ ((ivprop_continuous_phi _ _).sub (ivprop_continuous_phi _ _))
      (fun x ↦ sub_nonneg.2 (ivprop_phi_mono _ (Nat.le_add_right n j) x)) isOpen_thickening.measurableSet
      (fun x ↦ ivprop_phi_sub_le hn hδ x) hp hε

omit [NeZero d] in
theorem ivprop_eq_zero_of_S {X : Mat d} (h : ivprop_S X ≤ 0) : X = 0 := by
  ext i j
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, |X i j| := fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (le_antisymm h (ivprop_S_nonneg X)) i (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (X i j))).1 h2 j (Finset.mem_univ j)
  simpa using h3

/-- **`μ_ω(∂Q) = 0` almost surely** for a ball `Q`, given the moment bounds on the faces. -/
theorem ivprop_frontier_null (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {c : Vec d} {r : ℝ} (hr : 0 < r) {ε : ℝ → ℝ≥0∞}
    (hε0 : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hε : ∀ (ν : {v : ℝ // 0 < v}) (δ : ℝ), 0 < δ → ivprop_lp M.P.toMeasure 1
      (fun ω ↦ ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ)) ≤ ε δ) :
    ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (ball c r)) = 0 := by
  have hB : IsClosed (frontier (ball c r)) := isClosed_frontier
  have hne := ivprop_frontier_nonempty (c := c) hr
  have hmeas : Measurable fun ω ↦ ENNReal.ofReal (ivprop_S (μ ω (frontier (ball c r)))) :=
    (ivprop_continuous_S.measurable.comp (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (hμ.2.1 _ isClosed_frontier.measurableSet)))).ennreal_ofReal
  have h1 : ivprop_lp M.P.toMeasure 1 (fun ω ↦ ENNReal.ofReal (ivprop_S (μ ω (frontier (ball c r))))) = 0 := by
    refine le_antisymm ?_ bot_le
    have h2 : Tendsto (fun δ ↦ ENNReal.ofReal (d : ℝ) * ε δ) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hε0
        (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (d : ℝ) ≠ ⊤)
      rwa [mul_zero] at this
    refine ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_)
    have hδ : 0 < δ := hδ
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
    have hj (j : ℕ) : 1 / ((m + 1 + j : ℕ) : ℝ) ≤ δ := by
      have h1 : (1 : ℝ) ≤ δ * m := by rwa [div_le_iff₀ hδ, mul_comm] at hm
      have h2 : (m : ℝ) ≤ ((m + 1 + j : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1 + j)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    refine ivprop_lp_le_of_ae_tendsto (X := fun j ω ↦ ENNReal.ofReal (ivprop_S
      (∫ᵛ x, ivprop_psi (frontier (ball c r)) (m + 1 + j) x ∂•μ ω))) one_pos (fun j ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_) (fun j ↦ ?_)
    · exact ((ivprop_continuous_S.measurable.comp (ivprop_measurable_Z M hμ
        (ivprop_continuous_psi _ _))).ennreal_ofReal).aemeasurable
    · have h1 := ivprop_tendsto_integral_indicator (ν := μ ω)
        (G := fun m x ↦ ivprop_psi (frontier (ball c r)) m x) (fun m ↦ ivprop_continuous_psi _ m)
        (fun m x ↦ by
          rw [abs_of_nonneg (ivprop_psi_nonneg _ m x)]
          exact ivprop_psi_le_one _ m x)
        hB.measurableSet (ivprop_tendsto_psi hB hne)
      have h3 : Tendsto (fun j ↦ ∫ᵛ x, ivprop_psi (frontier (ball c r)) (m + 1 + j) x ∂•μ ω) atTop
          (𝓝 (μ ω (frontier (ball c r)))) :=
        h1.comp (tendsto_atTop_mono (fun j ↦ Nat.le_add_left j (m + 1)) tendsto_id)
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((ivprop_continuous_S.tendsto _).comp h3)
    · exact ivprop_lp_S_le M hμ (ivprop_continuous_psi _ _) (fun x ↦ ivprop_psi_nonneg _ _ x)
        (U := ivmeasA_nbhd c r δ) isOpen_thickening.measurableSet
        (fun x ↦ ivprop_psi_le_indicator hne (by omega) (hj j) x) le_rfl (fun ν ↦ hε ν δ hδ)
  have h3 : ∫⁻ ω, ENNReal.ofReal (ivprop_S (μ ω (frontier (ball c r)))) ∂M.P.toMeasure = 0 := by
    simpa [ivprop_lp] using h1
  filter_upwards [(lintegral_eq_zero_iff hmeas).1 h3] with ω hω
  exact ivprop_eq_zero_of_S (ENNReal.ofReal_eq_zero.1 hω)

end IntermittentField
