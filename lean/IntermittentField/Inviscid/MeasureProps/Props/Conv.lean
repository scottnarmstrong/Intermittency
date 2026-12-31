module

public import IntermittentField.Inviscid.MeasureProps.Props.Mu
import IntermittentField.Inviscid.Measure.Assembly.Polar
import IntermittentField.Inviscid.Limit.Dict

/-!
# The second convergence of (e.A.measure) for balls (Theorem 3.1(d))

For `Q = B(c, r) ⊆ D̄`, `p ≥ 1` and `‖τ^ν(N_δ(∂Q))‖_{L^p} ≤ ε(δ) → 0` (uniformly in `ν`),
`(ν/σ̄) ∫_Q JᵗJ → μ(Q)` in `L^p(ℙ)` (`ivprop_ball_lp`). The proof compares both sides with the cutoff
`φ_n` of `1_Q`: the viscous error is `≤ d τ^ν(N_δ(∂Q))` pathwise (`ivprop_first_le`), the error on the
`μ` side is `ivprop_lp_last`, and the middle term is the defining convergence.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem ivprop_measurable_AQ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) {c : Vec d} {r : ℝ}
    (hQ : ball c r ⊆ closure (cube (0 : Vec d) 0)) : Measurable (ivprop_AQ M ν (ball c r)) :=
  Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
    refine measurable_of_tendsto_metrizable (f := fun m ω ↦ ivmeasC_A M ν ω (ivprop_phi (ball c r) m) a b)
      (fun m ↦ (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
        (ivmex_measurable_A M ν (ivprop_continuous_phi _ m)))) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    exact ((continuous_apply b).tendsto _).comp (((continuous_apply a).tendsto _).comp
      (ivprop_tendsto_A_ball M ν ω hQ))

/-- **The viscous error of the cutoff**, pathwise: `|A^ν(Q) - A^ν(φ_n)| ≤ d τ^ν(N_δ(∂Q))`. -/
theorem ivprop_first_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) {c : Vec d}
    {r δ : ℝ} {n : ℕ} (hn : 0 < n) (hδ : 1 / (n : ℝ) ≤ δ) (hQ : ball c r ⊆ closure (cube (0 : Vec d) 0)) :
    ENNReal.ofReal (ivprop_S (ivprop_AQ M ν (ball c r) ω - ivmeasC_A M ν ω (ivprop_phi (ball c r) n))) ≤
      ENNReal.ofReal d * ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ) := by
  have h := ((ENNReal.continuous_ofReal.tendsto _).comp ((ivprop_continuous_S.tendsto _).comp
    ((ivprop_tendsto_A_ball M ν ω hQ).sub_const (ivmeasC_A M ν ω (ivprop_phi (ball c r) n)))))
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  simp only [Function.comp]
  have hc : Continuous fun x ↦ ivprop_phi (ball c r) m x - ivprop_phi (ball c r) n x :=
    (ivprop_continuous_phi _ _).sub (ivprop_continuous_phi _ _)
  have hpsd := ivprop_A_posSemidef M ν ω hc fun x ↦ sub_nonneg.2 (ivprop_phi_mono _ hm x)
  rw [← ivmex_A_sub M ν ω (ivprop_continuous_phi _ _) (ivprop_continuous_phi _ _)]
  calc ENNReal.ofReal (ivprop_S _) ≤ ENNReal.ofReal (d * (ivmeasC_A M ν ω _).trace) :=
        ENNReal.ofReal_le_ofReal (ivprop_S_le_trace hpsd)
    _ = ENNReal.ofReal d * ENNReal.ofReal (ivmeasC_A M ν ω _).trace :=
        ENNReal.ofReal_mul (Nat.cast_nonneg _)
    _ ≤ _ := by
        gcongr
        exact ivprop_trace_le M ν ω hc (fun x ↦ sub_nonneg.2 (ivprop_phi_mono _ hm x))
          isOpen_thickening.measurableSet (fun x ↦ ivprop_phi_sub_le hn hδ x)

omit [NeZero d] in
theorem ivprop_S_triangle3 (A B C D : Mat d) :
    ivprop_S (A - D) ≤ ivprop_S (A - B) + ivprop_S (B - C) + ivprop_S (C - D) := by
  have h1 := ivprop_S_sub_le (A - D) (A - B)
  have h2 := ivprop_S_sub_le (B - D) (B - C)
  rw [sub_sub_sub_cancel_left] at h1 h2
  linarith

omit [NeZero d] in
/-- The `L^p` triangle inequality for `ivprop_S` through two intermediate matrices. -/
theorem ivprop_lp_S_triangle3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {f g h k : Ω → Mat d}
    (hfg : AEMeasurable (fun ω ↦ ENNReal.ofReal (ivprop_S (f ω - g ω))) P)
    (hgh : AEMeasurable (fun ω ↦ ENNReal.ofReal (ivprop_S (g ω - h ω))) P)
    (hhk : AEMeasurable (fun ω ↦ ENNReal.ofReal (ivprop_S (h ω - k ω))) P) :
    ivprop_lp P p (fun ω ↦ ENNReal.ofReal (ivprop_S (f ω - k ω))) ≤
      (ivprop_lp P p (fun ω ↦ ENNReal.ofReal (ivprop_S (f ω - g ω))) +
        ivprop_lp P p (fun ω ↦ ENNReal.ofReal (ivprop_S (g ω - h ω)))) +
        ivprop_lp P p (fun ω ↦ ENNReal.ofReal (ivprop_S (h ω - k ω))) :=
  calc _ ≤ ivprop_lp P p (fun ω ↦ (ENNReal.ofReal (ivprop_S (f ω - g ω)) +
        ENNReal.ofReal (ivprop_S (g ω - h ω))) + ENNReal.ofReal (ivprop_S (h ω - k ω))) :=
        ivprop_lp_mono (by linarith) (Eventually.of_forall fun ω ↦ by
          rw [← ENNReal.ofReal_add (ivprop_S_nonneg _) (ivprop_S_nonneg _),
            ← ENNReal.ofReal_add (add_nonneg (ivprop_S_nonneg _) (ivprop_S_nonneg _)) (ivprop_S_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (ivprop_S_triangle3 _ _ _ _))
    _ ≤ _ := (ivprop_lp_add_le hp (hfg.add hgh) hhk).trans
        (by gcongr; exact ivprop_lp_add_le hp hfg hgh)

/-- **The second convergence of (e.A.measure) for a ball, in `L^p` (`p ≥ 1`)**. -/
theorem ivprop_ball_lp (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) {c : Vec d} {r : ℝ} (hQ : ball c r ⊆ closure (cube (0 : Vec d) 0))
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ → ℝ≥0∞} (hε0 : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (hε : ∀ (ν : {v : ℝ // 0 < v}) (δ : ℝ), 0 < δ → ivprop_lp M.P.toMeasure p
      (fun ω ↦ ivmeasA_tau M ν ω (ivmeasA_nbhd c r δ)) ≤ ε δ) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ivprop_lp M.P.toMeasure p (fun ω ↦
      ENNReal.ofReal (ivprop_S (ivprop_AQ M ν (ball c r) ω - μ ω (ball c r)))))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have := ivlim_neBot
  have hp0 : 0 < p := by linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hK : Tendsto (fun δ ↦ ENNReal.ofReal (d : ℝ) * ε δ) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hε0
      (Or.inr ENNReal.ofReal_ne_top : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (d : ℝ) ≠ ⊤)
    rwa [mul_zero] at this
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδK, hδ⟩ := ((((tendsto_order.1 (hK.add hK)).2 (η / 2)
    (by simpa using hη2)).and self_mem_nhdsWithin).exists)
  have hδ : 0 < δ := hδ
  set n : ℕ := ⌈1 / δ⌉₊ + 1 with hndef
  have hn : 0 < n := Nat.succ_pos _
  have hδn : 1 / (n : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hδ] at h1
    linarith
  -- the middle term tends to zero in `L^p`
  have hmid : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ivprop_lp M.P.toMeasure p (fun ω ↦
      ENNReal.ofReal (ivprop_S (ivmeasC_A M ν ω (ivprop_phi (ball c r) n) -
        ∫ᵛ x, ivprop_phi (ball c r) n x ∂•μ ω)))) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp
      (ivprop_conv M hμ (ivprop_continuous_phi (ball c r) n) hp0)
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  filter_upwards [(tendsto_order.1 hmid).2 (η / 2) hη2] with ν hν
  have hZ := ivprop_measurable_Z M hμ (ivprop_continuous_phi (ball c r) n)
  have hAn := ivmex_measurable_A M ν (ivprop_continuous_phi (ball c r) n)
  have hAQ := ivprop_measurable_AQ M ν hQ
  have hμQ : Measurable fun ω ↦ μ ω (ball c r) := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hμ.2.1 _ measurableSet_ball))
  have hS (f g : (ℤ → ShellField d) → Mat d) (hf : Measurable f) (hg : Measurable g) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (ivprop_S (f ω - g ω))) M.P.toMeasure :=
    ((ivprop_continuous_S.measurable.comp (hf.sub hg)).ennreal_ofReal).aemeasurable
  have h1 : ivprop_lp M.P.toMeasure p (fun ω ↦ ENNReal.ofReal
      (ivprop_S (ivprop_AQ M ν (ball c r) ω - ivmeasC_A M ν ω (ivprop_phi (ball c r) n)))) ≤
      ENNReal.ofReal d * ε δ := by
    refine (ivprop_lp_mono hp0 (Eventually.of_forall fun ω ↦
      ivprop_first_le M ν ω hn hδn hQ)).trans ?_
    rw [ivprop_lp_const_mul hp0 ENNReal.ofReal_ne_top]
    gcongr
    exact hε ν δ hδ
  have h3 := ivprop_lp_last M hμ (c := c) (r := r) hn hδn hp (ε := ε δ) (fun ν ↦ hε ν δ hδ)
  calc _ ≤ _ := ivprop_lp_S_triangle3 hp (hS _ _ hAQ hAn) (hS _ _ hAn hZ) (hS _ _ hZ hμQ)
    _ ≤ (ENNReal.ofReal d * ε δ + η / 2) + ENNReal.ofReal d * ε δ := by gcongr
    _ = (ENNReal.ofReal d * ε δ + ENNReal.ofReal d * ε δ) + η / 2 := by ring
    _ ≤ η / 2 + η / 2 := by gcongr
    _ = η := ENNReal.add_halves η

end IntermittentField
