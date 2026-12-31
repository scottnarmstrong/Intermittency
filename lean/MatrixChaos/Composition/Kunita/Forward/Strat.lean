module

public import MatrixChaos.Composition.Kunita.Forward.Partition
public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.fieldStochSum
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Cocycle.Flow
import MatrixChaos.Composition.Driver.Neg
import MatrixChaos.Composition.Kunita.Forward.Adapted
import MatrixChaos.Composition.Kunita.Forward.OneStep
import MatrixChaos.Composition.Kunita.Forward.Sums
import MatrixChaos.Composition.Kunita.Strat.Displacement
import MatrixChaos.Composition.Kunita.Strat.StepField
import MatrixChaos.Composition.Kunita.Strat.Tendsto

/-! # The Stratonovich sums along the flow converge to `x - φ_{s,t}(x)`

Clause 3 of Proposition 3.3(i): the sums `fieldStochSum (1/2)` along `φ_{s,·}(x)` have the same limit as the
Itô sums of clause 2. The points `X_j = φ_{s,t_j}(x)` follow the Euler scheme up to `ρ_j` with
`E ‖ρ_j‖² ≤ C (δ + η²) δ` (the one-step estimate, at a point known at `t_j`, by freezing), where `δ` is the
mesh and `η` the oscillation of `√g` at scale `δ`, so `E ‖ρ_j‖² ≤ r_n² δ` with `r_n → 0`; the fourth moments
of the steps and the eighth moments of the positions are those of the displacement
(`sections/01-statements.tex:235`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **A modulus of continuity along scales tending to zero.** A continuous function on `[0, t]`
has a modulus of continuity `η n → 0` at the scales `δ n → 0`. -/
theorem exists_modulus_seq {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) {δ : ℕ → ℝ}
    (hδ0 : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ n, ∀ a ≤ t, ∀ b ≤ t, dist a b ≤ δ n → |f a - f b| ≤ η n := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hf.continuousOn
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0 : ℝ≥0) t)
    hf.continuousOn
  set S : ℕ → Set ℝ := fun n => {x | ∃ a ≤ t, ∃ b ≤ t, dist a b ≤ δ n ∧ x = |f a - f b|} with hS
  have hbdd : ∀ n, BddAbove (S n) := fun n => ⟨2 * B, by
    rintro _ ⟨a, ha, b, hb, -, rfl⟩
    have h1 := hB a ⟨zero_le, ha⟩
    have h2 := hB b ⟨zero_le, hb⟩
    simp only [Real.norm_eq_abs] at h1 h2
    linarith [abs_sub (f a) (f b)]⟩
  have hne : ∀ n, (S n).Nonempty := fun n => ⟨_, 0, zero_le, 0, zero_le, by simpa using hδ0 n, rfl⟩
  refine ⟨fun n => sSup (S n), fun n => ?_, ?_, fun n a ha b hb hab => ?_⟩
  · exact Real.sSup_nonneg (by rintro _ ⟨a, -, b, -, -, rfl⟩; exact abs_nonneg _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff_le.1 hu (ε / 2) (by positivity)
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.1 hδ) ρ hρ
    refine ⟨n₀, fun n hn => ?_⟩
    have hle : sSup (S n) ≤ ε / 2 := by
      refine csSup_le (hne n) ?_
      rintro _ ⟨a, ha, b, hb, hab, rfl⟩
      have := hρ' a ⟨zero_le, ha⟩ b ⟨zero_le, hb⟩ (hab.trans (by
        have := hn₀ n hn
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le))
      simpa [Real.dist_eq] using this
    have h0 : 0 ≤ sSup (S n) := Real.sSup_nonneg (by rintro _ ⟨a, -, b, -, -, rfl⟩; exact abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · exact le_csSup (hbdd n) ⟨a, ha, b, hb, hab, rfl⟩

/-- The eighth power of a sum in `ℝ≥0∞`: `(a + b)^8 ≤ 2^8 (a^8 + b^8)`. -/
theorem ennreal_add_pow_eight_le (a b : ℝ≥0∞) : (a + b) ^ 8 ≤ 2 ^ 8 * (a ^ 8 + b ^ 8) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ 8 ≤ (2 * b) ^ 8 := by gcongr; rw [two_mul]; exact add_le_add h le_rfl
      _ = 2 ^ 8 * b ^ 8 := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (a + b) ^ 8 ≤ (2 * a) ^ 8 := by gcongr; rw [two_mul]; exact add_le_add le_rfl h
      _ = 2 ^ 8 * a ^ 8 := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_self_add

/-- **Clause 3 of Proposition 3.3(i).** The Stratonovich sums along the flow converge to `x - φ_{s,t}(x)`. -/
theorem compFlow_tendstoInMeasure_fieldStochSum_half (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoInMeasure P (fun n ω => fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
      (fun u ω => φ s u ω x) s t (2 ^ n) ω) atTop (fun ω => x - φ s t ω x) := by
  have hdrv : IsFlowDriver P (compSigma P W s) s t W := by
    simpa only [neg_neg] using (hW.isFlowDriver_forward hd hQ s t).neg
  have hκ : Continuous fun u => Real.sqrt (g u) := Real.continuous_sqrt.comp hg
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hκ.continuousOn
  obtain ⟨C₁, hC₁, hstep⟩ := compFlow_exists_step_sq_le hd hQ hW hg hφ t
  obtain ⟨K₄, hK₄, hdisp4⟩ := compFlow_exists_lintegral_displacement_le hd hQ hW hg hφ t (m := 2)
    (by norm_num)
  obtain ⟨K₈, hK₈, hdisp8⟩ := compFlow_exists_lintegral_displacement_le hd hQ hW hg hφ t (m := 4)
    (by norm_num)
  set L : ℝ := ((t - s : ℝ≥0) : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  set δ : ℕ → ℝ := fun n => L / 2 ^ n with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul L
    simpa [hδ, div_eq_mul_inv, inv_pow] using this
  obtain ⟨η, hη0, hηlim, hηosc⟩ := exists_modulus_seq hκ t hδ0 hδlim
  set r : ℕ → ℝ := fun n => Real.sqrt (C₁ * (δ n + η n ^ 2)) with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.sqrt_nonneg _
  have hrsq : ∀ n, r n ^ 2 = C₁ * (δ n + η n ^ 2) := fun n => Real.sq_sqrt (by
    have := hδ0 n
    positivity)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => C₁ * (δ n + η n ^ 2)) atTop (𝓝 (C₁ * (0 + 0 ^ 2))) :=
      (hδlim.add (hηlim.pow 2)).const_mul C₁
    have := h0.sqrt
    simpa [hr] using this
  -- the cocycle
  have hcoc := hφ.ae_comp hd hQ hW hg
  -- the grid steps
  have hgrid : ∀ n j, j < 2 ^ n → s ≤ kunitaGrid s t (2 ^ n) j ∧
      kunitaGrid s t (2 ^ n) j ≤ kunitaGrid s t (2 ^ n) (j + 1) ∧
      kunitaGrid s t (2 ^ n) (j + 1) ≤ t := fun n j hj =>
    ⟨le_kunitaGrid j, kunitaGrid_mono j.le_succ, kunitaGrid_le hst (Nat.succ_le_of_lt hj)⟩
  have hstepδ : ∀ n j, ((kunitaGrid s t (2 ^ n) (j + 1) - kunitaGrid s t (2 ^ n) j : ℝ≥0) : ℝ) =
      δ n := fun n j => by
    rw [kunitaPartition_grid_succ_sub]
    simp [hδ, hL]
  -- the step at the grid points
  have hfreeze : ∀ n j, j < 2 ^ n → ∀ (c : ℝ) (m : ℕ) (w : ℝ≥0∞),
      (∀ y, ∫⁻ ω, ‖φ (kunitaGrid s t (2 ^ n) j) (kunitaGrid s t (2 ^ n) (j + 1)) ω y - y +
        c • (W (kunitaGrid s t (2 ^ n) (j + 1)) ω y - W (kunitaGrid s t (2 ^ n) j) ω y)‖ₑ ^ m ∂P
        ≤ w) →
      ∫⁻ ω, ‖φ s (kunitaGrid s t (2 ^ n) (j + 1)) ω x - φ s (kunitaGrid s t (2 ^ n) j) ω x +
        c • (W (kunitaGrid s t (2 ^ n) (j + 1)) ω (φ s (kunitaGrid s t (2 ^ n) j) ω x) -
          W (kunitaGrid s t (2 ^ n) j) ω (φ s (kunitaGrid s t (2 ^ n) j) ω x))‖ₑ ^ m ∂P ≤ w :=
    fun n j hj c m w hw => by
    obtain ⟨h1, h2, h3⟩ := hgrid n j hj
    refine le_of_eq_of_le (lintegral_congr_ae ?_)
      (compFlow_lintegral_step_pow_le hd hQ hW hφ h2 c hw
        (Y := fun ω => φ s (kunitaGrid s t (2 ^ n) j) ω x)
        (compFlow_measurable_compSigma hd hQ hW hφ h1 x))
    filter_upwards [hcoc] with ω hω
    rw [hω s _ _ h1 h2]
    rfl
  have hhalf := compFlow_tendstoInMeasure_fieldStochSum hd hQ hW hg hφ hst x
  refine hdrv.tendstoInMeasure_fieldStochSum_of_zero hd le_rfl hst le_rfl (θ := 1 / 2)
    (B := B) (K := K₄) (M := 2 ^ 8 * (‖x‖ ^ 8 + K₈ * L ^ 4)) (c := fun u => Real.sqrt (g u))
    (fun u hu => by simpa using hB u ⟨zero_le, hu.2⟩) hK₄ (by positivity) hr0 hrlim
    (X := fun _ u ω => φ s u ω x) (fun n u hu => compFlow_measurable_compSigma hd hQ hW hφ hu.1 x)
    (fun n j hj => ?_) (fun n j hj => ?_) (fun n j hj => ?_) hhalf
  · obtain ⟨h1, h2, h3⟩ := hgrid n j hj
    have := hfreeze n j hj (Real.sqrt (g (kunitaGrid s t (2 ^ n) j))) 2 _ fun y =>
      hstep h2 h3 (η := η n) (by rw [hstepδ]; exact hηosc n) y
    simpa only [hstepδ, hrsq, hδ, hL, mul_assoc] using this
  · obtain ⟨h1, h2, h3⟩ := hgrid n j hj
    have := hfreeze n j hj 0 4 (ENNReal.ofReal (K₄ * δ n ^ 2)) fun y => by
      have h := hdisp4 h2 h3 y
      rw [hstepδ] at h
      simpa using h
    simpa only [zero_smul, add_zero, hδ, hL] using this
  · have hj' : j ≤ 2 ^ n := hj
    have hu : kunitaGrid s t (2 ^ n) j ≤ t := kunitaGrid_le hst hj'
    have hd8 := hdisp8 (le_kunitaGrid j) hu x
    have hle : (((kunitaGrid s t (2 ^ n) j - s : ℝ≥0)) : ℝ) ≤ L := by
      rw [hL]
      exact_mod_cast tsub_le_tsub_right hu s
    have hmeas : Measurable fun ω => ‖φ s (kunitaGrid s t (2 ^ n) j) ω x - x‖ₑ ^ 8 :=
      (((hφ.measurable _ _ x).sub_const x).enorm).pow_const 8
    have hpt : ∀ ω, ‖φ s (kunitaGrid s t (2 ^ n) j) ω x‖ₑ ^ 8 ≤
        2 ^ 8 * (‖x‖ₑ ^ 8 + ‖φ s (kunitaGrid s t (2 ^ n) j) ω x - x‖ₑ ^ 8) := fun ω => by
      refine le_trans (pow_le_pow_left' (le_of_eq_of_le (by rw [add_sub_cancel])
        (enorm_add_le x (φ s (kunitaGrid s t (2 ^ n) j) ω x - x))) 8)
        (ennreal_add_pow_eight_le _ _)
    calc ∫⁻ ω, ‖φ s (kunitaGrid s t (2 ^ n) j) ω x‖ₑ ^ 8 ∂P
        ≤ ∫⁻ ω, 2 ^ 8 * (‖x‖ₑ ^ 8 + ‖φ s (kunitaGrid s t (2 ^ n) j) ω x - x‖ₑ ^ 8) ∂P :=
          lintegral_mono hpt
      _ = 2 ^ 8 * (‖x‖ₑ ^ 8 + ∫⁻ ω, ‖φ s (kunitaGrid s t (2 ^ n) j) ω x - x‖ₑ ^ 8 ∂P) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ ≤ 2 ^ 8 * (‖x‖ₑ ^ 8 + ENNReal.ofReal (K₈ * L ^ 4)) := by
          gcongr
          exact hd8.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal (2 ^ 8 * (‖x‖ ^ 8 + K₈ * L ^ 4)) := by
          symm
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ 8), ENNReal.ofReal_add
            (by positivity) (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          simp

end MatrixChaos
