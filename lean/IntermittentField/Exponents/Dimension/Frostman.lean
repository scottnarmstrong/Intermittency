module

public import IntermittentField.Exponents.Dimension.Kernel
import AnomalousScaling.Root.Near.Radius
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Mass distribution: finite `α`-energy gives Hausdorff dimension at least `α`

The last paragraph of the proof of Theorem 3.4(f) (`sections/08-exponents.tex:316-318`): if the
potential `Π_α(x) = ∫ |x - y|^{-α} dτ(y)` is `≤ M` on a set `F` of positive `τ`-measure, then
`τ(B) ≤ C (diam B)^α` for sets `B` meeting `F`, hence `τ|_F ≤ C μH[α]` and `dimH F ≥ α`. Finite energy also gives no atoms and the monotonicity
in `α` used for the dimension from all `α < δ`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open scoped ENNReal NNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

/-- The potential `Π_α(x) = ∫ |x - y|^{-α} dτ(y)`. -/
@[expose] noncomputable def potential (τ : Measure (Vec d)) (α : ℝ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂τ

theorem measurable_kernel (α : ℝ) :
    Measurable fun p : Vec d × Vec d => ENNReal.ofReal (Book.Ch02.vecNorm (p.1 - p.2)) ^ (-α) := by
  exact (ENNReal.measurable_ofReal.comp (AnomalousScaling.Root.rootNear_continuous_vecNorm.comp
    (continuous_fst.sub continuous_snd)).measurable).pow_const _

theorem measurable_potential (τ : Measure (Vec d)) [SFinite τ] (α : ℝ) :
    Measurable (potential τ α) :=
  (measurable_kernel α).lintegral_prod_right'

/-- A ball in the sup norm has mass at most `M (L r)^α` when the potential at its centre is
at most `M`. -/
theorem measure_closedBall_le (τ : Measure (Vec d)) {α : ℝ} (hα : 0 < α) {x : Vec d}
    {M : ℝ≥0∞} (hM : potential τ α x ≤ M) (hMt : M ≠ ⊤) (r : ℝ) :
    τ (Metric.closedBall x r) ≤ M * ENNReal.ofReal (Real.sqrt d + 1) ^ α * ENNReal.ofReal r ^ α := by
  set L : ℝ := Real.sqrt d + 1 with hL
  have hL0 : 0 < L := by positivity
  set u : ℝ≥0∞ := ENNReal.ofReal (L * r) ^ α with hu
  have hpt : ∀ y, (Metric.closedBall x r).indicator (fun _ => u⁻¹) y ≤
      ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) := fun y => by
    by_cases hy : y ∈ Metric.closedBall x r
    · rw [Set.indicator_of_mem hy, ENNReal.rpow_neg]
      refine ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hα.le)
      calc Book.Ch02.vecNorm (x - y) ≤ Real.sqrt d * ‖x - y‖ := vecNorm_le_sqrt_mul_norm _
        _ ≤ L * r := by
          rw [← dist_eq_norm]
          have : dist x y ≤ r := by rw [dist_comm]; exact hy
          exact mul_le_mul (by linarith) this dist_nonneg hL0.le
    · simp [Set.indicator_of_notMem hy]
  have h1 : u⁻¹ * τ (Metric.closedBall x r) ≤ M :=
    calc u⁻¹ * τ (Metric.closedBall x r) = ∫⁻ y, (Metric.closedBall x r).indicator (fun _ => u⁻¹) y ∂τ :=
          (lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _).symm
      _ ≤ potential τ α x := lintegral_mono hpt
      _ ≤ M := hM
  by_cases hu0 : u = 0
  · rw [hu0, ENNReal.inv_zero] at h1
    have : τ (Metric.closedBall x r) = 0 := by
      by_contra h; rw [ENNReal.top_mul h] at h1; exact hMt (top_le_iff.1 h1)
    rw [this]; exact zero_le
  have hutop : u ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα.le ENNReal.ofReal_ne_top
  calc τ (Metric.closedBall x r) = u⁻¹ * τ (Metric.closedBall x r) * u := by
        rw [mul_comm u⁻¹, mul_assoc, ENNReal.inv_mul_cancel hu0 hutop, mul_one]
    _ ≤ M * u := by gcongr
    _ = M * ENNReal.ofReal L ^ α * ENNReal.ofReal r ^ α := by
        rw [hu, ENNReal.ofReal_mul hL0.le, ENNReal.mul_rpow_of_nonneg _ _ hα.le, mul_assoc]

/-- **Mass distribution principle**: if `∬ |x - y|^{-α} dτ dτ < ∞`, every Borel set of positive
`τ`-measure has Hausdorff dimension at least `α`. -/
theorem le_dimH_of_energy_lt_top (τ : Measure (Vec d)) [IsFiniteMeasure τ] {α : ℝ} (hα : 0 < α)
    (hE : ∫⁻ x, potential τ α x ∂τ ≠ ⊤) {E : Set (Vec d)} (hEm : MeasurableSet E) (hτE : 0 < τ E) :
    ENNReal.ofReal α ≤ dimH E := by
  have hae : ∀ᵐ x ∂τ, potential τ α x < ⊤ := ae_lt_top (measurable_potential τ α) hE
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < τ (E ∩ {x | potential τ α x ≤ m + 1}) := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ m : ℕ, τ (E ∩ {x | potential τ α x ≤ m + 1}) = 0 := fun m =>
      nonpos_iff_eq_zero.1 (hcon m)
    have : τ E = 0 := by
      refine measure_mono_null (t := (⋃ m : ℕ, E ∩ {x | potential τ α x ≤ m + 1}) ∪
        {x | ¬ potential τ α x < ⊤}) (fun x hx => ?_) (measure_union_null
          (measure_iUnion_null h0) (ae_iff.1 hae))
      by_cases hx' : potential τ α x < ⊤
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx'.ne
        exact Or.inl (Set.mem_iUnion.2 ⟨n, hx, by
          show potential τ α x ≤ n + 1
          exact hn.le.trans le_self_add⟩)
      · exact Or.inr hx'
    exact hτE.ne' this
  set F : Set (Vec d) := E ∩ {x | potential τ α x ≤ m + 1} with hF
  have hFm : MeasurableSet F :=
    hEm.inter (measurable_potential τ α measurableSet_Iic)
  set C : ℝ≥0∞ := ((m : ℝ≥0∞) + 1) * ENNReal.ofReal (Real.sqrt d + 1) ^ α with hC
  have hC0 : C ≠ 0 := by
    refine mul_ne_zero (by simp) ?_
    exact (ENNReal.rpow_pos (by simp; positivity) ENNReal.ofReal_ne_top).ne'
  have hCt : C ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg hα.le ENNReal.ofReal_ne_top)
  have hbound : ∀ s : Set (Vec d), Metric.ediam s ≤ 1 →
      (C⁻¹ • τ.restrict F) s ≤ Metric.ediam s ^ α := by
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hFm]
    rcases (s ∩ F).eq_empty_or_nonempty with h | ⟨x, hxs, hxF⟩
    · rw [h]; simp
    have hne : Metric.ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    set r : ℝ := (Metric.ediam s).toReal with hr
    have hsub : s ∩ F ⊆ Metric.closedBall x r := fun y hy => by
      rw [Metric.mem_closedBall, dist_comm, dist_edist]
      exact ENNReal.toReal_mono hne (Metric.edist_le_ediam_of_mem hxs hy.1)
    have hxM : potential τ α x ≤ (m : ℝ≥0∞) + 1 := hxF.2
    have := (measure_mono hsub).trans (measure_closedBall_le τ hα hxM (by simp) r)
    calc C⁻¹ * τ (s ∩ F) ≤ C⁻¹ * (C * Metric.ediam s ^ α) := by
          gcongr
          refine this.trans (le_of_eq ?_)
          rw [hC, ← ENNReal.ofReal_toReal hne, ← hr, mul_assoc]
      _ = Metric.ediam s ^ α := by rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, one_mul]
  have hle : C⁻¹ • τ.restrict F ≤ μH[α] :=
    Measure.le_mkMetric (fun r => r ^ α) _ 1 one_pos hbound
  have hFpos : μH[α] F ≠ 0 := by
    intro h0
    have := (hle F).trans_eq h0
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hFm, Set.inter_self] at this
    have h2 : C⁻¹ * τ F = 0 := le_antisymm this zero_le
    rcases mul_eq_zero.1 h2 with h | h
    · exact (ENNReal.inv_ne_zero.2 hCt) h
    · exact hm.ne' h
  have hEpos : μH[((α.toNNReal : ℝ≥0) : ℝ)] E ≠ 0 := by
    rw [Real.coe_toNNReal _ hα.le]
    exact fun h => hFpos (le_antisymm ((measure_mono (Set.inter_subset_left)).trans_eq h) zero_le)
  exact le_dimH_of_hausdorffMeasure_ne_zero hEpos

/-- The energy of `τ` at exponent `α`. -/
noncomputable abbrev energy (τ : Measure (Vec d)) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂τ ∂τ

/-- A measure of finite energy has no atoms. -/
theorem measure_singleton_eq_zero_of_energy_lt_top (τ : Measure (Vec d)) [SFinite τ] {α : ℝ}
    (hα : 0 < α) (h : energy τ α < ⊤) (x₀ : Vec d) : τ {x₀} = 0 := by
  by_contra hne
  have hg : ∀ x y : Vec d, ({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞)) x *
      ({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞)) y ≤
      ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) := fun x y => by
    by_cases hx : x = x₀
    · by_cases hy : y = x₀
      · subst hx; subst hy
        have h0 : Book.Ch02.vecNorm (0 : Vec d) = 0 := by simp [Book.Ch02.vecNorm]
        simp [h0, ENNReal.zero_rpow_of_neg (by linarith : -α < 0)]
      · simp [Set.indicator_of_notMem (show y ∉ ({x₀} : Set (Vec d)) from hy)]
    · simp [Set.indicator_of_notMem (show x ∉ ({x₀} : Set (Vec d)) from hx)]
  have hm : Measurable (({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_singleton _)
  have : (∫⁻ x, ({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂τ) *
      (∫⁻ y, ({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂τ) ≤ energy τ α := by
    calc _ = ∫⁻ x, ∫⁻ y, ({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞)) x *
          ({x₀} : Set (Vec d)).indicator (fun _ => (⊤ : ℝ≥0∞)) y ∂τ ∂τ := by
          rw [← lintegral_mul_const _ hm]
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ hm]
      _ ≤ _ := lintegral_mono fun x => lintegral_mono fun y => hg x y
  rw [lintegral_indicator_const (measurableSet_singleton _)] at this
  simp [hne] at this
  exact h.ne this

/-- `|x - y|^{-α} ≤ 1 + |x - y|^{-α'}` for `α ≤ α'`. -/
theorem kernel_le_one_add {α α' : ℝ} (hα : 0 < α) (hαα' : α ≤ α') (x y : Vec d) :
    ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ≤
      1 + ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α') := by
  set u := ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) with hu
  by_cases h1 : u ≤ 1
  · exact le_trans (ENNReal.rpow_le_rpow_of_exponent_ge h1 (by linarith)) le_add_self |>.trans' le_rfl
  · push Not at h1
    refine le_trans ?_ le_self_add
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_le_one.2 (ENNReal.one_le_rpow h1.le hα)

/-- Energies increase with `α`, up to the total mass squared. -/
theorem energy_le_add (τ : Measure (Vec d)) [SFinite τ] {α α' : ℝ} (hα : 0 < α) (hαα' : α ≤ α') :
    energy τ α ≤ τ Set.univ ^ 2 + energy τ α' := by
  calc energy τ α ≤ ∫⁻ x, ∫⁻ y, (1 + ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α')) ∂τ ∂τ :=
        lintegral_mono fun x => lintegral_mono fun y => kernel_le_one_add hα hαα' x y
    _ = τ Set.univ ^ 2 + energy τ α' := by
        have hk : ∀ x : Vec d, ∫⁻ y, (1 + ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α')) ∂τ =
            τ Set.univ + potential τ α' x := fun x => by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
          rfl
        simp_rw [hk]
        rw [lintegral_add_left measurable_const, lintegral_const, sq]
        rfl

/-- Finite energy for all `α < δ` gives dimension at least `δ`. -/
theorem ofReal_le_dimH_of_energy_lt_top (τ : Measure (Vec d)) [IsFiniteMeasure τ] {δ : ℝ}
    (h : ∀ α : ℝ, 0 < α → α < δ → energy τ α < ⊤) {E : Set (Vec d)} (hE : MeasurableSet E)
    (hτE : 0 < τ E) : ENNReal.ofReal δ ≤ dimH E := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hr : 0 < r := ENNReal.ofReal_pos.1 (pos_of_gt h1 |>.trans_le le_rfl)
  have hrδ : r < δ := ((ENNReal.ofReal_lt_ofReal_iff'.1 h2).1)
  exact h1.not_ge (le_dimH_of_energy_lt_top τ hr (h r hr hrδ).ne hE hτE)

end IntermittentField.Dimension
