module

public import SpontaneousStochasticity.Markov.CompactUniform
public import SpontaneousStochasticity.Limitexits.Decay
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.SelectionGrid.Scales
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The uniform decay of the selected transitions at distant starts -/

public section

namespace SpontaneousStochasticity.Markov

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

private theorem markov_integral_on_position_bound {d : ℕ} (L : PathLaw d) (t : ℝ≥0)
    (Q : Set (Vec d)) (hQ : MeasurableSet Q) (f : Vec d →ᵇ ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hf : ∀ y ∉ Q, ‖f y‖ ≤ a) :
    ‖∫ w, f (w t) ∂L.toMeasure‖ ≤ a + ‖f‖ * (L.toMeasure {w | w t ∈ Q}).toReal := by
  let S := (ContinuousPath.eval t) ⁻¹' Q
  let g (w : ContinuousPath (Vec d)) := f (w t)
  have hS : MeasurableSet S := hQ.preimage (ContinuousPath.continuous_eval t).measurable
  have hg : Integrable g L.toMeasure := Integrable.of_bound
    (f.continuous.comp (ContinuousPath.continuous_eval t)).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun w => f.norm_coe_le_norm (w t))
  have h₁ : ‖∫ w in S, g w ∂L.toMeasure‖ ≤ ‖f‖ * (L.toMeasure S).toReal := by
    have h := norm_integral_le_of_norm_le_const (μ := L.toMeasure.restrict S)
      (ae_of_all _ fun w => f.norm_coe_le_norm (w t))
    simpa only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
  have h₂ : ‖∫ w in Sᶜ, g w ∂L.toMeasure‖ ≤ a := by
    have h := norm_integral_le_of_norm_le_const (μ := L.toMeasure.restrict Sᶜ)
      ((ae_restrict_mem hS.compl).mono fun w hw => hf (w t) hw)
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    refine h.trans ?_
    have hprob : (L.toMeasure Sᶜ).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) (prob_le_one (μ := L.toMeasure))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprob ha
  change ‖∫ w, g w ∂L.toMeasure‖ ≤ a + ‖f‖ * (L.toMeasure S).toReal
  rw [← integral_add_compl hS hg, add_comm a]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem markov_position_zero {d : ℕ} (L : Vec d → PathLaw d) (x : Vec d)
    (hstart : (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1)
    (f : Vec d → ℝ) :
    (∫ w, f (w 0) ∂(L x).toMeasure) = f x := by
  apply integral_eq_const
  have h : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  filter_upwards [(mem_ae_iff_prob_eq_one h).mpr hstart] with w hw
  change w 0 = x at hw
  rw [hw]

/-- The annular transition bound from sections/08-limit.tex:111–115. -/
theorem limitDecay_of_grid
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaEx k A) (neg : Bool)
    (L : Vec d → PathLaw d) (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L) :
    ∃ m₃ : ℕ+, ∀ (m : {m : ℤ // m ≠ 0}), (m₃.val : ℤ) ≤ m.1 →
      ∀ (M : ℤ), M ≤ m.1 → ∀ f : Vec d →ᵇ ℝ,
        tsupport f ⊆ openCube 0 ((3 : ℝ) ^ M) →
        ∀ x : Vec d, (3 : ℝ) ^ (m.1 + 1) / 2 ≤ ‖x‖ → ‖x‖ < (3 : ℝ) ^ (m.1 + 2) / 2 →
        ∀ T t : ℝ≥0, t ≤ T →
          |∫ w, f (w t) ∂(L x).toMeasure| ≤ ‖f‖ * Real.exp (tightnessDiscount gamma
              (limitGridInnerScale m.1 (k m)) * (T : ℝ) - c * (3 : ℝ) ^ (k m)) := by
  obtain ⟨m₃, harrival⟩ :=
    Limitexits.measure_arrival_le_of_grid_exit hd hg P c hc hc1 A hA k hk j hj neg L hL
  refine ⟨m₃, ?_⟩
  intro m hm M hM f hf x hx₁ hx₂ T t htT
  let Q : Set (Vec d) := openCube 0 ((3 : ℝ) ^ M)
  have hQ : MeasurableSet Q := (Viscous.viscousCube_domain _ _).isOpen.measurableSet
  have hzero (y : Vec d) (hy : y ∉ Q) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hf h))
  by_cases ht : 0 < t
  · have h := markov_integral_on_position_bound (L x) t Q hQ f 0 le_rfl
      (fun y hy => by rw [hzero y hy, norm_zero])
    rw [zero_add] at h
    rw [← Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (harrival m hm M hM x hx₁ hx₂ T t ht htT)).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  · have ht₀ := le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t)
    rw [ht₀, markov_position_zero L x (selectedPathLaw_starts hd hg hL x)]
    have hx : x ∉ Q := by
      rw [show Q = openCube 0 ((3 : ℝ) ^ M) from rfl,
        Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
      exact not_lt_of_ge ((div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)).trans hx₁)
    rw [hzero x hx, abs_zero]
    positivity

private theorem markov_exists_cube_of_isCompact {d : ℕ} {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ M : ℤ, K ⊆ openCube 0 ((3 : ℝ) ^ M) := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
    |>.eventually_gt_atTop (2 * r)).exists
  refine ⟨M, ?_⟩
  intro y hy
  rw [zpow_natCast, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
  exact (hr y hy).trans_lt (by linarith only [hM])

/-- Uniform vanishing of the selected transitions at infinity on bounded time
intervals. The proof estimates a C₀ test directly by its small values outside a cube. -/
theorem selected_uniform_decay
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaEx k A) (neg : Bool)
    (L : Vec d → PathLaw d) (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L)
    (f : C₀(Vec d, ℝ)) (T : ℝ≥0) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ x in cocompact (Vec d), ∀ t : ℝ≥0, t ≤ T →
      ‖∫ w, f (w t) ∂(L x).toMeasure‖ < eps := by
  let a := eps / 2
  have ha : 0 < a := half_pos heps
  obtain ⟨K, hK, hf⟩ := mem_cocompact.mp
    ((zero_at_infty f).eventually (Metric.eventually_nhds_iff_ball.mpr
      ⟨a, ha, fun y hy => by simpa only [Metric.mem_ball, dist_zero_right] using hy⟩))
  obtain ⟨M, hM⟩ := markov_exists_cube_of_isCompact hK
  let b := a / (‖f.toBCF‖ + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨r, _hr, htail⟩ := Limitexits.measure_arrival_small_at_distant_starts_cond
    SelectionGrid.limitKmStmt_cond hd hg P c hc hc1 A hA k hk j hj neg L hL M T b hb
  filter_upwards [(isCompact_closedBall (0 : Vec d) r).compl_mem_cocompact,
    hK.compl_mem_cocompact] with x hx hxK
  have hx' : r ≤ ‖x‖ := by
    change x ∉ Metric.closedBall (0 : Vec d) r at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (lt_of_not_ge hx).le
  intro t htT
  by_cases ht : 0 < t
  · let Q : Set (Vec d) := openCube 0 ((3 : ℝ) ^ M)
    have hQ : MeasurableSet Q := (Viscous.viscousCube_domain _ _).isOpen.measurableSet
    refine (markov_integral_on_position_bound (L x) t Q hQ f.toBCF a ha.le
      (fun y hy => (hf fun hyK => hy (hM hyK)).le)).trans_lt ?_
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail x hx' t ht htT).le
    rw [ENNReal.toReal_ofReal hb.le] at h
    calc
      _ ≤ a + ‖f.toBCF‖ * b := add_le_add_right (mul_le_mul_of_nonneg_left h (norm_nonneg _)) a
      _ < a + (‖f.toBCF‖ + 1) * b := by gcongr; linarith
      _ = eps := by dsimp [a, b]; field_simp; ring
  · rw [le_antisymm (le_of_not_gt ht) (zero_le : 0 ≤ t),
      markov_position_zero L x (selectedPathLaw_starts hd hg hL x)]
    exact (hf hxK).trans (half_lt_self heps)

end SpontaneousStochasticity.Markov
