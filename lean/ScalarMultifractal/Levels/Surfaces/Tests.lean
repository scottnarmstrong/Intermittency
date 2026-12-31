module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import ScalarMultifractal.Levels.Surfaces.Transfer
import AnomalousScaling.Ext.Readout.Locality
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.Count
import AnomalousScaling.Prelim.Pullback.Independence
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The regularity tests of the surfaces (Section 7.2)

`sections/07-levels.tex:51-55`. The surface `Σ_j` passes if, for every covering box, the number of bad scales for the cutoff
`l̄` is at most `C₁ log(m+1)`. The event `surfaceFail` that it does not is a function of the shells of index at most `l̄` near
`Σ_j`. So the events of different surfaces are independent, and all the surfaces fail with probability at most `(m+1)^{-βm}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ} [NeZero d]

/-- The surface `Σ_j` fails its regularity tests: at some covering box the count `𝒳` for the cutoff `l̄` exceeds
`C₁ log(m+1)`. -/
@[expose] def surfaceFail (M : ABKModel d) (ε ϑ C₁ : ℝ) (c : Vec d) (m j : ℕ) : Set (ℤ → ShellField d) :=
  {ω | ∃ z ∈ coveringBoxes c m j, ENNReal.ofReal (C₁ * Real.log (m + 1)) <
    testCount M ε ϑ (boxScale d m) (testCutoff d m) (latticePt (boxScale d m) z) ω}

/-- The tests of `Σ_j` are functions of the shells of index at most `l̄` near `Σ_j`. -/
theorem measurableSet_surfaceFail (hd : 1 ≤ d) (M : ABKModel d) (ε ϑ C₁ : ℝ) (c : Vec d) {m j : ℕ} (hj : j ≤ m)
    {U : Set (Vec d)} (hU : surfaceNhd c m j ⊆ U) :
    MeasurableSet[sigmaLE M (testCutoff d m) U] (surfaceFail M ε ϑ C₁ c m j) := by
  have h : surfaceFail M ε ϑ C₁ c m j = ⋃ z ∈ coveringBoxes c m j, {ω | ENNReal.ofReal (C₁ * Real.log (m + 1)) <
      testCount M ε ϑ (boxScale d m) (testCutoff d m) (latticePt (boxScale d m) z) ω} := by
    ext ω
    simp only [surfaceFail, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  refine MeasurableSet.biUnion (finite_coveringBoxes hd c hj).countable fun z hz ↦ ?_
  suffices h : Measurable[sigmaLE M (testCutoff d m) U]
      (testCount M ε ϑ (boxScale d m) (testCutoff d m) (latticePt (boxScale d m) z)) from h measurableSet_Ioi
  refine Readout.measurable_badScaleCount_sigmaLE M (sigmaBar M) (fun l ↦ (Annealed.sigmaBar M l).2) ∅ (one_mem _)
    (boxScale_le d m) le_rfl _ _ ϑ _ fun x hx l hl ↦ ?_
  rw [pathCentre_empty, compare_rotCube_one, IntermittentField.Dimension.closure_cube_eq]
  refine subset_trans ?_ ((closedBall_subset_surfaceNhd hz le_rfl).trans hU)
  refine Metric.closedBall_subset_closedBall' ?_
  have h1 : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ boxScale d m := zpow_le_zpow_right₀ (by norm_num) hl
  have h2 : ‖x - latticePt (boxScale d m) z‖ < 2 / 3 * (3 : ℝ) ^ boxScale d m := hx
  have h3 : (0 : ℝ) < (3 : ℝ) ^ boxScale d m := by positivity
  rw [dist_eq_norm]
  linarith

/-- **The surfaces are independent.** If each surface fails with probability at most `p`, then `n` surfaces fail together
with probability at most `p^n`. -/
theorem measure_iInter_surfaceFail_le (hd : 1 ≤ d) (M : ABKModel d) (hrange : PointRangeDependence M) (ε ϑ C₁ : ℝ)
    (c : Vec d) {m : ℕ} {p : ℝ≥0∞} (hp : ∀ j ≤ m, M.P.toMeasure (surfaceFail M ε ϑ C₁ c m j) ≤ p) :
    ∀ n ≤ m, M.P.toMeasure (⋂ j ∈ Finset.Icc 1 n, surfaceFail M ε ϑ C₁ c m j) ≤ p ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have hsplit : (⋂ j ∈ Finset.Icc 1 (n + 1), surfaceFail M ε ϑ C₁ c m j) =
        (⋂ j ∈ Finset.Icc 1 n, surfaceFail M ε ϑ C₁ c m j) ∩ surfaceFail M ε ϑ C₁ c m (n + 1) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_Icc]
      refine ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, h _ ⟨by omega, le_rfl⟩⟩, fun h j hj ↦ ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with h' | h'
      · exact h.1 j ⟨hj.1, by omega⟩
      · rw [show j = n + 1 by omega]
        exact h.2
    let U : Set (Vec d) := ⋃ j ∈ Finset.Icc 1 n, surfaceNhd c m j
    have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ ↦ (isClosed_surfaceNhd c m j).measurableSet
    have hind := indep_sigmaLE M hrange (testCutoff d m) hU (isClosed_surfaceNhd c m (n + 1)).measurableSet
      fun x hx x' hx' ↦ by
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
        exact le_vecNorm_sub_of_mem_surfaceNhd hd (Nat.lt_succ_of_le (Finset.mem_Icc.1 hj).2) hxj hx'
    have h1 : MeasurableSet[sigmaLE M (testCutoff d m) U] (⋂ j ∈ Finset.Icc 1 n, surfaceFail M ε ϑ C₁ c m j) := by
      refine @Finset.measurableSet_biInter _ _ (sigmaLE M (testCutoff d m) U) _ _ fun j hj ↦ ?_
      have hj' := Finset.mem_Icc.1 hj
      exact measurableSet_surfaceFail hd M ε ϑ C₁ c (by omega)
        (Set.subset_biUnion_of_mem (u := fun j ↦ surfaceNhd c m j) hj)
    rw [hsplit, (Indep_iff _ _ _).1 hind _ _ h1 (measurableSet_surfaceFail hd M ε ϑ C₁ c hn subset_rfl), pow_succ]
    exact mul_le_mul' (ih (by omega)) (hp _ hn)

/-- A power of `m+1` beats the constants: `B (m+1)^a (m+1)^{-a-β-1} ≤ (m+1)^{-β}`. -/
private theorem eventually_mul_rpow_neg_le (B β : ℝ) :
    ∀ᶠ m : ℕ in atTop, B * ((m : ℝ) + 1) ^ (-(β + 1)) ≤ ((m : ℝ) + 1) ^ (-β) := by
  filter_upwards [eventually_ge_atTop ⌈B⌉₊] with m hm
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hB : B ≤ (m : ℝ) + 1 := (Nat.le_ceil B).trans (by have : (⌈B⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
                                                         linarith)
  calc B * ((m : ℝ) + 1) ^ (-(β + 1)) ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (-(β + 1)) := by gcongr
    _ = _ := by
      nth_rewrite 1 [← Real.rpow_one ((m : ℝ) + 1)]
      rw [← Real.rpow_add h1]
      congr 1
      ring

/-- **One surface fails with probability at most `(m+1)^{-β}`**, for every prescribed `β`, if `C₁` is large. -/
theorem exists_measure_surfaceFail_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) {ε ϑ : ℝ}
    (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hϑ : ϑ ∈ Set.Ioc 0 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ β : ℝ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (c : Vec d), ∀ j ≤ m,
        M.P.toMeasure (surfaceFail M ε ϑ C₁ c m j) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ (-β)) := by
  obtain ⟨C, γ₁, hC, hγ₁, H⟩ := pre_count d hd cstar ε hc hε
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hd1 : 1 ≤ d := by omega
  refine ⟨min γ₁ (min 1 (ϑ / C)), by have := hϑ.1; positivity, fun β ↦ ?_⟩
  let a : ℝ := |7 * d + (β + 1)| + 1
  have ha : 0 < a := by positivity
  refine ⟨C * a, by positivity, ?_⟩
  filter_upwards [eventually_mul_rpow_neg_le ((432000 * d) ^ d * (C * 3 ^ d)) β, eventually_ge_atTop 1]
    with m hm hm1 γ M hM hrot hγ c j hj
  simp only [le_min_iff] at hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsub (z : Fin d → ℤ) : {x : Vec d | ‖x - latticePt (boxScale d m) z‖ < 2 / 3 * (3 : ℝ) ^ boxScale d m} ⊆
      cube (latticePt (boxScale d m) z) (boxScale d m + 1) := by
    intro x hx
    have hx' : ‖x - latticePt (boxScale d m) z‖ < 2 / 3 * (3 : ℝ) ^ boxScale d m := hx
    have h3 : (0 : ℝ) < (3 : ℝ) ^ boxScale d m := by positivity
    rw [IntermittentField.Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm, zpow_add_one₀ (by norm_num)]
    linarith
  have hbox (z : Fin d → ℤ) : M.P.toMeasure {ω | ENNReal.ofReal (C * a * Real.log (m + 1)) <
      testCount M ε ϑ (boxScale d m) (testCutoff d m) (latticePt (boxScale d m) z) ω} ≤
        ENNReal.ofReal (C * 3 ^ d * ((m : ℝ) + 1) ^ (-a)) := by
    have h := ((H γ M hM hrot hγ.1 ∅ 1 (one_mem _)).2 (boxScale d m) (boxScale d m + 1) (testCutoff d m) (by omega)
      (boxScale_le d m) (latticePt (boxScale d m) z) _ (hsub z) ϑ ⟨by
        rw [mul_comm]; exact (le_div_iff₀ hC0).1 hγ.2.2, hϑ.2⟩ (fun _ ↦ ε) fun _ _ ↦ le_rfl).1
        (C * a * Real.log (m + 1)) (by positivity)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_sub_cancel_left, mul_one, zpow_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_def_of_pos h1]
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, mul_neg, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc Real.log ((m : ℝ) + 1) * a * (C * γ) = C * a * Real.log ((m : ℝ) + 1) * γ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hγ.2.1
  obtain ⟨F, hF, hcard⟩ := exists_finset_coveringBoxes hd1 c hj
  calc M.P.toMeasure (surfaceFail M ε ϑ (C * a) c m j)
      ≤ ∑ z ∈ F, ENNReal.ofReal (C * 3 ^ d * ((m : ℝ) + 1) ^ (-a)) := by
        refine (measure_mono fun ω hω ↦ ?_).trans ((measure_biUnion_finset_le F _).trans (Finset.sum_le_sum fun z _ ↦ hbox z))
        obtain ⟨z, hz, h⟩ := hω
        exact Set.mem_iUnion₂.2 ⟨z, hF hz, h⟩
    _ = ENNReal.ofReal (F.card * (C * 3 ^ d * ((m : ℝ) + 1) ^ (-a))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc (F.card : ℝ) * (C * 3 ^ d * ((m : ℝ) + 1) ^ (-a))
            ≤ (432000 * d * ((m : ℝ) + 1) ^ 7) ^ d * (C * 3 ^ d * ((m : ℝ) + 1) ^ (-a)) := by gcongr
          _ = (432000 * d) ^ d * (C * 3 ^ d) * ((m : ℝ) + 1) ^ ((7 * d : ℝ) - a) := by
              rw [mul_pow, ← pow_mul, Real.rpow_sub h1, Real.rpow_neg h1.le,
                show ((7 : ℝ) * d) = ((7 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
              ring
          _ ≤ (432000 * d) ^ d * (C * 3 ^ d) * ((m : ℝ) + 1) ^ (-(β + 1)) := by
              gcongr
              · linarith [Nat.cast_nonneg (α := ℝ) m]
              · linarith [le_abs_self (7 * (d : ℝ) + (β + 1))]
          _ ≤ _ := hm

end ScalarMultifractal.Levels.Surfaces
