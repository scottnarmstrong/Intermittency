module

public import AnomalousScaling.Exports.ABKInputsP3
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.Levels.Surfaces.Tests
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Levels.Surfaces.BoxEstimate
import ScalarMultifractal.Levels.Surfaces.MaxPrinciple

/-!
# The oscillation in a cell at positive viscosity (proof of Lemma 7.3)

`sections/07-levels.tex:62`. On `S_I`, if one of the surfaces `Σ_j` passes, every solution in `27I` is within
`m^C ‖u - (u)_{27I}‖` of its mean near `Σ_j`, hence in `9I` by the maximum principle. So this holds for all solutions at once
outside an event of probability at most `P(S_Iᶜ) + (m+1)^{-2m}`, uniformly in the viscosity.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ}

/-- The constants of the box estimate are at most a power of `m`. -/
private theorem eventually_factor_le (hd : 1 ≤ d) {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁) :
    ∀ᶠ m : ℕ in atTop, C * Real.exp (C * (C₁ * Real.log (m + 1))) *
      (3 : ℝ) ^ ((((3 - (m : ℤ) : ℤ) : ℝ) - boxScale d m) * (d + 2) / 2) ≤
        (m : ℝ) ^ (C * C₁ + 7 * ((d + 2) / 2) + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set e : ℝ := ((d : ℝ) + 2) / 2 with he
  set q : ℝ := C * C₁ + 7 * e with hq
  have he0 : 0 ≤ e := by positivity
  have hq0 : 0 ≤ q := by positivity
  filter_upwards [eventually_ge_atTop ⌈C * (486000 * d) ^ e * 2 ^ q⌉₊, eventually_ge_atTop 1] with m hm hm1
  have h0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h1 : Real.exp (C * (C₁ * Real.log (m + 1))) = ((m : ℝ) + 1) ^ (C * C₁) := by
    rw [Real.rpow_def_of_pos h0]
    congr 1
    ring
  have h2 : (3 : ℝ) ^ ((((3 - (m : ℤ) : ℤ) : ℝ) - boxScale d m) * (d + 2) / 2) ≤ (486000 * d) ^ e * ((m : ℝ) + 1) ^ (7 * e) := by
    calc (3 : ℝ) ^ ((((3 - (m : ℤ) : ℤ) : ℝ) - boxScale d m) * (d + 2) / 2)
        = ((3 : ℝ) ^ (3 + (-(m : ℤ) - boxScale d m))) ^ e := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
      _ ≤ (27 * (18000 * d * ((m : ℝ) + 1) ^ 7)) ^ e := by
          refine Real.rpow_le_rpow (by positivity) ?_ he0
          rw [zpow_add₀ (by norm_num)]
          exact mul_le_mul (by norm_num) (zpow_neg_sub_boxScale_le hd m) (by positivity) (by norm_num)
      _ = _ := by
          rw [show 27 * (18000 * d * ((m : ℝ) + 1) ^ 7) = (486000 * d) * ((m : ℝ) + 1) ^ (7 : ℝ) by
            rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h0.le]
  calc C * Real.exp (C * (C₁ * Real.log (m + 1))) * (3 : ℝ) ^ ((((3 - (m : ℤ) : ℤ) : ℝ) - boxScale d m) * (d + 2) / 2)
      ≤ C * ((m : ℝ) + 1) ^ (C * C₁) * ((486000 * d) ^ e * ((m : ℝ) + 1) ^ (7 * e)) := by
        rw [h1]
        gcongr
    _ = C * (486000 * d) ^ e * ((m : ℝ) + 1) ^ q := by rw [hq, Real.rpow_add h0]; ring
    _ ≤ C * (486000 * d) ^ e * (2 * m) ^ q := by
        gcongr
        linarith
    _ = C * (486000 * d) ^ e * 2 ^ q * (m : ℝ) ^ q := by
        rw [Real.mul_rpow (x := 2) (y := m) (by norm_num) (by positivity)]; ring
    _ ≤ m * (m : ℝ) ^ q := by
        gcongr
        exact (Nat.le_ceil _).trans (by exact_mod_cast hm)
    _ = _ := by rw [Real.rpow_add (by positivity) q 1, Real.rpow_one, mul_comm]

variable [NeZero d]

/-- **A bound near a surface which encloses `9I` gives the bound in `9I`.** -/
private theorem ae_abs_sub_le_of_boxes (hd : 1 ≤ d) (M : ABKModel d) (ω : ℤ → ShellField d) {c : Vec d} {m j : ℕ} (hj : j ≤ m)
    {u : H1Function (cube c (3 - (m : ℤ)))} (hu : IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube c (3 - (m : ℤ))) u 0)
    {A b : ℝ} (h : ∀ z ∈ coveringBoxes c m j,
      ∀ᵐ x ∂volume.restrict (Metric.ball (latticePt (boxScale d m) z) (14 / 27 * (3 : ℝ) ^ boxScale d m)), |u.toFun x - b| ≤ A) :
    ∀ᵐ x ∂volume.restrict (cube c (2 - (m : ℤ))), |u.toFun x - b| ≤ A := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hsub : Metric.ball c (surfaceRadius m j) ⊆ cube c (3 - (m : ℤ)) := by
    rw [IntermittentField.Dimension.cube_eq_ball, show (3 : ℤ) - m = 3 + -(m : ℤ) by ring, zpow_add₀ (by norm_num)]
    refine Metric.ball_subset_ball ((surfaceRadius_le hj).trans ?_)
    have : (3 : ℝ) ^ (3 : ℤ) = 27 := by norm_num
    rw [this]
    linarith
  have hsub' : cube c (2 - (m : ℤ)) ⊆ Metric.ball c (surfaceRadius m j) := by
    rw [IntermittentField.Dimension.cube_eq_ball, show (2 : ℤ) - m = 2 + -(m : ℤ) by ring, zpow_add₀ (by norm_num)]
    refine Metric.ball_subset_ball (le_trans ?_ (le_surfaceRadius m j))
    have : (3 : ℝ) ^ (2 : ℤ) = 9 := by norm_num
    rw [this]
    linarith
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ z ∈ coveringBoxes c m j,
      x ∈ Metric.ball (latticePt (boxScale d m) z) (14 / 27 * (3 : ℝ) ^ boxScale d m) → |u.toFun x - b| ≤ A :=
    (ae_ball_iff (finite_coveringBoxes hd c hj).countable).2 fun z hz ↦ (ae_restrict_iff' measurableSet_ball).1 (h z hz)
  have hbox : (0 : ℝ) < (3 : ℝ) ^ boxScale d m := by positivity
  have hmax := ae_abs_sub_le_of_near_boundary (surfaceRadius_pos m j)
    (show surfaceRadius m j - (3 : ℝ) ^ boxScale d m / 54 < surfaceRadius m j by linarith)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω Metric.isBounded_ball) (u := u.restrict Metric.isOpen_ball hsub)
    (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict Metric.isOpen_ball hsub hu) (A := A) (b := b) (by
      filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem measurableSet_ball] with x hx hxb hxc
      obtain ⟨z, hz, hxz⟩ := exists_mem_coveringBoxes hd hxc (by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.1 hxb).le)
      exact hx z hz hxz)
  exact ae_restrict_of_ae_restrict_of_subset hsub' hmax

/-- **Lemma 7.3 at positive viscosity.** There are `γ₀` and `C` such that for large `m`, every law with `γ ≤ γ₀`, every
viscosity and every cell of scale `-m`: outside an event of probability at most `P(S_Iᶜ) + (m+1)^{-2m}`, every solution without
forcing in `27I` for the cutoff `0` is within `m^C ‖u - (u)_{27I}‖_{L̲²(27I)}` of its mean on `9I`. -/
theorem exists_measure_not_cell_bound_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ c : Vec d,
        M.P.toMeasure {ω | ¬ ∀ u : H1Function (cube c (3 - (m : ℤ))),
          IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube c (3 - (m : ℤ))) u 0 →
          ∀ᵐ x ∂volume.restrict (cube c (2 - (m : ℤ))),
            |u.toFun x - volumeAverage (cube c (3 - (m : ℤ))) u.toFun| ≤ (m : ℝ) ^ C *
              normalizedL2On (cube c (3 - (m : ℤ))) (fun x ↦ u.toFun x - volumeAverage (cube c (3 - (m : ℤ))) u.toFun)} ≤
        M.P.toMeasure (shellEvent M.gamma c m)ᶜ + ENNReal.ofReal (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨γ₁, ε₀, ϑ, C, hγ₁, hε, hϑ, hC, Hbox⟩ := exists_box_estimate d hd hc
  obtain ⟨γ₂, hγ₂, Htr⟩ := exists_testCount_zero_le d hd hc hε.1 hε.2
  obtain ⟨γ₃, hγ₃, Hfail⟩ := exists_measure_surfaceFail_le d hd hc (ε := ε₀ / 2) (ϑ := ϑ)
    ⟨half_pos hε.1, by linarith [hε.1, hε.2]⟩ hϑ
  obtain ⟨C₁, hC₁, Hfail⟩ := Hfail 2
  refine ⟨min γ₁ (min γ₂ γ₃), C * C₁ + 7 * ((d + 2) / 2) + 1, by positivity, by positivity, ?_⟩
  filter_upwards [Htr, Hfail, eventually_factor_le hd1 hC hC₁, eventually_ge_atTop 1] with m Htr Hfail Hfac hm1 γ M hM hrot hγ c
  simp only [le_min_iff] at hγ
  have hlog : 0 ≤ C₁ * Real.log ((m : ℝ) + 1) :=
    mul_nonneg hC₁.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  have hv : boxScale d m + 2 ≤ -(m : ℤ) := by have := boxScale_le d m; have := testCutoff_add_two_le hd1 m; omega
  have hgood : M.P.toMeasure {ω | ¬ Cutoff.LowerTailGood ω} = 0 := ae_iff.1 (Cutoff.ae_lowerTailGood M)
  refine (measure_mono (t := (shellEvent M.gamma c m)ᶜ ∪ {ω | ¬ Cutoff.LowerTailGood ω} ∪
    ⋂ j ∈ Finset.Icc 1 m, surfaceFail M (ε₀ / 2) ϑ C₁ c m j) fun ω hω ↦ ?_).trans ?_
  · by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not, Set.mem_iInter, not_forall] at hnot
    obtain ⟨⟨hS, hg⟩, j, hj, hpass⟩ := hnot
    have hj' := (Finset.mem_Icc.1 hj).2
    refine hω fun u hu ↦ ae_abs_sub_le_of_boxes hd1 M ω hj' hu fun z hz ↦ ?_
    have hcount : testCount M ε₀ ϑ (boxScale d m) 0 (latticePt (boxScale d m) z) ω ≤ ENNReal.ofReal (C₁ * Real.log (m + 1)) := by
      refine (Htr γ M hM hγ.2.1 c ω (hM.1 ▸ hS) hg j hj' z hz ϑ).trans (not_lt.1 fun h ↦ hpass ⟨z, hz, h⟩)
    filter_upwards [Hbox γ M hM hγ.1 (by omega) (by omega) (cube_subset_of_mem_coveringBoxes hd1 hj' hz) ω hlog hcount u hu]
      with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right Hfac (normalizedL2On_nonneg _ _))
  · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans_eq (by rw [hgood, add_zero])) ?_)
    exact measure_iInter_surfaceFail_le hd1 M hM.2.2 _ _ _ c (fun j hj ↦ Hfail γ M hM hrot hγ.2.2 c j hj) m le_rfl

end ScalarMultifractal.Levels.Surfaces
