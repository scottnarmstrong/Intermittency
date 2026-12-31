module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldFunctional
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldMoment
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.NoisePattern

/-! # The lower bound for the mollified divergence

With a probability which is bounded below by a constant of the dimension, uniformly in the
intensity `lam₂ ≤ 1` of the heavy points, the noise near the origin is one light point close to a
prescribed place with a mark close to a prescribed one. On this event the functional `shellTest ζ`
is at least `c A`. This is the lower bound `v ≥ v₀(d) > 0` which gives the ellipticity constant of
the shell its lower bound. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal ENNReal ContDiff

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The cells of both species which the noise near the origin sees: those of `[-1,1)^d`. -/
@[expose] def nearCells (d : ℕ) : Finset (Fin 2 × (Fin d → ℤ)) :=
  Finset.univ ×ˢ Fintype.piFinset fun _ ↦ Finset.Ico (-1) 1

private theorem mem_nearCells_of_near {y : Vec d} (hy : vecNorm y ≤ 1 / 5)
    {c : Fin 2 × (Fin d → ℤ)} {u : (Fin d → ℝ) × Mat d}
    (h : vecNorm (y - (cellPoint c u).2.1) < 1 / 10) : c ∈ nearCells d :=
  Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 (cell_mem_Ico_of_near (fun i ↦
    (((norm_le_pi_norm y i).trans (ShellField.norm_vec_le_vecNorm y)).trans hy).trans_lt
      (by norm_num)) h)⟩

/-- One point in the cell `c₀` and none in the other cells near the origin. -/
private theorem shotField_of_isolated {η : ShotConfig d} {c₀ : Fin 2 × (Fin d → ℤ)}
    (h1 : (η c₀).1 = 1) (h0 : ∀ c ∈ nearCells d, c ≠ c₀ → (η c).1 = 0) {y : Vec d}
    (hy : vecNorm y ≤ 1 / 5) (s : Fin 2) (a b : Fin d) :
    (shotField η).1 y s a b = shotEntry (y, s, a, b) (cellPoint c₀ ((η c₀).2 0)) := by
  rw [shotField_apply, pointSum, finsum_eq_single _ c₀ fun c hc ↦ ?_]
  · rw [h1, Finset.sum_range_one]
  · by_cases hcn : c ∈ nearCells d
    · rw [h0 c hcn hc, Finset.sum_range_zero]
    · refine Finset.sum_eq_zero fun k _ ↦ shotEntry_eq_zero (not_lt.1 fun h ↦ hcn ?_)
      exact mem_nearCells_of_near hy h

/-- A nonempty open set of positions and marks is charged by the light points of some cell. -/
private theorem exists_cell_pos {W : Set (Vec d)} {U : Set (Mat d)} (hW : IsOpen W)
    (hU : IsOpen U) (hUm : MeasurableSet U) {x : Vec d} {E : Mat d} (hx : x ∈ W) (hE : E ∈ U)
    (hskew : ∀ a b, E a b = -E b a) (hnorm : matrixFrobeniusNorm E < 1) :
    ∃ n : Fin d → ℤ, (cubeUniform d).prod (markLaw d)
      {u | (cellPoint ((0 : Fin 2), n) u).2 ∈ W ×ˢ U} ≠ 0 := by
  have hT : MeasurableSet (({0} : Set (Fin 2)) ×ˢ (W ×ˢ U)) :=
    (measurableSet_singleton 0).prod (hW.measurableSet.prod hUm)
  have hpos : intensity (cellPoint (d := d)) (fun c ↦ (1 : Fin 2 → ℝ≥0) c.1)
      ((cubeUniform d).prod (markLaw d)) (({0} : Set (Fin 2)) ×ˢ (W ×ˢ U)) ≠ 0 := by
    rw [intensity_cellPoint, Measure.prod_prod, Measure.prod_prod,
      Measure.sum_apply _ (measurableSet_singleton _)]
    refine mul_ne_zero (fun h ↦ ?_) (mul_ne_zero (hW.measure_pos volume ⟨x, hx⟩).ne'
      (markLaw_pos hU hE hskew hnorm).ne')
    simpa using (ENNReal.tsum_eq_zero.1 h) 0
  rw [intensity, Measure.sum_apply _ hT] at hpos
  obtain ⟨⟨s, n⟩, hc⟩ := not_forall.1 fun h ↦ hpos (ENNReal.tsum_eq_zero.2 h)
  rw [Measure.smul_apply, Measure.map_apply (measurable_cellPoint _) hT, Pi.one_apply,
    one_smul] at hc
  have hs : s = 0 := by
    by_contra hs
    refine hc ?_
    rw [show cellPoint (s, n) ⁻¹' (({0} : Set (Fin 2)) ×ˢ (W ×ˢ U)) = ∅ from
      Set.eq_empty_of_forall_notMem fun u hu ↦ hs hu.1, measure_empty]
  subst hs
  refine ⟨n, fun h ↦ hc (measure_mono_null (fun u hu ↦ hu.2) h)⟩

private theorem poisson_ge {r : ℝ≥0} (hr : r ≤ 1) :
    ENNReal.ofReal (Real.exp (-1)) ≤ poissonMeasure r {0} := by
  rw [poissonMeasure_singleton]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  simpa using this

/-- The probability of one light point in the cell `(0, n)` with local variable in `P`, and no other
point near the origin, is bounded below uniformly in the intensity `lam₂ ≤ 1`. -/
private theorem exists_pattern_lower {n : Fin d → ℤ}
    {P : Set ((Fin d → ℝ) × Mat d)} (hP : MeasurableSet P)
    (hpos : (cubeUniform d).prod (markLaw d) P ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ ∀ lam₂ : ℝ≥0, lam₂ ≤ 1 → ENNReal.ofReal p ≤ shotNoise d lam₂
      (cellPattern (nearCells d) (fun c ↦ if c = (0, n) then 1 else 0) fun _ _ ↦ P) := by
  classical
  let e : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1))
  have he : e ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  let q : ℝ≥0∞ := ∏ c ∈ nearCells d, if c = ((0 : Fin 2), n) then
    e * (cubeUniform d).prod (markLaw d) P else e
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ ↦ by
    split_ifs
    exacts [mul_ne_zero he hpos, he]
  have hqt : q ≠ ⊤ := ENNReal.prod_ne_top fun c _ ↦ by
    split_ifs
    exacts [ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.ofReal_ne_top]
  refine ⟨q.toReal, ENNReal.toReal_pos hq0 hqt, fun lam₂ hlam ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hqt, shotNoise, noise_cellPattern _ _ _ _ fun _ _ ↦ hP]
  refine Finset.prod_le_prod fun c _ ↦ ?_
  by_cases hc : c = (0, n)
  · subst hc
    simp only [ite_true, Finset.prod_range_one, Matrix.cons_val_zero]
    refine mul_le_mul_left ?_ _
    rw [poissonMeasure_singleton]
    exact ENNReal.ofReal_le_ofReal (by simp)
  · simp only [hc, ite_false, Finset.prod_range_zero, mul_one]
    refine poisson_ge ?_
    obtain ⟨s, m⟩ := c
    fin_cases s
    exacts [le_rfl, hlam]

variable [NeZero d]

theorem measurable_shellTest {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    Measurable (shellTest ζ : ShellField d → ℝ) := by
  have h : StronglyMeasurable (Function.uncurry fun (t : Vec d) (j : ShellField d) ↦
      ∑ a, coordDeriv a ζ t * j t a 0) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun j ↦ ?_) fun t ↦ ?_
    · exact continuous_finsetSum _ fun a _ ↦ (contDiff_coordDeriv hζ a).continuous.mul
        (j.1.1.continuous.matrix_elem a 0)
    · exact (Finset.measurable_fun_sum _ fun a _ ↦
        (ShellField.measurable_eval_entry t a 0).const_mul _).stronglyMeasurable
  exact (h.integral_prod_left (μ := volume)).measurable

private theorem abs_shellTest_le {ζ : Vec d → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    {j : ShellField d} {K : ℝ} (hK : ∀ t a b, |j t a b| ≤ K) :
    |shellTest ζ j| ≤ ∫ t, ∑ a, |coordDeriv a ζ t| * K := by
  have hint : Integrable fun t ↦ ∑ a, |coordDeriv a ζ t| * K :=
    integrable_finsetSum _ fun a _ ↦
      ((contDiff_coordDeriv hζ a).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hc a)).abs.mul_const K
  rw [shellTest, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (f := fun t ↦ ∑ a, coordDeriv a ζ t * j t a 0) hint
    (ae_of_all _ fun t ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hK t a 0) (abs_nonneg _)

/-- The lower bound of the mollified divergence: for one even kernel `ζ` supported in the ball of
radius `1/10` the second moment of `∫ ∇ζ · (𝐣 e₀)` is at least `v A²`, with `v > 0` depending
only on the dimension. -/
theorem exists_shellTest_lower (hd : 2 ≤ d) :
    ∃ (ζ : Vec d → ℝ) (v : ℝ), ContDiff ℝ ∞ ζ ∧ (∀ t, 1 / 10 ≤ vecNorm t → ζ t = 0) ∧
      (∀ t, ζ (-t) = ζ t) ∧ 0 < v ∧
      ∀ (A amp : ℝ) (lam₂ : ℝ≥0), 0 ≤ A → 0 ≤ amp → lam₂ ≤ 1 →
        Integrable (fun j ↦ shellTest ζ j ^ 2) (bumpLaw d A amp lam₂).toMeasure ∧
          v * A ^ 2 ≤ ∫ j, shellTest ζ j ^ 2 ∂(bumpLaw d A amp lam₂).toMeasure := by
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  obtain ⟨ζ, x, E, hζ, hzero, heven, hskew, hnorm, hne⟩ := exists_isolatedValue_ne_zero hd
  have hc : HasCompactSupport ζ := HasCompactSupport.intro (isCompact_vecNorm_le (1 / 10))
    fun t ht ↦ hzero t (not_le.1 ht).le
  set g := |isolatedValue ζ (x, E)|
  have hg : 0 < g := abs_pos.2 hne
  have hO : IsOpen {p : Vec d × Mat d | g / 2 < |isolatedValue ζ p| ∧
      matrixFrobeniusNorm (skewPart p.2) < 1} :=
    (isOpen_lt continuous_const (continuous_isolatedValue hζ hc).abs).inter
      (isOpen_lt (continuous_matrixFrobeniusNorm.comp (continuous_skewPart.comp continuous_snd))
        continuous_const)
  obtain ⟨W, U, hW, hU, hx, hE, hWU⟩ := isOpen_prod_iff.1 hO x E
    ⟨half_lt_self hg, by rwa [skewPart_eq_self hskew]⟩
  obtain ⟨n, hn⟩ := exists_cell_pos hW hU hU.measurableSet hx hE hskew hnorm
  set P := {u | (cellPoint ((0 : Fin 2), n) u).2 ∈ W ×ˢ U}
  have hPm : MeasurableSet P :=
    (measurable_snd.comp (measurable_cellPoint _)) (hW.measurableSet.prod hU.measurableSet)
  -- the point is near the origin, as the functional sees it
  have hnear : ((0 : Fin 2), n) ∈ nearCells d := by
    obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hn
    have hu' := (hWU hu).1
    have hx' : vecNorm (cellPoint ((0 : Fin 2), n) u).2.1 < 3 / 10 := by
      by_contra h
      rw [isolatedValue_eq_zero_of_far hzero (not_lt.1 h), abs_zero] at hu'
      exact absurd hu' (not_lt.2 (by positivity))
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2
      (cell_mem_Ico_of_near (y := (cellPoint ((0 : Fin 2), n) u).2.1) (u := u) (fun i ↦ ?_) ?_)⟩
    · exact ((norm_le_pi_norm _ i).trans (ShellField.norm_vec_le_vecNorm _)).trans_lt
        (hx'.trans (by norm_num))
    · rw [sub_self]
      simp [vecNorm]
  obtain ⟨p, hp, hprob⟩ := exists_pattern_lower hPm hn
  refine ⟨ζ, p * (g / 2) ^ 2, hζ, hzero, heven, by positivity, fun A amp lam₂ hA hamp hlam ↦ ?_⟩
  have hm := (measurable_bumpShell (d := d) A amp).aemeasurable (μ := shotNoise d lam₂)
  have hf : Measurable fun j : ShellField d ↦ shellTest ζ j ^ 2 :=
    (measurable_shellTest hζ).pow_const 2
  have hint : Integrable (fun η ↦ shellTest ζ (bumpShell A amp η) ^ 2) (shotNoise d lam₂) := by
    refine .of_bound (hf.comp (measurable_bumpShell A amp)).aestronglyMeasurable
      ((∫ t, ∑ a, |coordDeriv a ζ t| * (shellConst d * (A * (1 + amp)))) ^ 2)
      (ae_of_all _ fun η ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_shellTest_le hζ hc fun t a b ↦ abs_bumpShell_apply_le hA hamp η t a b) 2
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hm).2 hint, ?_⟩
  change _ ≤ ∫ j, shellTest ζ j ^ 2 ∂((shotNoise d lam₂).map (bumpShell A amp))
  rw [integral_map hm hf.aestronglyMeasurable]
  have hevent : cellPattern (nearCells d) (fun c ↦ if c = (0, n) then 1 else 0) (fun _ _ ↦ P) ⊆
      {η | (A * (g / 2)) ^ 2 ≤ shellTest ζ (bumpShell A amp η) ^ 2} := by
    intro η hη
    have h1 : (η (0, n)).1 = 1 := by simpa using (hη _ hnear).1
    have h2 : (η (0, n)).2 0 ∈ P := (hη _ hnear).2 0 (by simp)
    have h3 (c) (hc : c ∈ nearCells d) (hc' : c ≠ (0, n)) : (η c).1 = 0 := by
      simpa [hc'] using (hη c hc).1
    obtain ⟨h4, h5⟩ := hWU h2
    have h6 : shellTest ζ (bumpShell A amp η) =
        A * isolatedValue ζ (cellPoint ((0 : Fin 2), n) ((η (0, n)).2 0)).2 := by
      refine shellTest_clipShell_of_isolated A amp hζ hzero h5.le (fun y hy ↦ ?_) fun y hy ↦ ?_
      · funext a b
        rw [shotField_of_isolated h1 h3 hy]
        exact ite_eq_left rfl
      · funext a b
        rw [shotField_of_isolated h1 h3 hy]
        exact ite_eq_right (by simp [cellPoint])
    change _ ≤ _
    rw [h6, mul_pow, mul_pow, ← sq_abs (isolatedValue ζ _)]
    gcongr
  have h7 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun η ↦ sq_nonneg _) hint
    ((A * (g / 2)) ^ 2)
  refine le_trans ?_ h7
  have h8 : p ≤ (shotNoise d lam₂).real
      {η | (A * (g / 2)) ^ 2 ≤ shellTest ζ (bumpShell A amp η) ^ 2} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      ((hprob lam₂ hlam).trans (measure_mono hevent))
  calc
    _ = (A * (g / 2)) ^ 2 * p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)

end QuenchedIntermittency.ShellGrowth
