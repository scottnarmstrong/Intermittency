module

public import AnomalousScaling.Fresh.Shell.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import QuenchedIntermittency.Separation.Direction.Expect
import QuenchedIntermittency.Separation.Direction.Moments
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Cov.CubeMoments

/-! # Expectations through the Dirichlet solution map, everywhere (`08-separation.tex:46-50`)

The a.e. identity of `Expect.lean` holds at every point of `□_l`, because both sides are continuous in
`y ∈ □_l`: the left side by the increment bound (e.fr.incr) of AZ, `06-fresh.tex:24-27`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Fresh Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Real

universe u

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- `r (1 + log⁺ (1/r))` tends to `0` with `r`. -/
theorem qidir_exists_small_log (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℝ, 0 ≤ r → r < δ → r * (1 + log⁺ (1 / r)) < ε := by
  have h : Continuous fun r : ℝ ↦ r - r * Real.log r := continuous_id.sub Real.continuous_mul_log
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 h.continuousAt ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun r hr hrδ ↦ ?_⟩
  have h1 := hδε (x := r) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]; exact lt_of_lt_of_le hrδ (min_le_left _ _))
  simp only [zero_mul, sub_zero, Real.dist_eq] at h1
  rcases hr.eq_or_lt with rfl | hpos
  · simpa using hε
  · have hr1 : r < 1 := lt_of_lt_of_le hrδ (min_le_right _ _)
    have hl : log⁺ (1 / r) = -Real.log r := by
      rw [Real.posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact (one_le_div hpos).2 hr1.le)]
      rw [one_div, Real.log_inv]
    rw [hl]
    have : r * (1 + -Real.log r) = r - r * Real.log r := by ring
    rw [this]
    exact lt_of_le_of_lt (le_abs_self _) h1

/-- The increment bound for `y ↦ E[Ψ_{□_l}(y)_{im} Z]`. -/
theorem qidir_exists_expect_increment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Mg : ABKModel d) (γ c : ℝ), IsShellModel Mg γ c →
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {g : Ω' → ℤ → ShellField d}, Measurable g → P'.map g = Mg.P.toMeasure →
      ∀ (l : ℤ) (x y : Vec d), x ∈ cube (0 : Vec d) l → y ∈ cube (0 : Vec d) l →
      ∀ {Z : Ω' → ℝ}, MemLp Z 2 P' → ∀ i m : Fin d,
        |(∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) x i m * Z ω ∂P') -
            ∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m * Z ω ∂P'| ≤
          C * (Real.sqrt (vecNormSq (x - y)) * (1 + log⁺ (1 / Real.sqrt (vecNormSq (x - y))))) *
            Real.sqrt (∫ ω, Z ω ^ 2 ∂P') := by
  obtain ⟨C0, hC0, hinc⟩ := exists_psi2Norm_oneShellMatrix_sub_le d
  obtain ⟨B1, hB1, hB1b⟩ := qidir_exists_psi_sq.{u} d
  refine ⟨2 * Real.sqrt 2 * C0, by positivity, fun Mg γ c hM Ω' _ P' _ g hg hmap l x y hx hy Z hZ i m ↦ ?_⟩
  obtain ⟨hmx, -⟩ := hB1b Mg γ c hM hg hmap l x hx i m
  obtain ⟨hmy, -⟩ := hB1b Mg γ c hM hg hmap l y hy i m
  have hK0 : 0 ≤ C0 * (Real.sqrt (vecNormSq (x - y)) * (1 + log⁺ (1 / Real.sqrt (vecNormSq (x - y))))) := by
    have := Real.posLog_nonneg (x := 1 / Real.sqrt (vecNormSq (x - y)))
    positivity
  have hA' : ∀ a b, Measurable fun ω : ℤ → ShellField d ↦
      (oneShellMatrix (cube_isDomain (0 : Vec d) l) (ω 0) x -
        oneShellMatrix (cube_isDomain (0 : Vec d) l) (ω 0) y) a b := fun a b ↦
    ((measurable_oneShellMatrix _ hx a b).comp (ShellField.measurable_shellCoordinate 0)).sub
      ((measurable_oneShellMatrix _ hy a b).comp (ShellField.measurable_shellCoordinate 0))
  have hpsi := hinc Mg γ c hM 0 l 0 x hx y hy
  have h := AnomalousScaling.memLp_entry_and_integral_sq_le_of_psi2Norm_le
    (μ := Mg.P.toMeasure) i m (hA' i m) hK0 (by
    refine hpsi.trans (le_of_eq ?_)
    simp [mul_assoc])
  obtain ⟨h1, h2⟩ := qidir_memLp_comp (P' := P') hg hmap h.1
  have hsq : Real.sqrt (∫ ω, (oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) x i m -
      oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m) ^ 2 ∂P') ≤
      2 * Real.sqrt 2 * (C0 * (Real.sqrt (vecNormSq (x - y)) *
        (1 + log⁺ (1 / Real.sqrt (vecNormSq (x - y)))))) := by
    have h3 : (∫ ω, (oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) x i m -
      oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m) ^ 2 ∂P') ≤ _ :=
      h2.trans_le h.2
    exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))
  have hsub := integral_sub (hmx.integrable_mul hZ) (hmy.integrable_mul hZ)
  simp only [Pi.mul_apply] at hsub
  rw [← hsub]
  simp_rw [← sub_mul]
  refine (qidir_abs_integral_mul_le (f := fun ω ↦ oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) x i m -
      oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m) h1 hZ).trans ?_
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **Expectations commute with the Dirichlet solution map** (everywhere form on `□_l`): if
`f(x)_{km} = E[g_0(x)_{km} Z]` then `E[Ψ^g_{□_l}(y)_{im} Z] = Ψ^f_{□_l}(y)_{im}` for every `y ∈ □_l`. -/
theorem qidir_expect (Mg : ABKModel d) (γ c : ℝ) (hM : IsShellModel Mg γ c)
    {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {g : Ω' → ℤ → ShellField d} (hg : Measurable g) (hmap : P'.map g = Mg.P.toMeasure) (l : ℤ)
    {Z : Ω' → ℝ} (hZm : Measurable Z) (hZ : MemLp Z 2 P') (f : ShellField d)
    (hf : ∀ x k m, f x k m = ∫ ω, (g ω 0) x k m * Z ω ∂P') (i m : Fin d) :
    ∀ y ∈ cube (0 : Vec d) l, (∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m * Z ω ∂P') =
      oneShellMatrix (cube_isDomain (0 : Vec d) l) f y i m := by
  obtain ⟨B1, -, hB1b⟩ := qidir_exists_psi_sq.{u} d
  obtain ⟨C, hC0, hC⟩ := qidir_exists_expect_increment.{u} d
  have hbA : ∀ y ∈ cube (0 : Vec d) l, ∀ i m : Fin d,
      MemLp (fun ω ↦ oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m) 2 P' ∧
      (∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m ^ 2 ∂P') ≤ B1 :=
    fun y hy i m ↦ hB1b Mg γ c hM hg hmap l y hy i m
  have hmA : ∀ i m : Fin d, Measurable (Function.uncurry fun (y : Vec d) (ω : Ω') ↦
      oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m) := by
    intro i m
    have hT : Measurable fun p : Vec d × Ω' ↦ (p.1, g p.2) :=
      measurable_fst.prodMk (hg.comp measurable_snd)
    have h := (measurable_uncurry_oneShellMatrix_coordinate l i m).comp hT
    simpa only [Function.comp_def, Function.uncurry_def] using h
  have hae := qidir_expect_ae_gen Mg (cube_isDomain (0 : Vec d) l) hg hmap B1 hbA hmA hZm hZ f hf i m
  refine Measure.eqOn_open_of_ae_eq hae (cube_isDomain (0 : Vec d) l).1 ?_
    (continuousOn_oneShellMatrix_apply (cube_isDomain (0 : Vec d) l) f i m)
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C * Real.sqrt (∫ ω, Z ω ^ 2 ∂P') + 1 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨δ, hδ, -, hδε⟩ := qidir_exists_small_log (ε / (2 * K)) (by positivity)
  have hcont : Continuous fun a : Vec d ↦ Real.sqrt (vecNormSq (a - b)) := by
    have : Continuous (vecNormSq : Vec d → ℝ) := by
      unfold vecNormSq vecDot
      fun_prop
    exact (this.comp (continuous_id.sub continuous_const)).sqrt
  have hev : ∀ᶠ a in nhds b, Real.sqrt (vecNormSq (a - b)) < δ := by
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simpa [vecNormSq, vecDot] using hδ
  obtain ⟨η, hη, hηa⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η, hη, fun a ha hab ↦ ?_⟩
  have h1 := hC Mg γ c hM hg hmap l a b ha hb hZ i m
  have h2 := hδε _ (Real.sqrt_nonneg _) (hηa hab)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt h1 ?_
  have hs : 0 ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂P') := Real.sqrt_nonneg _
  have hx : 0 ≤ Real.sqrt (vecNormSq (a - b)) * (1 + log⁺ (1 / Real.sqrt (vecNormSq (a - b)))) :=
    mul_nonneg (Real.sqrt_nonneg _) (by have := Real.posLog_nonneg (x := 1 / Real.sqrt (vecNormSq (a - b))); linarith)
  have hCK : C * Real.sqrt (∫ ω, Z ω ^ 2 ∂P') ≤ K := by rw [hK]; linarith
  calc C * (Real.sqrt (vecNormSq (a - b)) * (1 + log⁺ (1 / Real.sqrt (vecNormSq (a - b))))) *
        Real.sqrt (∫ ω, Z ω ^ 2 ∂P')
      = (C * Real.sqrt (∫ ω, Z ω ^ 2 ∂P')) *
        (Real.sqrt (vecNormSq (a - b)) * (1 + log⁺ (1 / Real.sqrt (vecNormSq (a - b))))) := by ring
    _ ≤ K * (ε / (2 * K)) := mul_le_mul hCK h2.le hx hKpos.le
    _ < ε := by field_simp; linarith

end QuenchedIntermittency.Separation
