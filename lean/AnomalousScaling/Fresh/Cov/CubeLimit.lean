module

public import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Fresh.Cov.Gradient
import AnomalousScaling.Prelim.HomogDet.Transport
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Book.Ch05.Theorems.Section53.JUpperBoundWeakNorms.Additivity.AnalyticInequalities
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Large-cube limit of one-shell second moments

AZ, Lemma 6.2, equation `e.fr.avg`. Pulling each spatial average back to the unit cube
allows dominated convergence, since every point of the open unit cube has positive clearance.
-/

public section

open MeasureTheory Homogenization Book.Ch02 Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

open Homogenization.Book.Ch05.Section53.JUpperBoundWeakNorms

variable {d : ℕ} [NeZero d]

theorem norm_integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ ω, f ω * g ω ∂μ‖ ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi {h : Ω → ℝ} (hh : MemLp h 2 μ) : Integrable (fun ω ↦ |h ω| ^ 2) μ := by
    simpa only [sq_abs] using (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).1 hh
  simpa only [norm_mul, Real.norm_eq_abs, sq_abs] using
    integral_mul_le_sqrt_integral_sq_mul_sqrt_integral_sq_of_ae_nonneg
      (hi hf) (hi hg) (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)

theorem norm_integral_mul_sub_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g f' g' : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hf' : MemLp f' 2 μ) (hg' : MemLp g' 2 μ)
    {B E : ℝ} (hgB : (∫ ω, g ω ^ 2 ∂μ) ≤ B) (hf'B : (∫ ω, f' ω ^ 2 ∂μ) ≤ B)
    (hfE : (∫ ω, (f ω - f' ω) ^ 2 ∂μ) ≤ E) (hgE : (∫ ω, (g ω - g' ω) ^ 2 ∂μ) ≤ E) :
    ‖(∫ ω, f ω * g ω ∂μ) - (∫ ω, f' ω * g' ω ∂μ)‖ ≤
      2 * Real.sqrt B * Real.sqrt E := by
  have he : (∫ ω, f ω * g ω ∂μ) - (∫ ω, f' ω * g' ω ∂μ) =
      (∫ ω, (f ω - f' ω) * g ω ∂μ) + (∫ ω, f' ω * (g ω - g' ω) ∂μ) := by
    have h₁ : Integrable (fun ω ↦ (f ω - f' ω) * g ω) μ := (hf.sub hf').integrable_mul hg
    have h₂ : Integrable (fun ω ↦ f' ω * (g ω - g' ω)) μ := hf'.integrable_mul (hg.sub hg')
    rw [← integral_add h₁ h₂]
    have h₃ : Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
    have h₄ : Integrable (fun ω ↦ f' ω * g' ω) μ := hf'.integrable_mul hg'
    rw [← integral_sub h₃ h₄]
    exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ := (norm_integral_mul_le_sqrt (hf.sub hf') hg).trans
    (mul_le_mul (Real.sqrt_le_sqrt hfE) (Real.sqrt_le_sqrt hgB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₂ := (norm_integral_mul_le_sqrt hf' (hg.sub hg')).trans
    (mul_le_mul (Real.sqrt_le_sqrt hf'B) (Real.sqrt_le_sqrt hgE)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

omit [NeZero d] in
theorem cube_zero_dilation (n : ℕ) :
    cube (0 : Vec d) (n : ℤ) = (3 : ℝ) ^ n • cube (0 : Vec d) 0 := by
  simp only [AnomalousScaling.cube_zero_eq, openCubeSet_originCube_eq_smul_originCube_zero (d := d) (n : ℤ),
    cubeScaleFactor_originCube, zpow_natCast]

theorem integral_oneShellStationary_mul_translate (M : ABKModel d)
    (hI : IsRotationInvariant M) (x : Vec d) (a b c e : Fin d) :
    (∫ ω : ℤ → ShellField d, oneShellStationary x (ω 0) a b *
      oneShellStationary x (ω 0) c e ∂M.P.toMeasure) =
      ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
        oneShellStationary 0 (ω 0) c e ∂M.P.toMeasure := by
  let f (A : Mat d) := A a b * A c e
  have ha (i j : Fin d) : Measurable (fun A : Mat d ↦ A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hf : Measurable f := (ha a b).mul (ha c e)
  have h := congrArg (fun μ : Measure (Mat d) ↦ ∫ A, f A ∂μ)
    (map_oneShellStationary_translate M hI 0 x)
  rw [integral_map (AnomalousScaling.Fresh.measurable_oneShellStationary_eval x 0).aemeasurable hf.aestronglyMeasurable,
    integral_map (AnomalousScaling.Fresh.measurable_oneShellStationary_eval 0 0).aemeasurable hf.aestronglyMeasurable]
    at h
  exact h

theorem tendsto_integral_oneShellMatrix_mul_dilate (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M) (x : Vec d)
    (hx : x ∈ cube (0 : Vec d) 0) (a b c e : Fin d) :
    Tendsto (fun n : ℕ ↦ ∫ ω : ℤ → ShellField d,
      oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) ((3 : ℝ) ^ n • x) a b *
      oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) ((3 : ℝ) ^ n • x) c e
      ∂M.P.toMeasure) atTop
      (𝓝 (∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
        oneShellStationary 0 (ω 0) c e ∂M.P.toMeasure)) := by
  let y (n : ℕ) := (3 : ℝ) ^ n • x
  let A (n : ℕ) (ω : ℤ → ShellField d) :=
    oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) (y n)
  let S (n : ℕ) (ω : ℤ → ShellField d) := oneShellStationary (y n) (ω 0)
  let μ := M.P.toMeasure
  let L := ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b * oneShellStationary 0 (ω 0) c e ∂μ
  have hU := cube_isDomain (0 : Vec d) 0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU.1 x hx
  have hball' (n : ℕ) : euclideanBall (y n) ((3 : ℝ) ^ n * r) ⊆ cube (0 : Vec d) (n : ℤ) := by
    have hn : (0 : ℝ) < 3 ^ n := by positivity
    refine (euclideanBall_subset_metricBall (mul_pos hn hr)).trans ?_
    have hs := smul_ball (c := (3 : ℝ) ^ n) hn.ne' x r
    rw [Real.norm_of_nonneg hn.le] at hs
    change Metric.ball ((3 : ℝ) ^ n • x) ((3 : ℝ) ^ n * r) ⊆ _
    rw [cube_zero_dilation, ← hs]
    exact Set.smul_set_mono hball
  have hy (n : ℕ) : y n ∈ cube (0 : Vec d) (n : ℤ) :=
    hball' n (center_mem_euclideanBall _ (by positivity))
  obtain ⟨B, _, hBcube⟩ := exists_oneShellCube_entry_sq_bound d
  obtain ⟨C, hC, hCstat⟩ := exists_oneShellStationary_bounds d
  let E (n : ℕ) := C * (1 / ((3 : ℝ) ^ n * r)) ^ d
  have hD (n : ℕ) (i j : Fin d) :
      (∫ ω, (A n ω i j - S n ω i j) ^ 2 ∂μ) ≤ E n := by
    have hm : Measurable (fun ω ↦ A n ω i j - S n ω i j) :=
      ((measurable_oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (hy n) i j).comp
        (ShellField.measurable_shellCoordinate 0)).sub
        ((measurable_oneShellStationary_apply (y n) i j).comp (ShellField.measurable_shellCoordinate 0))
    have h := (hCstat M γ cstar hM 0 (y n)).2.2 _ (cube_isDomain (0 : Vec d) (n : ℤ)) _
      (by positivity : 0 < (3 : ℝ) ^ n * r) (hball' n)
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, zpow_zero] at h
    apply integral_sq_le_of_lintegral_sq_le hm (by dsimp [E]; positivity)
    exact (lintegral_oneShellEntry_sq_le μ (fun ω ↦ A n ω - S n ω) i j).trans h
  have hS (n : ℕ) (i j : Fin d) : (∫ ω, S n ω i j ^ 2 ∂μ) ≤ C := by
    have h := (hCstat M γ cstar hM 0 (y n)).2.1
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h
    exact integral_sq_le_of_lintegral_sq_le
      ((measurable_oneShellStationary_apply (y n) i j).comp (ShellField.measurable_shellCoordinate 0))
      hC.le ((lintegral_oneShellEntry_sq_le μ (S n) i j).trans h)
  have hbound (n : ℕ) :
      ‖(∫ ω, A n ω a b * A n ω c e ∂μ) - L‖ ≤
        2 * Real.sqrt (max B C) * Real.sqrt (E n) := by
    have hp := memLp_oneShellStationary_apply M γ cstar hM (y n) 0
    have hq := hBcube M γ cstar hM (n : ℤ) (y n) (hy n)
    have hL : (∫ ω, S n ω a b * S n ω c e ∂μ) = L :=
      integral_oneShellStationary_mul_translate M hI (y n) a b c e
    rw [← hL]
    exact norm_integral_mul_sub_le_sqrt (hq a b).1 (hq c e).1 (hp a b) (hp c e)
      ((hq c e).2.trans (le_max_left _ _)) ((hS n a b).trans (le_max_right _ _)) (hD n a b) (hD n c e)
  have hpow : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hr' : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n * r) atTop atTop := hpow.atTop_mul_const hr
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hr'
    simpa only [E, zero_pow (NeZero.ne d), mul_zero] using (h.pow d).const_mul C
  have hb : Tendsto (fun n ↦ 2 * Real.sqrt (max B C) * Real.sqrt (E n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using (hE.sqrt.const_mul (2 * Real.sqrt (max B C)))
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hb

theorem tendsto_integral_volumeAverage_oneShellMatrix_mul (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M) (a b c e : Fin d) :
    Tendsto (fun n : ℕ ↦ ∫ ω : ℤ → ShellField d,
      volumeAverage (cube (0 : Vec d) (n : ℤ)) (fun x ↦
        oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x a b *
        oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x c e) ∂M.P.toMeasure) atTop
      (𝓝 (∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
        oneShellStationary 0 (ω 0) c e ∂M.P.toMeasure)) := by
  let μ := M.P.toMeasure
  let U := cube (0 : Vec d) 0
  let V (n : ℕ) := cube (0 : Vec d) (n : ℤ)
  let F (n : ℕ) (x : Vec d) (ω : ℤ → ShellField d) :=
    oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x a b *
    oneShellMatrix (cube_isDomain (0 : Vec d) (n : ℤ)) (ω 0) x c e
  let G (n : ℕ) (x : Vec d) := ∫ ω, F n ((3 : ℝ) ^ n • x) ω ∂μ
  let L := ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b * oneShellStationary 0 (ω 0) c e ∂μ
  have hU := cube_isDomain (0 : Vec d) 0
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  obtain ⟨B, hB0, hB⟩ := exists_oneShellCube_entry_sq_bound d
  have hm (n : ℕ) : StronglyMeasurable (G n) := by
    have hF : Measurable (Function.uncurry (F n)) :=
      (measurable_uncurry_oneShellMatrix_coordinate (n : ℤ) a b).mul
        (measurable_uncurry_oneShellMatrix_coordinate (n : ℤ) c e)
    exact (hF.stronglyMeasurable.integral_prod_right').comp_measurable
      (continuous_id.const_smul ((3 : ℝ) ^ n)).measurable
  have hc : Tendsto (fun n ↦ ∫ x in U, G n x) atTop (𝓝 (∫ _ in U, L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (hm n).aestronglyMeasurable) (integrable_const B) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
      have hy : (3 : ℝ) ^ n • x ∈ V n := by
        rw [show V n = _ from cube_zero_dilation n]
        exact Set.smul_mem_smul_set hx
      have hb := hB M γ cstar hM (n : ℤ) _ hy
      exact (norm_integral_mul_le_sqrt (hb a b).1 (hb c e).1).trans
        ((mul_le_mul (Real.sqrt_le_sqrt (hb a b).2) (Real.sqrt_le_sqrt (hb c e).2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hB0.le))
    · filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
      exact tendsto_integral_oneShellMatrix_mul_dilate M γ cstar hM hI x hx a b c e
  have hvol : 0 < (volume U).toReal := by
    dsimp [U]
    rw [AnomalousScaling.cube_zero_eq, volume_openCubeSet_toReal]
    exact cubeVolume_pos _
  have hconst : (volume U).toReal⁻¹ * (∫ _ in U, L) = L := by
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc]
    change (volume U).toReal⁻¹ * (volume U).toReal * L = L
    rw [inv_mul_cancel₀ hvol.ne', one_mul]
  have hav := hc.const_mul (volume U).toReal⁻¹
  rw [hconst] at hav
  refine hav.congr fun n ↦ ?_
  have hint : Integrable (Function.uncurry (F n)) ((volume.restrict (V n)).prod μ) :=
    integrable_uncurry_oneShellMatrix_mul M γ cstar hM (n : ℤ) a b c e
  have hfub := integral_integral_swap hint
  have hnorm : (∫ ω, volumeAverage (V n) (fun x ↦ F n x ω) ∂μ) =
      volumeAverage (V n) (fun x ↦ ∫ ω, F n x ω ∂μ) := by
    change (∫ ω, (volume (V n)).toReal⁻¹ * (∫ x in V n, F n x ω) ∂μ) = _
    rw [integral_const_mul]
    exact congrArg ((volume (V n)).toReal⁻¹ * ·) hfub.symm
  rw [hnorm, show V n = _ from cube_zero_dilation n,
    Book.Ch01.volumeAverage_smul_set_comp_smul_of_pos (by positivity)]
  rfl

theorem integral_oneShellStationary_mul_swap (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M) (a b c e : Fin d) :
    (∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b *
      oneShellStationary 0 (ω 0) c e ∂M.P.toMeasure) =
      ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) c b *
        oneShellStationary 0 (ω 0) a e ∂M.P.toMeasure := by
  have h₁ := tendsto_integral_volumeAverage_oneShellMatrix_mul M γ cstar hM hI a b c e
  have h₂ := tendsto_integral_volumeAverage_oneShellMatrix_mul M γ cstar hM hI c b a e
  refine tendsto_nhds_unique (h₁.congr fun n ↦ ?_) h₂
  apply integral_congr_ae
  refine .of_forall fun ω ↦ ?_
  have hconv : IsOpenBoundedConvexDomain (cube (0 : Vec d) (n : ℤ)) := by
    rw [AnomalousScaling.cube_zero_eq]
    exact isOpenBoundedConvexDomain_openCubeSet _
  exact congrArg ((volume (cube (0 : Vec d) (n : ℤ))).toReal⁻¹ * ·)
    (integral_oneShellMatrix_mul_swap (cube_isDomain (0 : Vec d) (n : ℤ)) hconv (ω 0) a b c e)

end AnomalousScaling.Fresh
