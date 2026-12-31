module

public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.TwoLevel.B12.LocalizedPairing

/-! # Second moments of the shell and of the one-shell matrix (`08-separation.tex:46-50`)

Uniform `L²` bounds, on any probability space carrying a shell field with the law of the zero shell of a
shell model, for the entries of the shell at every point and of the one-shell matrix `Ψ_{□_l}(x)`,
`x ∈ □_l`. -/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Fresh Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

universe u

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Cauchy–Schwarz for two `L²` random variables. -/
theorem qidir_abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have h1 : ∫ ω, f ω * g ω ∂μ = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    simp [h1, h2, mul_comm]
  have h2 (k : Ω → ℝ) (hk : MemLp k 2 μ) : ‖hk.toLp k‖ = Real.sqrt (∫ ω, k ω ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hk.coeFn_toLp] with ω h1
    simp [h1, sq]
  rw [h1, ← h2 f hf, ← h2 g hg]
  exact abs_real_inner_le_norm _ _

/-- Second moments are transported along a measure-preserving map. -/
theorem qidir_memLp_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {P' : Measure Ω'} {g : Ω' → Ω} (hg : Measurable g) (hmap : P'.map g = μ) {φ : Ω → ℝ}
    (hφ : MemLp φ 2 μ) :
    MemLp (fun ω ↦ φ (g ω)) 2 P' ∧ ∫ ω, φ (g ω) ^ 2 ∂P' = ∫ ω, φ ω ^ 2 ∂μ := by
  refine ⟨hφ.comp_measurePreserving ⟨hg, hmap⟩, ?_⟩
  rw [← hmap, integral_map hg.aemeasurable (by rw [hmap]; exact hφ.aestronglyMeasurable.pow 2)]

omit [NeZero d] in
/-- The entries of the zero shell at a point have second moment at most `32`. -/
theorem qidir_shell_sq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (Mg : ABKModel d)
    {g : Ω' → ℤ → ShellField d} (hg : Measurable g) (hmap : P'.map g = Mg.P.toMeasure)
    (x : Vec d) (i m : Fin d) :
    MemLp (fun ω ↦ (g ω 0) x i m) 2 P' ∧ ∫ ω, (g ω 0 x i m) ^ 2 ∂P' ≤ 32 := by
  have hA : ∀ i j, Measurable fun ω : ℤ → ShellField d ↦ ω 0 x i j := fun i j ↦
    (ShellField.measurable_eval_entry x i j).comp (ShellField.measurable_shellCoordinate 0)
  have h := AnomalousScaling.memLp_entry_and_integral_sq_le_of_psi2Norm_le
    (μ := Mg.P.toMeasure) (A := fun ω : ℤ → ShellField d ↦ ω 0 x) i m (hA i m)
    (C := 2) (by norm_num) (by
      refine (AnomalousScaling.TwoLevel.psi2Norm_twoLevel_shellValue_le Mg 0 x).trans ?_
      simp)
  obtain ⟨h1, h2⟩ := qidir_memLp_comp (P' := P') hg hmap h.1
  refine ⟨h1, ?_⟩
  rw [h2]
  refine h.2.trans ?_
  have : (2 * Real.sqrt 2 * 2) ^ 2 = 32 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [this]

/-- Uniform second moment of the entries of `Ψ_{□_l}(y)`, `y ∈ □_l`, on a probability space. -/
theorem qidir_exists_psi_sq (d : ℕ) [NeZero d] :
    ∃ B : ℝ, 0 < B ∧ ∀ (Mg : ABKModel d) (γ c : ℝ), IsShellModel Mg γ c →
      ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} {g : Ω' → ℤ → ShellField d},
      Measurable g → P'.map g = Mg.P.toMeasure →
      ∀ (l : ℤ) (y : Vec d), y ∈ cube (0 : Vec d) l → ∀ i m : Fin d,
        MemLp (fun ω ↦ oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m) 2 P' ∧
        (∫ ω, oneShellMatrix (cube_isDomain (0 : Vec d) l) (g ω 0) y i m ^ 2 ∂P') ≤ B := by
  obtain ⟨B, hB, h⟩ := exists_oneShellCube_entry_sq_bound d
  refine ⟨B, hB, fun Mg γ c hM Ω' _ P' g hg hmap l y hy i m ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h Mg γ c hM l y hy i m
  obtain ⟨h3, h4⟩ := qidir_memLp_comp (P' := P') hg hmap h1
  exact ⟨h3, h4.trans_le h2⟩

end QuenchedIntermittency.Separation
