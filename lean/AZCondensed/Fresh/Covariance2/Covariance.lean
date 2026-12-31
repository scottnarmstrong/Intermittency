module

public import AZCondensed.Fresh.AppShell.Average
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Fresh.Covariance2.AverageScaling
import AZCondensed.Fresh.Covariance2.UnitContractions
import AZCondensed.Fresh.Covariance.CubeGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The covariance scaling of a single fresh shell. -/

public section

open MeasureTheory Homogenization Book.Ch02 Set Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem covariance_integral_homogeneous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → Mat d} {c : ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : Measure.map (fun ω ↦ c • X ω) μ = Measure.map Y μ)
    (u : Mat d → ℝ) (hu : Continuous u) (hs : ∀ a, u (c • a) = c ^ 2 * u a) :
    c ^ 2 * (∫ ω, u (X ω) ∂μ) = ∫ ω, u (Y ω) ∂μ := by
  rw [← integral_const_mul]
  calc
    _ = ∫ ω, u (c • X ω) ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ (hs (X ω)).symm)
    _ = ∫ a, u a ∂Measure.map (fun ω ↦ c • X ω) μ :=
      (integral_map (hX.const_smul c).aemeasurable hu.aestronglyMeasurable).symm
    _ = ∫ ω, u (Y ω) ∂μ := by rw [h, integral_map hY.aemeasurable hu.aestronglyMeasurable]

private theorem covariance_normSq_smul_transpose (c : ℝ) (A : Mat d) (η : Vec d) :
    vecNormSq (matVecMul (c • A)ᵀ η) = c ^ 2 * vecNormSq (matVecMul Aᵀ η) := by
  change vecNormSq ((c • A)ᵀ *ᵥ η) = _
  rw [transpose_smul, smul_mulVec, vecNormSq_smul]
  rfl

private theorem covariance_quadratic_sq_smul_transpose (c : ℝ) (A : Mat d) (η : Vec d) :
    vecDot η (matVecMul (c • A)ᵀ η) ^ 2 = c ^ 2 * vecDot η (matVecMul Aᵀ η) ^ 2 := by
  change (η ⬝ᵥ ((c • A)ᵀ *ᵥ η)) ^ 2 = c ^ 2 * (η ⬝ᵥ (Aᵀ *ᵥ η)) ^ 2
  rw [transpose_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_pow]

private theorem covariance_scaled_interior (k m : ℤ) (U : Set (Vec d))
    (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube (0 : Vec d) m) (hU₀ : 0 < volume U)
    (hmargin : ∀ y ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (y - a)) :
    let V := (3 : ℝ) ^ (-k) • U
    NullMeasurableSet V volume ∧ 0 < volume V ∧ V ⊆ cube (0 : Vec d) (m - k) ∧
      (∀ y ∈ V, ∀ a ∈ frontier (cube (0 : Vec d) (m - k)),
        (3 : ℝ) ^ (m - k) / 4 ≤ vecNorm (y - a)) := by
  let r := (3 : ℝ) ^ (-k)
  intro V
  have hr : 0 < r := by dsimp [r]; positivity
  have hV : NullMeasurableSet V volume := Measure.NullMeasurableSet.const_smul (E := Vec d) hU r
  have hV₀ : 0 < volume V := by
    change 0 < volume (r • U)
    rw [Measure.addHaar_smul_of_nonneg _ hr.le]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' hU₀.ne')
  have hVQ : V ⊆ cube (0 : Vec d) (m - k) :=
    (zpow_smul_cube_zero m k) ▸ smul_set_mono hUQ
  have hmarginV (y : Vec d) (hy : y ∈ V) :
      ∀ a ∈ frontier (cube (0 : Vec d) (m - k)), (3 : ℝ) ^ (m - k) / 4 ≤ vecNorm (y - a) := by
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hy
    exact zpow_smul_cube_margin m k x (hmargin x hx)
  exact ⟨hV, hV₀, hVQ, hmarginV⟩

variable [NeZero d]

/-- Lemma 4.3. The two normalized covariance contractions of an interior fresh-shell average are
controlled by the scaled diameter and the separation of scales. -/
theorem one_shell_covariance :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (k m : ℤ), k ≤ m → ∀ η : Vec d, vecNormSq η = 1 →
    ∀ U : Set (Vec d), NullMeasurableSet U volume →
      U ⊆ cube (0 : Vec d) m → 0 < volume U →
      (∀ y ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (y - a)) →
      let X (ω : ℤ → ShellField d) := volumeAverageMat U (oneShellTensor 0 m (ω k))
      |(3 : ℝ) ^ (-2 * γ * (k : ℝ)) * (∫ ω, vecNormSq (matVecMul (X ω)ᵀ η) ∂M.P.toMeasure) -
        cstar * Real.log 3| +
      |((d : ℝ) + 2) * (3 : ℝ) ^ (-2 * γ * (k : ℝ)) *
        (∫ ω, vecDot η (matVecMul (X ω)ᵀ η) ^ 2 ∂M.P.toMeasure) - cstar * Real.log 3| ≤
      C * ((3 : ℝ) ^ (-k) * Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) +
        (3 : ℝ) ^ (((k : ℝ) - (m : ℝ)) * (d : ℝ) / 2)) := by
  obtain ⟨C, hC, hUnit⟩ := one_shell_average_unit_contractions (d := d)
  obtain ⟨_, _, hAvg⟩ := one_shell_tensor_volume_average_moment (d := d)
  refine ⟨C, hC, ?_⟩
  intro γ cstar M hM hR k m hkm η hη U hU hUQ hU₀ hmargin X
  let c := (3 : ℝ) ^ (-γ * (k : ℝ))
  let V := (3 : ℝ) ^ (-k) • U
  obtain ⟨hV, hV₀, hVQ, hmarginV⟩ := covariance_scaled_interior k m U hU hUQ hU₀ hmargin
  have hmk : 0 ≤ m - k := sub_nonneg.mpr hkm
  let Y (ω : ℤ → ShellField d) := volumeAverageMat V (oneShellTensor 0 (m - k) (ω 0))
  have hX : Measurable X :=
    ((hAvg γ cstar M hM hR 0 m k hkm U hU hUQ hU₀ hmargin 2 (by norm_num)).1).comp
      (ShellField.measurable_shellCoordinate k)
  have hY : Measurable Y :=
    ((hAvg γ cstar M hM hR 0 (m - k) 0 hmk V hV hVQ hV₀ hmarginV 2 (by norm_num)).1).comp
      ShellField.measurable_zeroShellMap
  have hlaw : Measure.map (fun ω ↦ c • X ω) M.P.toMeasure = Measure.map Y M.P.toMeasure :=
    (one_shell_average_rescale M γ cstar hM m k hU hUQ).1
  have hdiam := (one_shell_average_rescale M γ cstar hM m k hU hUQ).2
  have hT := covariance_integral_homogeneous hX hY hlaw
    (fun a ↦ vecNormSq (matVecMul aᵀ η)) (by unfold vecNormSq vecDot matVecMul; fun_prop)
    (fun a ↦ covariance_normSq_smul_transpose c a η)
  have hQ := covariance_integral_homogeneous hX hY hlaw
    (fun a ↦ vecDot η (matVecMul aᵀ η) ^ 2) (by unfold vecDot matVecMul; fun_prop)
    (fun a ↦ covariance_quadratic_sq_smul_transpose c a η)
  have hc : c ^ 2 = (3 : ℝ) ^ (-2 * γ * (k : ℝ)) := by
    dsimp [c]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have htemp := hUnit γ cstar M hM hR (m - k) hmk V hV hVQ hV₀ hmarginV η hη
  change |(∫ ω, vecNormSq (matVecMul (Y ω)ᵀ η) ∂M.P.toMeasure) - cstar * Real.log 3| +
    |((d : ℝ) + 2) * (∫ ω, vecDot η (matVecMul (Y ω)ᵀ η) ^ 2 ∂M.P.toMeasure) -
      cstar * Real.log 3| ≤ _ at htemp
  have hexp : -(d : ℝ) * ((m - k : ℤ) : ℝ) / 2 = ((k : ℝ) - (m : ℝ)) * (d : ℝ) / 2 := by
    push_cast
    ring
  rw [← hT, ← hQ, hc, ← mul_assoc, hdiam, hexp] at htemp
  exact htemp

end AZCondensed
