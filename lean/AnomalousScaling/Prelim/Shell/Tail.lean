module

public import AnomalousScaling.Common.SubGaussian.Lemma
public import AnomalousScaling.Model.Core.Cubes
public import AnomalousScaling.Model.Core.Model
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section3.Cutoff.LawTransport

/-!
# Local Gaussian control of the zero shell

The proof of AZ Lemma 5.9(a), line 510, uses stationarity and the J2 tail
on a fixed finite cover of each enlarged cell.
-/

public section

open Homogenization MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling.Prelim.Shell

open AnomalousScaling.SubGaussian

private theorem psi2Norm_translatedJ2_le_two {d : ℕ} (M : ABKModel d) (y : Vec d) :
    psi2Norm (fun ω ↦ ShellField.j2Observable d (ShellField.translate y (ω 0)))
      M.P.toMeasure ≤ 2 := by
  let f := ShellField.j2Observable d
  let g := f ∘ ShellField.translate y
  have hf : Measurable f := ShellField.j2Observable_measurable d
  have hg : Measurable g := hf.comp (ShellField.measurable_translate y)
  have he : Measure.map (fun ω : ℤ → ShellField d ↦ g (ω 0)) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦ f (ω 0)) M.P.toMeasure := by
    change Measure.map (g ∘ (fun ω : ℤ → ShellField d ↦ ω 0)) M.P.toMeasure =
      Measure.map (f ∘ (fun ω : ℤ → ShellField d ↦ ω 0)) M.P.toMeasure
    rw [← Measure.map_map hg ShellField.measurable_zeroShellMap,
      ← Measure.map_map hf ShellField.measurable_zeroShellMap]
    exact Cutoff.map_zeroObservable_translate_eq M y f hf
  have hgm : Measurable fun ω : ℤ → ShellField d ↦ g (ω 0) :=
    hg.comp ShellField.measurable_zeroShellMap
  have hfm : Measurable fun ω : ℤ → ShellField d ↦ f (ω 0) :=
    hf.comp ShellField.measurable_zeroShellMap
  refine psi2Norm_le_two_of_gaussian_tail hgm.aestronglyMeasurable
    fun t ht ↦ ?_
  have hS : MeasurableSet {v : ℝ | t < v} := measurableSet_lt measurable_const measurable_id
  change M.P.toMeasure {ω : ℤ → ShellField d | t < ‖g (ω 0)‖} ≤ _
  rw [show {ω : ℤ → ShellField d | t < ‖g (ω 0)‖} = (fun ω ↦ g (ω 0)) ⁻¹' {v | t < v} from
    Set.ext fun ω ↦ by
      change t < ‖g (ω 0)‖ ↔ t < g (ω 0)
      have hnon : 0 ≤ g (ω 0) := ShellField.j2Observable_nonneg _ _
      rw [Real.norm_of_nonneg hnon]]
  rw [← Measure.map_apply hgm hS, he, Measure.map_apply hfm hS]
  exact M.J2.gaussian_tail t ht

private theorem mem_cube_iff_coord {d : ℕ} {y x : Vec d} {l : ℤ} :
    x ∈ AnomalousScaling.cube y l ↔ ∀ i, |x i - y i| < (1 / 2) * (3 : ℝ) ^ l := by
  rw [AnomalousScaling.cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, abs_lt, neg_mul]
  constructor <;> intro h i <;> simpa only [sub_eq_neg_add] using h i

private theorem exists_unitCube_cover_point {d : ℕ} {z x : Vec d}
    (hx : x ∈ AnomalousScaling.cube z 1) :
    ∃ a : Fin d → Fin 4, x ∈ AnomalousScaling.cube (fun i ↦ z i + (3 / 4) * (a i).val - 9 / 8) 0 := by
  have h (i : Fin d) : ∃ a : Fin 4, |x i - (z i + (3 / 4) * a.val - 9 / 8)| < 1 / 2 := by
    have hi := abs_lt.1 (mem_cube_iff_coord.1 hx i)
    rw [zpow_one] at hi
    by_cases h₁ : x i - z i < -3 / 4
    · refine ⟨0, abs_lt.2 ?_⟩
      norm_num
      constructor <;> linarith only [hi.1, h₁]
    by_cases h₂ : x i - z i < 0
    · refine ⟨1, abs_lt.2 ?_⟩
      norm_num
      constructor <;> linarith only [h₁, h₂]
    by_cases h₃ : x i - z i < 3 / 4
    · refine ⟨2, abs_lt.2 ?_⟩
      norm_num
      constructor <;> linarith only [h₂, h₃]
    · refine ⟨3, abs_lt.2 ?_⟩
      norm_num
      constructor <;> linarith only [hi.2, h₃]
  choose a ha using h
  exact ⟨a, mem_cube_iff_coord.2 fun i ↦ by simpa only [zpow_zero, mul_one] using ha i⟩

/-- On an enlarged unit cell, the value and first derivative of the zero shell
have a common measurable majorant with a dimension-only `ψ₂` bound. -/
theorem exists_shellZero_cellGauge {d : ℕ} [NeZero d] (M : ABKModel d) (z : Vec d) :
    ∃ χ : (ℤ → ShellField d) → ℝ, Measurable χ ∧ (∀ ω, 0 ≤ χ ω) ∧
      psi2Norm χ M.P.toMeasure ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ d) ∧
      ∀ ω x, x ∈ AnomalousScaling.cube z 1 →
        Book.Ch02.matrixOperatorNorm (ω 0 x) +
          ShellField.matrixDerivativeNorm (ShellField.deriv (ω 0) x) ≤ χ ω := by
  classical
  let y (a : Fin d → Fin 4) : Vec d := fun i ↦ z i + (3 / 4) * (a i).val - 9 / 8
  let X (a : Fin d → Fin 4) (ω : ℤ → ShellField d) :=
    ShellField.j2Observable d (ShellField.translate (y a) (ω 0))
  have hm (a) : Measurable (X a) := (ShellField.j2Observable_measurable d).comp
    ((ShellField.measurable_translate _).comp (measurable_pi_apply 0))
  have hn (a) (ω) : 0 ≤ X a ω := ShellField.j2Observable_nonneg _ _
  refine ⟨fun ω ↦ ∑ a, X a ω, Finset.measurable_fun_sum _ fun a _ ↦ hm a,
    fun ω ↦ Finset.sum_nonneg fun a _ ↦ hn a ω, ?_, ?_⟩
  · have hh := psi2Norm_sum_le (μ := M.P.toMeasure) (X := X) Finset.univ
      (fun a _ ↦ (hm a).aestronglyMeasurable)
    refine hh.trans ((Finset.sum_le_sum fun a _ ↦ psi2Norm_translatedJ2_le_two M (y a)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← ENNReal.ofReal_natCast, Nat.cast_pow, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
    norm_num
  · intro ω x hx
    obtain ⟨a, ha⟩ := exists_unitCube_cover_point hx
    have hxa : x - y a ∈ openCubeSet (originCube d 0) := by
      change x ∈ AnomalousScaling.cube (y a) 0 at ha
      rw [AnomalousScaling.cube, Set.mem_vadd_set_iff_neg_vadd_mem] at ha
      simpa only [vadd_eq_add, sub_eq_neg_add] using ha
    let j := ShellField.translate (y a) (ω 0)
    have hval := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm j ⟨x - y a, hxa⟩
    have hder := Provider.Stream.matrixDerivativeNorm_deriv_le_unitCubeDerivNorm j hxa
    change Book.Ch02.matrixOperatorNorm (ShellField.translate (y a) (ω 0) (x - y a)) ≤ _ at hval
    change ShellField.matrixDerivativeNorm
      (ShellField.deriv (ShellField.translate (y a) (ω 0)) (x - y a)) ≤ _ at hder
    rw [ShellField.translate_apply, sub_add_cancel] at hval
    rw [ShellField.translate_deriv, sub_add_cancel] at hder
    have hdim : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hs : 1 ≤ √(d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdim
    calc
      _ ≤ ShellField.unitCubeValueNorm j + ShellField.unitCubeDerivNorm j :=
        add_le_add hval hder
      _ ≤ X a ω := by
        change _ ≤ ShellField.j2Observable d j
        rw [ShellField.j2Observable]
        exact (add_le_add (le_refl _) (le_mul_of_one_le_left
          (ShellField.unitCubeDerivNorm_nonneg _) hs)).trans
            (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (ShellField.unitCubeSecondDerivNorm_nonneg _)))
      _ ≤ ∑ a, X a ω := Finset.single_le_sum (fun a _ ↦ hn a ω) (Finset.mem_univ _)

end AnomalousScaling.Prelim.Shell
