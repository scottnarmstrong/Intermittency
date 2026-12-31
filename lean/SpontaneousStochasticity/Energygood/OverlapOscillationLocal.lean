module

public import SpontaneousStochasticity.Energygood.OverlapGeometry
public import Homogenization.Besov.Positive.ExactOverlap
public import Homogenization.Sobolev.H1.Definitions
import Algsuperdiff.Section4.Provider.ExcessDecay.NegNormToL2
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS.ZeroTraceValue
import Homogenization.Sobolev.H1.Translation
import Homogenization.Sobolev.Fractional.AssemblyPieces
import Homogenization.Sobolev.Foundations.CubeBesovPoincare
import Homogenization.Multiscale.OverlapLp

/-! # Negative-gradient Poincaré on a single overlap cube -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book MeasureTheory
open scoped ENNReal

private theorem overlap_cubeVolume_eq {d : ℕ} (S : TriadicCube d) :
    ScalarOverlap.cubeVolume S = cubeVolume (originCube d (S.scale + 1)) := by
  rw [ScalarOverlap.cubeVolume, ScalarOverlap.scaleFactor, cubeVolume_eq_scaleFactor_pow,
    cubeScaleFactor_originCube, cubeScaleFactor, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
    zpow_one, mul_comm (3 : ℝ)]

private theorem overlap_openCubeSet_eq_translate {d : ℕ} (S : TriadicCube d) :
    ScalarOverlap.openCubeSet S =
      translateSet (triadicCubeShift S) (openCubeSet (originCube d (S.scale + 1))) := by
  ext x
  rw [mem_translateSet_iff_sub_mem, mem_openCubeSet_originCube_iff]
  change (∀ i, ((S.index i : ℝ) - 3 / 2) * (3 : ℝ) ^ S.scale < x i ∧
      x i < ((S.index i : ℝ) + 3 / 2) * (3 : ℝ) ^ S.scale) ↔ _
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  simp only [Pi.sub_apply, triadicCubeShift, cubeScaleFactor]
  constructor <;> intro hx i <;> have H := hx i <;>
    exact ⟨by linarith only [H.1], by linarith only [H.2]⟩

/-- Translation takes the normalized origin measure to the normalized overlap measure. -/
theorem block_overlap_normalizedMeasure_translate {d : ℕ} (S : TriadicCube d) :
    MeasurePreserving (fun x => x + triadicCubeShift S)
      (normalizedCubeMeasure (originCube d (S.scale + 1))) (ScalarOverlap.normalizedCubeMeasure S) := by
  let R := originCube d (S.scale + 1)
  have h := measurePreserving_addRight_restrict_translateSet (triadicCubeShift S) (cubeSet R)
  have hm := h.measurable
  refine ⟨hm, ?_⟩
  rw [normalizedCubeMeasure, cubeMeasure, Measure.map_smul, h.map_eq,
    ScalarOverlap.normalizedCubeMeasure, ScalarOverlap.cubeMeasure, overlap_cubeVolume_eq,
    block_overlap_cubeSet_eq_translate]
  exact hm.aemeasurable

private theorem overlap_localOscillation_translate {d : ℕ} (S : TriadicCube d)
    {u : Vec d → ℝ} (hu : Integrable u (ScalarOverlap.normalizedCubeMeasure S))
    (hmem : MemLp u 2 (ScalarOverlap.normalizedCubeMeasure S)) :
    exactOverlapLocalOscillation S 2 u hu =
      ENNReal.ofReal (cubeLpNorm (originCube d (S.scale + 1)) 2
        (cubeFluctuation (originCube d (S.scale + 1)) (fun x => u (x + triadicCubeShift S)))) := by
  let R := originCube d (S.scale + 1)
  let z := triadicCubeShift S
  let w := fun x => u (x + z)
  have hμ := block_overlap_normalizedMeasure_translate S
  have hm : exactOverlapLocalMean S u hu = cubeAverage R w := by
    rw [exactOverlapLocalMean_eq, cubeAverage_eq_integral_normalizedCubeMeasure]
    exact (hμ.integral_comp (Homeomorph.addRight z).measurableEmbedding u).symm
  have hshift : MemLp w 2 (normalizedCubeMeasure R) := hmem.comp_measurePreserving hμ
  have hfl : MemLp (cubeFluctuation R w) 2 (normalizedCubeMeasure R) :=
    hshift.sub (memLp_const _)
  rw [exactOverlapLocalOscillation_eq, hm, cubeLpNorm, ENNReal.ofReal_toReal hfl.eLpNorm_ne_top]
  exact (eLpNorm_comp_measurePreserving (p := 2)
    (hmem.sub (memLp_const (cubeAverage R w))).aestronglyMeasurable hμ).symm

/-- The order-1/4 scaled negative norm controls a single overlap cube's
centered fluctuation. Its center and coefficient scale are literal. -/
theorem exists_block_overlap_local_fluctuation {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q S : TriadicCube d) (j : ℕ)
      (hS : S ∈ ScalarOverlap.centersAtDepth Q j) (u : H1Function (openCubeSet Q))
      (hu : ExactOverlapIntegrable Q u.toFun),
      let R := originCube d (S.scale + 1)
      let w := fun x => u.grad (x + triadicCubeShift S)
      exactOverlapLocalOscillation S 2 u.toFun (hu.overlap j S hS) ≤
        ENNReal.ofReal (C * cubeScaleFactor R * cubeBesovNegativeVectorSeminormTwo R (1 / 4) w) := by
  let A := Ch01.Legacy.fullVectorPoincareConstant (originCube d 0)
  let C := max 1 (A * (3 : ℝ) ^ ((d : ℝ) + 1) *
    ((d : ℝ) * Real.sqrt ((1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹)))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro Q S j hS u hu R w
  let z := triadicCubeShift S
  let V := ScalarOverlap.openCubeSet S
  let hV : IsOpen V := ScalarOverlap.isOpen_openCubeSet S
  let hVsub : V ⊆ openCubeSet Q := ScalarOverlap.openCubeSet_subset_openCubeSet_of_mem_centersAtDepth hS
  have hSet : V = translateSet z (openCubeSet R) := overlap_openCubeSet_eq_translate S
  let : IsFiniteMeasure (volumeMeasureOn V) := isFiniteMeasure_restrict.mpr
    ((measure_mono (ScalarOverlap.openCubeSet_subset_cubeSet S)).trans_lt
      (ScalarOverlap.volume_cubeSet_lt_top S)).ne
  let v : H1Function (openCubeSet R) := ((u.restrict hV hVsub).castDomain hSet).untranslate z
  have hv : v.toFun = fun x => u.toFun (x + z) := by
    funext x
    simp [v, H1Function.untranslate_toFun, H1Function.restrict]
  have hg : v.grad = w := by
    funext x
    simp [v, w, z, H1Function.untranslate_grad, H1Function.restrict]
  have hm : MemLp u.toFun 2 (ScalarOverlap.normalizedCubeMeasure S) :=
    Gagliardo.memLp_overlap_of_memLp u.memL2_normalizedCubeMeasure hS
  rw [overlap_localOscillation_translate S (hu.overlap j S hS) hm, ← hv]
  apply ENNReal.ofReal_le_ofReal
  have hp := Homogenization.Book.Ch03.cubeBesovScaleWeight_one_mul_cubeLpNorm_fluctuation_le_grad_negativeBesovTwo
    R (t := 1 / 8) v (by norm_num) (by norm_num)
  rw [hg, show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num] at hp
  have hA : Ch01.Legacy.fullVectorPoincareConstant R = A := by
    change fullVectorPoincareCubeConstant R = fullVectorPoincareCubeConstant (originCube d 0)
    rw [fullVectorPoincareCubeConstant_eq_dimensionConstant,
      fullVectorPoincareCubeConstant_eq_dimensionConstant]
  have hweight : cubeBesovScaleWeight 1 R = (cubeScaleFactor R)⁻¹ := by
    rw [cubeBesovScaleWeight, Real.rpow_neg_one]
  have hn : 0 ≤ cubeBesovNegativeVectorSeminormTwo R (1 / 4) w := by
    rw [← hg]
    exact cubeBesovNegativeVectorSeminormTwo_nonneg_of_memLp R (by norm_num) v.grad
      (MemLp.of_eval v.grad_memL2_normalizedCubeMeasure)
  rw [hweight, hA, inv_mul_le_iff₀ (by unfold cubeScaleFactor; positivity : 0 < cubeScaleFactor R)] at hp
  refine hp.trans ?_
  have hC : A * (3 : ℝ) ^ ((d : ℝ) + 1) *
      ((d : ℝ) * Real.sqrt ((1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹)) ≤ C := le_max_right _ _
  rw [show -2 * ((1 / 2 : ℝ) - 1 / 8) = -(3 / 4 : ℝ) by norm_num]
  have hR : 0 ≤ cubeScaleFactor R := by unfold cubeScaleFactor; positivity
  calc
    _ = (A * (3 : ℝ) ^ ((d : ℝ) + 1) *
        ((d : ℝ) * Real.sqrt ((1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹))) *
          cubeScaleFactor R * cubeBesovNegativeVectorSeminormTwo R (1 / 4) w := by
            rw [Real.rpow_eq_pow]
            ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hR) hn

end SpontaneousStochasticity.Energygood
