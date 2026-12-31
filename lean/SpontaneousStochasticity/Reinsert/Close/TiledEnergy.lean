module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Besov.Localization
import Homogenization.Geometry.TriadicCubeTranslation
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransportNorms
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Tiling a larger energy observation cube by base-scale windows -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Algsuperdiff.Section4.Support
open ZeroTraceNegativeNorm Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

private theorem reinsertion_cube_average_open {d : ℕ} (Q : TriadicCube d) (f : Vec d → ℝ) :
    volumeAverage (openCubeSet Q) f = cubeAverage Q f := by
  unfold volumeAverage cubeAverage
  rw [volume_openCubeSet_toReal, setIntegral_cubeSet_eq_setIntegral_openCubeSet]

private theorem reinsertion_normalized_energy_sq {d : ℕ} (ν σ : ℝ) (hνσ : 0 ≤ ν / σ)
    (Q : Set (Vec d)) (g : Vec d → Vec d) :
    (Energy.blockNormalizedEnergy ν σ Q g) ^ 2 =
      (ν / σ) * volumeAverage Q (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2) := by
  unfold Energy.blockNormalizedEnergy normalizedL2On
  have hn : 0 ≤ volumeAverage Q (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg (fun _ => sq_nonneg _))
  rw [mul_pow, Real.sq_sqrt hνσ, Real.sq_sqrt hn]

private theorem reinsertion_average_tiling_sq {d : ℕ} (g : Vec d → Vec d) (m : ℤ)
    (j : ℕ) (z : Vec d) (ν σ : ℝ) (hνσ : 0 ≤ ν / σ)
    (hi : IntegrableOn (fun x => ‖HilbertVec.ofVec (g x)‖ ^ 2) (openCube z ((3 : ℝ) ^ (m + (j : ℤ))))) :
    let Q := originCube d (m + (j : ℤ))
    let S := descendantsAtDepth Q j
    let D (x : Vec d) := Energy.blockNormalizedEnergy ν σ (openCube x ((3 : ℝ) ^ m)) g
    (Energy.blockNormalizedEnergy ν σ (openCube z ((3 : ℝ) ^ (m + (j : ℤ)))) g) ^ 2 =
      ((S.card : ℝ)⁻¹) * ∑ R ∈ S, D (z + triadicCubeShift R) ^ 2 := by
  intro Q S D
  let f (x : Vec d) := ‖HilbertVec.ofVec (g x)‖ ^ 2
  let f₀ (x : Vec d) := f (x + z)
  have he := openCube_eq_translateSet_originCube z (m + (j : ℤ))
  have hm := measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)
  rw [← he] at hm
  have hI : IntegrableOn f₀ (openCubeSet Q) := hm.integrable_comp_of_integrable hi
  have hI' := (integrableOn_cubeSet_iff_integrableOn_openCubeSet).2 hI
  have hpa : volumeAverage (openCube z ((3 : ℝ) ^ (m + (j : ℤ)))) f = cubeAverage Q f₀ := by
    rw [he]
    exact (normalizedSetAverage_translateSet z (openCubeSet Q) f).trans (reinsertion_cube_average_open Q f₀)
  rw [reinsertion_normalized_energy_sq ν σ hνσ, show volumeAverage _ _ = volumeAverage _ f from rfl,
    hpa, cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j f₀ hI']
  simp only [descendantsAverage, S, mul_left_comm (ν / σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  congr 1
  have hsc : R.scale = m := by
    have H := scale_eq_sub_of_mem_descendantsAtDepth hR
    change R.scale = m + (j : ℤ) - (j : ℤ) at H
    omega
  have hgeom : openCubeSet R = translateSet (triadicCubeShift R) (openCubeSet (originCube d m)) := by
    rw [openCubeSet_eq_translateSet_originCube_of_triadicCube R, hsc]
  rw [← reinsertion_cube_average_open, hgeom,
    show (volumeAverage (translateSet (triadicCubeShift R) (openCubeSet (originCube d m))) f₀) =
      volumeAverage (openCubeSet (originCube d m)) (fun x => f (x + (z + triadicCubeShift R))) by
        rw [Book.Ch01.volumeAverage_translateSet_eq_comp_addRight (triadicCubeShift R) (openCubeSet (originCube d m)) f₀]
        simp only [f₀, add_assoc, add_comm z (triadicCubeShift R)]]
  rw [← Book.Ch01.volumeAverage_translateSet_eq_comp_addRight (z + triadicCubeShift R) (openCubeSet (originCube d m)) f,
    ← openCube_eq_translateSet_originCube]
  change _ = (Energy.blockNormalizedEnergy ν σ
    (openCube (z + triadicCubeShift R) ((3 : ℝ) ^ m)) g) ^ 2
  rw [reinsertion_normalized_energy_sq ν σ hνσ]

/-- An order-eight bound on each base-scale window gives the same order
on an enlarged window. The constant is the finite number of tiles. -/
theorem reinsertion_tiled_energy_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m : ℤ) (j : ℕ) (z : Vec d) (ν σ : ℝ) (hνσ : 0 ≤ ν / σ)
    (g : Ω → Vec d → Vec d) (C : ℝ≥0∞) :
    let Q := openCube z ((3 : ℝ) ^ (m + (j : ℤ)))
    let D (x : Vec d) ω := Energy.blockNormalizedEnergy ν σ (openCube x ((3 : ℝ) ^ m)) (g ω)
    let E := fun ω => Energy.blockNormalizedEnergy ν σ Q (g ω)
    (∀ᵐ ω ∂μ, IntegrableOn (fun x => ‖HilbertVec.ofVec (g ω x)‖ ^ 2) Q) →
    AEMeasurable E μ →
    (∀ x : Vec d, MemLp (D x) 8 μ ∧ eLpNorm (D x) 8 μ ≤ C) →
    let S := descendantsAtDepth (originCube d (m + (j : ℤ))) j
    MemLp E 8 μ ∧ eLpNorm E 8 μ ≤ (S.card : ℝ≥0∞) * C := by
  classical
  intro Q D E hI hE hD S
  let F (R : TriadicCube d) := D (z + triadicCubeShift R)
  let W := ∑ R ∈ S, F R
  have hWf : W = fun ω => ∑ R ∈ S, F R ω := by funext ω; simp only [W, Finset.sum_apply]
  have hW : MemLp W 8 μ := by
    rw [hWf]
    exact memLp_finsetSum (f := F) S (fun R _ => (hD _).1)
  have hpos (x : Vec d) (ω : Ω) : 0 ≤ D x ω :=
    mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hpt : ∀ᵐ ω ∂μ, ‖E ω‖ ≤ ‖W ω‖ := by
    filter_upwards [hI] with ω hi
    have hsq := reinsertion_average_tiling_sq (g ω) m j z ν σ hνσ hi
    have hE₀ : 0 ≤ E ω := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
    have hW₀ : 0 ≤ W ω := by
      rw [show W ω = ∑ R ∈ S, F R ω by simp only [W, Finset.sum_apply]]
      exact Finset.sum_nonneg fun R _ => hpos _ _
    have hc : (1 : ℝ) ≤ S.card := by
      exact_mod_cast Finset.one_le_card.mpr (descendantsAtDepth_nonempty _ _)
    have hSqSum : ∑ R ∈ S, (F R ω) ^ 2 ≤ (∑ R ∈ S, F R ω) ^ 2 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert R s hRs hs =>
        rw [Finset.sum_insert hRs, Finset.sum_insert hRs]
        have hcross := mul_nonneg (hpos (z + triadicCubeShift R) ω)
          (Finset.sum_nonneg (s := s) fun J _ => hpos (z + triadicCubeShift J) ω)
        change 0 ≤ F R ω * ∑ J ∈ s, F J ω at hcross
        nlinarith only [hs, hcross]
    have hSq : (E ω) ^ 2 ≤ (W ω) ^ 2 := by
      rw [show E ω ^ 2 = _ from hsq, show W ω = ∑ R ∈ S, F R ω by simp only [W, Finset.sum_apply]]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ((inv_le_one₀ (zero_lt_one.trans_le hc)).2 hc)).trans hSqSum
    simpa only [Real.norm_of_nonneg hE₀, Real.norm_of_nonneg hW₀] using
      (le_of_sq_le_sq hSq hW₀)
  have hn := eLpNorm_mono_ae (p := 8) hE.aestronglyMeasurable hpt
  refine ⟨memLp_iff.mpr (hn.trans_lt hW.eLpNorm_lt_top), hn.trans ?_⟩
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_le_sum (s := S) (fun R _ => (hD (z + triadicCubeShift R)).2)

end SpontaneousStochasticity.Reinsert
