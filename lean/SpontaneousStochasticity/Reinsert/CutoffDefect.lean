module

public import SpontaneousStochasticity.Composite.CutoffTileTransport
import SpontaneousStochasticity.Composite.DefectTiling
import SpontaneousStochasticity.Defect.DefectMeasurable
import Algsuperdiff.Section3.Observable.CutoffHomogenizationErrorRaw
import Algsuperdiff.Section3.Observable.CutoffHomogenizationErrorRepresentative
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Cutoff defect moments on the two radial comparison cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section3.Provider.BadEvents (homogenizationErrorOnCube_translateCutoffSample)
open scoped ENNReal

private theorem reinsertion_literal_cutoff_defect_aesm {d : ℕ} [NeZero d]
    (M : ABKModel d) (m : ℤ) (Q : Homogenization.TriadicCube d) (s : ℝ) (hs : 0 < s) :
    AEStronglyMeasurable (fun ω => HomogenizationErrorOnCube Q s .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix (Annealed.sigmaBar M m : ℝ)))
      (cutoffSampleLaw M).toMeasure := by
  let μ := (cutoffSampleLaw M).toMeasure
  let T := translateCutoffSample (triadicCubeShift Q)
  let σ := Annealed.sigmaBar M m
  have hT : MeasurePreserving T μ μ :=
    ⟨measurable_translateCutoffSample _, map_translateCutoffSample_cutoffSampleLaw M _⟩
  have hm := Observable.measurable_cutoffHomogenizationErrorRepresentative M m Q.scale (s := s) hs σ
  have ha : AEStronglyMeasurable (Observable.cutoffHomogenizationErrorRepresentative M m Q.scale (s := s) hs σ) μ :=
    hm.aestronglyMeasurable
  have he := Observable.cutoffHomogenizationErrorRaw_ae_eq_representative M m Q.scale (s := s) hs σ
  apply ((ha.congr he.symm).comp_measurePreserving hT).congr
  exact Filter.Eventually.of_forall fun ω => by
    change Observable.cutoffHomogenizationErrorRaw M m Q.scale s σ (T ω) = _
    rw [Observable.cutoffHomogenizationErrorRaw_characterization]
    exact (homogenizationErrorOnCube_translateCutoffSample M m Q s .infinity (.finite 2)
      (scalarMatrix σ.1) ω).symm

private theorem reinsertion_defect_norm_of_tiles {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (Q : Homogenization.TriadicCube d)
    (F : Ω → TriadicCoeffFamily d) (σ : {r : ℝ // 0 < r}) (n : ℕ) (hn : n ≤ 3)
    {p : ℝ} (hp : 1 ≤ p) {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (htil : ∀ ω, HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F ω) (scalarMatrix σ.1) ≤
      C * finsetSupReal (descendantsAtScale Q (Q.scale - (n : ℤ)))
        (fun W => HomogenizationErrorOnCube W (1 / 64) .infinity (.finite 2) (F ω) (scalarMatrix σ.1)))
    (hQ : AEStronglyMeasurable
      (fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F ω) (scalarMatrix σ.1)) μ)
    (hW : ∀ W ∈ descendantsAtScale Q (Q.scale - (n : ℤ)),
      eLpNorm (fun ω => HomogenizationErrorOnCube W (1 / 64) .infinity (.finite 2) (F ω) (scalarMatrix σ.1))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal K) :
    let E := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) (F ω) (scalarMatrix σ.1)
    MemLp E (ENNReal.ofReal p) μ ∧
      eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * ((3 : ℝ) ^ d) ^ (3 : ℕ) * K) := by
  intro E
  let T := descendantsAtScale Q (Q.scale - (n : ℤ))
  let D (W : Homogenization.TriadicCube d) (ω : Ω) :=
    HomogenizationErrorOnCube W (1 / 64) .infinity (.finite 2) (F ω) (scalarMatrix σ.1)
  have hD W ω : 0 ≤ D W ω := Defect.finiteCutoff_defect_nonneg W _ (by norm_num) _
  have hmajor (ω : Ω) : ‖E ω‖ ≤ C * ∑ W ∈ T, D W ω := by
    rw [Real.norm_of_nonneg (Defect.finiteCutoff_defect_nonneg Q _ (by norm_num) _)]
    refine (htil ω).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    apply finsetSupReal_le T (descendantsAtScale_nonempty Q (by omega))
    intro W h
    exact Finset.single_le_sum (fun R _ => hD R ω) h
  have hnorm : eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * ((3 : ℝ) ^ d) ^ (3 : ℕ) * K) := by
    calc
      _ ≤ eLpNorm ((C : ℝ) • ∑ W ∈ T, D W) (ENNReal.ofReal p) μ := by
        apply eLpNorm_mono_ae_real hQ
        exact Filter.Eventually.of_forall fun ω => by
          simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hmajor ω
      _ ≤ ENNReal.ofReal C * ∑ W ∈ T, ENNReal.ofReal K := by
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC.le]
        exact mul_le_mul_right ((eLpNorm_sum_le (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)).trans
            (Finset.sum_le_sum hW)) _
      _ ≤ _ := by
        have hcard : T.card ≤ (3 ^ d) ^ 3 := by
          dsimp only [T]
          rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega),
            show (Q.scale - (Q.scale - (n : ℤ))).toNat = n by omega, descendantsAtDepth_card]
          exact Nat.pow_le_pow_right (by positivity) hn
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (show 0 ≤ (T.card : ℝ) by positivity), ← ENNReal.ofReal_mul hC.le]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcard) hK) hC.le
  exact ⟨memLp_iff.mpr (hnorm.trans_lt ENNReal.ofReal_lt_top), hnorm⟩

/-- The order-1/32 cutoff defect on cubes one or three scales above the cutoff
has order-p moment of size √γ. Both orientations and all centers use the
same moment constant. -/
theorem reinsertion_radial_cutoff_defect_moments (d : ℕ) [NeZero d]
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 8 * γ₀ ≤ 1 / 512 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d) (k : ℤ) (negative : Bool),
          (k = m + 1 ∨ k = m + 3) →
          let M := cutoffABKModel P hP ν
          let μ := (cutoffSampleLaw M).toMeasure
          let T := if negative then negateCutoffSample ∘ translateCutoffSample z
            else translateCutoffSample z
          let E := fun ω => HomogenizationErrorOnCube (originCube d k) (1 / 32)
            .infinity (.finite 2) (coefficientCutoffTriadicCoeffFamily M m (T ω))
            (scalarMatrix (effectiveDiffusivity P hP m ν : ℝ))
          MemLp E (ENNReal.ofReal p) μ ∧
            eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  obtain ⟨γ₀, hg, hg', hmoment⟩ := Composite.cutoff_own_scale_defect_norm d cstar hcstar
  obtain ⟨B, hB, htil⟩ := Composite.cutoff_defect_tiling
    (u := 1 / 64) (v := 1 / 32) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨γ₀, hg, hg', ?_⟩
  intro p hp
  obtain ⟨L, hL, hLmom⟩ := hmoment p hp
  refine ⟨B * ((3 : ℝ) ^ d) ^ (3 : ℕ) * L, by positivity, ?_⟩
  intro γ hγ hsmall P hP m ν z k negative hk M μ T E
  let σ := Annealed.sigmaBar M m
  let S := originCube d k
  let n := (k - m).toNat
  have hn : n ≤ 3 := by rcases hk with h | h <;> simp [n, h]
  have hnm : S.scale - (n : ℤ) = m := by
    change k - ((k - m).toNat : ℤ) = m
    rcases hk with h | h <;> simp [h]
  have hT₁ : MeasurePreserving (translateCutoffSample z) μ μ :=
    ⟨measurable_translateCutoffSample z, map_translateCutoffSample_cutoffSampleLaw M z⟩
  have hT₂ : MeasurePreserving (negateCutoffSample (d := d)) μ μ :=
    ⟨measurable_negateCutoffSample, map_negateCutoffSample_cutoffSampleLaw M⟩
  have hT : MeasurePreserving T μ μ := by
    cases negative
    · exact hT₁
    · exact hT₂.comp hT₁
  have hS := reinsertion_literal_cutoff_defect_aesm M m S (1 / 32) (by norm_num)
  have htiles W (hW : W ∈ descendantsAtScale S (S.scale - (n : ℤ))) :
      eLpNorm (fun ω => HomogenizationErrorOnCube W (1 / 64) .infinity (.finite 2)
        (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ.1)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (L * Real.sqrt γ) := by
    have hm : W.scale = m := (descendant_scale_eq_of_mem_descendantsAtScale hW).trans hnm
    let s : {t : ℝ // 0 < t} := ⟨1 / 64, by norm_num⟩
    let Wshift := translateCutoffSample (triadicCubeShift W)
    have hWshift : MeasurePreserving Wshift μ μ :=
      ⟨measurable_translateCutoffSample _, map_translateCutoffSample_cutoffSampleLaw M _⟩
    have he := Composite.cutoff_tile_defect_ae_eq M W s
    dsimp only at he
    rw [hm] at he
    rw [eLpNorm_congr_ae he, eLpNorm_comp_measurePreserving
      (Observable.measurable_cutoffHomogenizationError M m s).aestronglyMeasurable hWshift]
    exact hLmom γ hγ hsmall P hP m ν (1 / 64) (by norm_num) (by norm_num)
  obtain ⟨hE, hnorm⟩ := reinsertion_defect_norm_of_tiles S (coefficientCutoffTriadicCoeffFamily M m)
    σ n hn hp hB (show 0 ≤ L * Real.sqrt γ by positivity) (fun ω => htil S n _ σ) hS htiles
  have hEq : E = (fun ω => HomogenizationErrorOnCube S (1 / 32) .infinity (.finite 2)
      (coefficientCutoffTriadicCoeffFamily M m ω) (scalarMatrix σ.1)) ∘ T := by
    funext ω
    dsimp only [E, S, Function.comp_apply, σ, M]
    rw [effectiveDiffusivity_eq_sigmaBar]
  rw [hEq]
  refine ⟨hE.comp_measurePreserving hT, ?_⟩
  rw [eLpNorm_comp_measurePreserving hE.aestronglyMeasurable hT]
  simpa only [mul_assoc] using hnorm

end SpontaneousStochasticity.Reinsert
