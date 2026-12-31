module

public import MatrixChaos.Frozen.Defs.compSigma
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Measurable null sets lie in `compSigma`

`compSigma P W s t` contains every measurable `P`-null set, hence every measurable function that
is almost surely equal to a `compSigma`-measurable one (the modifications on a null set cost
nothing). -/

public section

open MeasureTheory

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {W : NNReal → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {s t : NNReal}

/-- A measurable `P`-null set is `compSigma`-measurable. -/
theorem measurableSet_compSigma_of_null {A : Set Ω} (hA : MeasurableSet A) (h0 : P A = 0) :
    MeasurableSet[compSigma P W s t] A :=
  le_sup_right (a := ⨆ u ∈ Set.Icc s t, ⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => W u ω x - W s ω x) inferInstance)
    _ (MeasurableSpace.measurableSet_generateFrom ⟨hA, h0⟩)

/-- A measurable function a.s. equal to a `compSigma`-measurable one is `compSigma`-measurable. -/
theorem measurable_compSigma_of_ae_eq {β : Type*} [MeasurableSpace β] {f g : Ω → β}
    (hg : Measurable g) (hf : Measurable[compSigma P W s t] f) (h : f =ᵐ[P] g) :
    Measurable[compSigma P W s t] g := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hN : MeasurableSet[compSigma P W s t] N := measurableSet_compSigma_of_null hNm hN0
  intro B hB
  have : g ⁻¹' B = (f ⁻¹' B ∩ Nᶜ) ∪ (g ⁻¹' B ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have : f ω = g ω := by_contra fun hne => hω (hsub hne)
      simp [hω, this]
  rw [this]
  exact (hf hB |>.inter hN.compl).union
    (measurableSet_compSigma_of_null (W := W) (s := s) (t := t) ((hg hB).inter hNm)
      (measure_mono_null Set.inter_subset_right hN0))
