module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
public import Algsuperdiff.Section3.Observable.CutoffMultiscaleEllipticity
import AnomalousScaling.Prelim.Pullback.Environment
import Algsuperdiff.Section3.Provider.BadEvents.LambdaTransfer

/-! # Cutoff observables in the frame of a rotated cube -/

public section

open MeasureTheory Homogenization Homogenization.Book
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Cutoff
open scoped ENNReal

namespace AnomalousScaling.Prelim

variable {d : ℕ}

/-- A change of frame maps the whole sequence law to the convergent carrier, and all cutoff
fields pull back on a single full-measure event. -/
theorem exists_homogFrameSample (M : ABKModel d) (hM : IsRotationInvariant M)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    ∃ T : ShellSeq d → CutoffSample d,
      MeasurePreserving T M.P.toMeasure (cutoffSampleLaw M).toMeasure ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ L : ℤ,
          (coefficientCutoff M.nu L (T ω)).toFun =
            rigidPull R x (coeffField M.nu L ω).toFun := by
  have hf : MeasurePreserving (envPull R x) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull R x, map_envPull M hM hR x⟩
  have he : MeasurableEmbedding (Subtype.val : CutoffSample d → ShellSeq d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_lowerTailGoodSet d)
  obtain ⟨ω₀, hω₀⟩ := (ae_lowerTailGood M).exists
  obtain ⟨S, hS, hSid⟩ := he.exists_measurable_extend
    (measurable_id : Measurable (id : CutoffSample d → CutoffSample d))
    (fun _ ↦ ⟨⟨ω₀, hω₀⟩⟩)
  have hSm : MeasurePreserving S M.P.toMeasure (cutoffSampleLaw M).toMeasure := by
    refine ⟨hS, ?_⟩
    rw [← map_cutoffSampleLaw_val M, Measure.map_map hS he.measurable, hSid, Measure.map_id]
  refine ⟨S ∘ envPull R x, hSm.comp hf, ?_⟩
  filter_upwards [hf.quasiMeasurePreserving.ae (ae_lowerTailGood M)] with ω hω L
  have h : S (envPull R x ω) = ⟨envPull R x ω, hω⟩ :=
    congrFun hSid (⟨envPull R x ω, hω⟩ : CutoffSample d)
  change (coefficientCutoff M.nu L (S (envPull R x ω))).toFun = _
  rw [h, rigidPull_coeffField hR, coeffField, dite_eq_left hω]

/-- The pullback identity identifies the whole coarse-graining family with the literal cutoff
family, including at the scale of the large cube when it differs from the cutoff scale. -/
theorem cutoffFamilyOn_homogFrame (M : ABKModel d) (m L : ℤ) (ω : CutoffSample d)
    {R : Mat d} {x : Vec d} {a : CoeffField d}
    (h : (coefficientCutoff M.nu L ω).toFun = rigidPull R x a) :
    IsFamilyOn (coefficientCutoffTriadicCoeffFamily M L ω) m (rigidPull R x a) := by
  have he : ((coefficientCutoffTriadicCoeffFamily M L ω).coeffOn (originCube d m)).toCoeffField =
      (coefficientCutoff M.nu L ω).toFun :=
    coefficientCutoffCoeffOn_toCoeffField M L ω (originCube d m)
  rw [IsFamilyOn, he, h]

/-- The ABK random variable agrees almost surely with the error on the specified rotated cube. -/
theorem ae_cutoffHomogenizationError_homogFrame [NeZero d] (M : ABKModel d) (m : ℤ)
    (s : {s : ℝ // 0 < s}) {R : Mat d} {x : Vec d} {T : ShellSeq d → CutoffSample d}
    (hT : MeasurePreserving T M.P.toMeasure (cutoffSampleLaw M).toMeasure)
    (hframe : ∀ᵐ ω ∂M.P.toMeasure, ∀ L : ℤ,
      (coefficientCutoff M.nu L (T ω)).toFun = rigidPull R x (coeffField M.nu L ω).toFun) :
    ∀ᵐ ω ∂M.P.toMeasure,
      Observable.cutoffHomogenizationError M m s (T ω) =
        homogErrorS s R x m (coeffField M.nu m ω).toFun (Annealed.sigmaBar M m) := by
  filter_upwards [hframe, hT.quasiMeasurePreserving.ae
    (Observable.cutoffHomogenizationError_ae_eq_homogenizationErrorOnCube M m s)]
    with ω hω he
  rw [homogErrorS, homogError_eq (cutoffFamilyOn_homogFrame M m m (T ω) (hω m))]
  exact he

/-- The inverse coarse ellipticity on the specified rotated cube agrees almost surely with the
ABK observable, simultaneously for every cutoff. -/
theorem ae_cutoffLowerEllipticityInv_homogFrame [NeZero d] (M : ABKModel d) (m : ℤ)
    (t : ℝ) (ht : 0 < t) (q : CoarseEllipticityExponent)
    {R : Mat d} {x : Vec d} {T : ShellSeq d → CutoffSample d}
    (hframe : ∀ᵐ ω ∂M.P.toMeasure, ∀ L : ℤ,
      (coefficientCutoff M.nu L (T ω)).toFun = rigidPull R x (coeffField M.nu L ω).toFun) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ L : ℤ,
      Observable.cutoffLowerEllipticityInv M m L t ht q (T ω) =
        (lowerEllipticity t q.1 R x m (coeffField M.nu L ω).toFun)⁻¹ := by
  filter_upwards [hframe] with ω hω L
  rw [lowerEllipticity_eq (cutoffFamilyOn_homogFrame M m L (T ω) (hω L)),
    Observable.cutoffLowerEllipticityInv_eq_literal]
  rw [← Provider.BadEvents.cubeLowerEllipticityInvLiteral_inv_eq_lambdaSq M
    (originCube d m) L t q (T ω), inv_inv]
  rfl

/-- Weak Orlicz bounds depend only on the distribution of a measurable random variable. -/
theorem homogFrame_isBigOWith_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T μ μ')
    {Ψ : ℝ → ℝ} {Y : Ω' → ℝ} {A : ℝ} (hY : Measurable Y)
    (h : IndependentSums.IsBigOWith μ' Ψ Y A) :
    IndependentSums.IsBigOWith μ Ψ (Y ∘ T) A := by
  intro u hu
  have hs : MeasurableSet (IndependentSums.upperTailEvent Y (A * u)) :=
    measurableSet_lt measurable_const hY
  change μ.real (T ⁻¹' IndependentSums.upperTailEvent Y (A * u)) ≤ _
  rw [measureReal_def, ← Measure.map_apply hT.measurable hs, hT.map_eq]
  exact h hu

end AnomalousScaling.Prelim
