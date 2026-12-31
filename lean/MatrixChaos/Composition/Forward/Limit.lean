module

public import MatrixChaos.Composition.Forward.Partition
public import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Common.Law.NullSets
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Partition independence and time-band measurability for forward limits -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : ℝ≥0 → ℝ} {s t : ℝ≥0}

/-- Convergence along the dyadic schemes determines the limit along every partition. -/
theorem tendsto_flowEuler_forward_of_dyadic (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) {L : Ω → EuclideanSpace ℝ (Fin d)}
    (hL : Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - L ω) 2 P) atTop (𝓝 0))
    {ι : Type} (l : Filter ι) (π : ι → List ℝ≥0)
    (hπ : ∀ᶠ n in l, IsFlowPartition s t (π n))
    (hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun ω => flowEuler (fun u ω y => -W u ω y) (fun u _ => Real.sqrt (g u)) (π n) ω x - L ω)
      2 P) l (𝓝 0) := by
  let V : ℝ≥0 → Ω → E d → E d := fun u ω y => -W u ω y
  let κ : ℝ≥0 → ℝ := fun u => Real.sqrt (g u)
  let b : ℝ≥0 → ℝ≥0 → ℝ := fun u _ => κ u
  have hb (a a' : ℝ≥0) (haa' : a ≤ a') : ∃ τ ∈ Icc a a', b a a' = κ τ :=
    ⟨a, ⟨le_rfl, haa'⟩, rfl⟩
  obtain ⟨L', _, hL'⟩ := flowDriver_exists_limit (hW.isFlowDriver_forward hd hQ s t)
    (Real.continuous_sqrt.comp hg) hb le_rfl hst le_rfl x
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hν (n : ℕ) : IsFlowPartition s t (gridOn s t (2 ^ n)) :=
    isFlowPartition_gridOn hst (by positivity)
  have hdy := (hL' 2 le_rfl).2 atTop (fun n => gridOn s t (2 ^ n)) (.of_forall hν)
    (tendsto_mesh_gridOn hpow s t)
  have hdy' : Tendsto (fun n : ℕ => eLpNorm
      (fun ω => compEulerFlow W g s t (2 ^ n) ω x - L' ω) 2 P) atTop (𝓝 0) := by
    refine hdy.congr fun n => ?_
    rw [compEulerFlow_eq_flowEuler _ _ _ _ _ (by positivity)]
    norm_cast
  have he := tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hdy')
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL)
  refine ((hL' 2 le_rfl).2 l π hπ hmesh).congr fun n => ?_
  exact eLpNorm_congr_ae (he.mono fun ω hω => congrArg (fun z => flowEuler V b (π n) ω x - z) hω)

omit [IsProbabilityMeasure P] in
/-- An ambient measurable limit in measure of band-measurable random variables is measurable
for the band augmented by the ambient null sets. -/
theorem measurable_compSigma_of_tendstoInMeasure
    {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (hW : IsCompNoise P W Q)
    {F : ℕ → Ω → G} {L : Ω → G} (hF : ∀ n, Measurable[compSigma P W s t] (F n))
    (hL : Measurable L) (hlim : TendstoInMeasure P F atTop L) :
    Measurable[compSigma P W s t] L := by
  obtain ⟨ns, _, hns⟩ := hlim.exists_seq_tendsto_ae
  let L' (ω : Ω) := limUnder atTop (fun n => F (ns n) ω)
  have hL' : Measurable[compSigma P W s t] L' := by
    let : MeasurableSpace Ω := compSigma P W s t
    exact (StronglyMeasurable.limUnder (l := atTop) fun n => (hF (ns n)).stronglyMeasurable).measurable
  have he : L =ᵐ[P] L' := hns.mono fun ω hω => hω.limUnder_eq.symm
  have hle : compSigma P W s t ≤ mΩ := by
    refine sup_le (iSup_le fun u => iSup_le fun _ => iSup_le fun x => ?_)
      (MeasurableSpace.generateFrom_le fun A hA => hA.1)
    exact ((hW.measurable u x).sub (hW.measurable s x)).comap_le
  exact (measurable_sup_nullSets_of_ae_eq hle hL hL' he).mono
    (sup_le le_rfl (by exact le_sup_right)) le_rfl

end MatrixChaos
