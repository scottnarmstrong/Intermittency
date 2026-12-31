module

public import MatrixChaos.Composition.Instance.Driver
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Common.RandomPoint.Freezing
import MatrixChaos.Composition.Forward.Freezing
import MatrixChaos.Composition.Kunita.Forward.Adapted
import MatrixChaos.Composition.Moments.Freeze

/-! # Moments of the step of the flow at a point known before the step

The field `y ↦ φ_{u,u'}(y) - y + c (W_{u'}(y) - W_u(y))` is measurable for the noise band `[u, u']`,
hence independent of `𝓕_{s,u}`, and continuous in `y`; so its `m`-th moment at a point `Y` measurable
for `𝓕_{s,u}` is bounded by the uniform bound of its moments at fixed points (freezing,
`sections/07-pf-composition.tex:3`; third clause of Proposition 3.3(i)).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Freezing the step of the flow.** If `E ‖φ_{u,u'}(y) - y + c (W_{u'}(y) - W_u(y))‖^m ≤ w` for every
`y`, the same holds at a point `Y` measurable for `𝓕_{s,u}`. -/
theorem compFlow_lintegral_step_pow_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hφ : IsCompFlow P W g φ) {s u u' : ℝ≥0}
    (huu' : u ≤ u') (c : ℝ) {m : ℕ} {w : ℝ≥0∞}
    (hw : ∀ y, ∫⁻ ω, ‖φ u u' ω y - y + c • (W u' ω y - W u ω y)‖ₑ ^ m ∂P ≤ w)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[compSigma P W s u] Y) :
    ∫⁻ ω, ‖φ u u' ω (Y ω) - Y ω + c • (W u' ω (Y ω) - W u ω (Y ω))‖ₑ ^ m ∂P ≤ w := by
  have hdrv := hW.isFlowDriver_forward hd hQ u u'
  have h𝒢 : compSigma P W s u ≤ mΩ := (hW.isFlowDriver_forward hd hQ s u).le u
  have hband : ∀ y, Measurable[compSigma P W u u']
      fun ω => φ u u' ω y - y + c • (W u' ω y - W u ω y) := fun y => by
    have h1 := compFlow_measurable_compSigma hd hQ hW hφ huu' y
    have h2 := (hdrv.measurable_increment (a := u) (a' := u') (r := u') ⟨le_rfl, huu'⟩
      ⟨huu', le_rfl⟩ le_rfl y).neg
    have e : (fun ω => W u' ω y - W u ω y) = -fun ω => -W u' ω y - -W u ω y := by
      funext ω
      simp only [Pi.neg_apply]
      abel
    rw [← e] at h2
    exact (h1.sub_const y).add (h2.const_smul c)
  have hAm : ∀ y, Measurable fun ω => φ u u' ω y - y + c • (W u' ω y - W u ω y) := fun y =>
    (hband y).mono (hdrv.le u') le_rfl
  have hAc : ∀ ω, Continuous fun y => φ u u' ω y - y + c • (W u' ω y - W u ω y) := fun ω =>
    (((hφ.diffeo u u' huu' ω).1.continuous.sub continuous_id).add
      (((hW.smooth u' ω).continuous.sub (hW.smooth u ω).continuous).const_smul c))
  have hind : Indep (⨆ y, MeasurableSpace.comap
      (fun ω => φ u u' ω y - y + c • (W u' ω y - W u ω y)) inferInstance) (compSigma P W s u) P :=
    indep_of_indep_of_le_left (hW.indep_compSigma_bands s u u') (iSup_le fun y => (hband y).comap_le)
  have key := randomPoint_lintegral_enorm_pow_le (P := P) h𝒢
    (A := fun ω y => φ u u' ω y - y + c • (W u' ω y - W u ω y)) hAc hAm hind (m := m)
    (w := fun _ => w) hw hY (H := fun _ => 1) measurable_const
  simpa using key

end MatrixChaos
