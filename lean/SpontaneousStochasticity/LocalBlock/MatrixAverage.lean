module

public import SpontaneousStochasticity.LocalBlock.BadAverage
import SpontaneousStochasticity.Fourth.Average
import SpontaneousStochasticity.CoarseObservables.LocalCutoff
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Entrywise fourth-moment concentration of cell matrices -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions

/-- Translated matrix observables on one separated color class have
independent entries across cells, with a common distribution for each
entry. The resulting fourth-moment estimate is in the operator norm. -/
theorem localBlock_matrixColorAverage_le {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {ι : Type*} [Fintype ι] (i₀ : ι) (m : ℤ) {R : ℝ} (hR : 0 < R) (z : ι → Vec d)
    (hsep : Pairwise fun i j =>
      ∀ ⦃x y⦄, x ∈ openCube (z i) R → y ∈ openCube (z j) R →
        Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y))
    (M : ShellSequence d → Mat d)
    (hM : @Measurable _ _ (Shell.lowerSigma m (openCube 0 R)) _ M)
    (h4 : ∀ a b, MemLp (fun ω => M ω a b) 4 P.toMeasure)
    {K : ℝ} (hK : ∀ a b, lpNorm (fun ω => M ω a b) 4 P.toMeasure ≤ K) :
    let T := fun i => ShellField.translateSequence (z i)
    let B : Mat d := fun a b => ∫ ω, M ω a b ∂P.toMeasure
    let C : ShellSequence d → Mat d := fun ω a b =>
      (∑ i, M (T i ω) a b) / (Fintype.card ι : ℝ)
    lpNorm (fun ω => matrixOperatorNorm (C ω)) 4 P.toMeasure ≤
      matrixOperatorNorm B + (d : ℝ) ^ 2 *
        (3 * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) * K) := by
  intro T B C
  let W := openCube (0 : Vec d) R
  let V (i : ι) := openCube (z i) R
  have hTm (i : ι) : @Measurable _ _ (Shell.lowerSigma m (V i)) (Shell.lowerSigma m W) (T i) := by
    have hh := localBlock_translate_lowerSigma m W (z i)
    rwa [CoarseObservables.localCutoff_translate_openCube, zero_add] at hh
  have hSa : iIndep (fun i => Shell.lowerSigma m (V i)) P.toMeasure := by
    apply Shell.iIndep_lowerSigma_of_separated hP m V _ hsep
    intro i
    change MeasurableSet (openCube (z i) R)
    rw [Classical.openCube_eq_supBall _ hR]
    exact measurableSet_ball
  have hTp (i : ι) : MeasurePreserving (T i) P.toMeasure P.toMeasure :=
    Shell.measurePreserving_translate hP (z i)
  let Y (a b : Fin d) (ω : ShellSequence d) := M ω a b
  let E (a b : Fin d) (ω : ShellSequence d) := C ω a b - B a b
  have hE (a b : Fin d) : MemLp (E a b) 4 P.toMeasure := by
    have hsum := memLp_finsetSum (s := Finset.univ) (f := fun i => Y a b ∘ T i)
      (fun i _ => (h4 a b).comp_measurePreserving (hTp i))
    have hh := MemLp.sub (hsum.const_mul (Fintype.card ι : ℝ)⁻¹) (memLp_const (B a b))
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun ω => ?_) hh
    simp only [E, C, Pi.sub_apply, Function.comp_apply, Y]
    ring
  have hFluc (a b : Fin d) : lpNorm (E a b) 4 P.toMeasure ≤
      3 * (Fintype.card ι : ℝ) ^ (-(1 / 2) : ℝ) * K := by
    let f := Y a b
    let X (i : ι) := f ∘ T i
    have hf : @Measurable _ ℝ (Shell.lowerSigma m W) _ f :=
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hM)
    have hfa : Measurable f := hf.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
    have hI : iIndepFun X P.toMeasure :=
      (iIndepFun_iff_iIndep (fun _ => inferInstance) X P.toMeasure).2
        (iIndep_of_iIndep_of_le hSa fun i => (hf.comp (hTm i)).comap_le)
    have hID (i : ι) : IdentDistrib (X i) f P.toMeasure P.toMeasure := by
      refine ⟨(hfa.comp (hTp i).measurable).aemeasurable, hfa.aemeasurable, ?_⟩
      change Measure.map (f ∘ T i) P.toMeasure = _
      rw [← Measure.map_map hfa (hTp i).measurable, (hTp i).map_eq]
    have h₄ : MemLp (X i₀) 4 P.toMeasure := (h4 a b).comp_measurePreserving (hTp i₀)
    have h := Fourth.iid_fourth_average_le X i₀ hI
      (fun i => (hID i).trans (hID i₀).symm) h₄
    have hNorm := congrArg ENNReal.toReal ((hID i₀).eLpNorm_eq (p := 4))
    rw [toReal_eLpNorm, toReal_eLpNorm, show f = Y a b from rfl] at hNorm
    rw [(hID i₀).integral_eq, hNorm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hK a b) (by positivity))
  let J : Fin d × Fin d → ShellSequence d → ℝ := fun p ω => |E p.1 p.2 ω|
  have hJ (p : Fin d × Fin d) : MemLp (J p) 4 P.toMeasure :=
    (hE p.1 p.2).norm
  have hNL (p : Fin d × Fin d) : lpNorm (J p) 4 P.toMeasure = lpNorm (E p.1 p.2) 4 P.toMeasure := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    congr 1
    exact eLpNorm_norm _ (hE p.1 p.2).aestronglyMeasurable
  let Z : ShellSequence d → ℝ := ∑ p, J p
  have hZ : MemLp Z 4 P.toMeasure := by
    have he : Z = fun ω => ∑ p, J p ω := funext fun _ => Finset.sum_apply _ _ _
    rw [he]
    exact memLp_finsetSum Finset.univ (fun p _ => hJ p)
  have hC : ∀ ω, ‖matrixOperatorNorm (C ω)‖ ≤ matrixOperatorNorm B + Z ω := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixOperatorNorm_nonneg _)]
    have hh := matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries (C ω) B
    simpa only [Z, Finset.sum_apply, Fintype.sum_prod_type, J, E] using hh
  have hBm : MemLp (fun _ : ShellSequence d => matrixOperatorNorm B) 4 P.toMeasure :=
    memLp_const _
  calc
    _ ≤ lpNorm ((fun _ => matrixOperatorNorm B) + Z) 4 P.toMeasure :=
      lpNorm_mono_real (hBm.add hZ) hC
    _ ≤ lpNorm (fun _ : ShellSequence d => matrixOperatorNorm B) 4 P.toMeasure +
        lpNorm Z 4 P.toMeasure := lpNorm_add_le hBm (by norm_num)
    _ ≤ _ := by
      have hsum := lpNorm_sum_le (s := Finset.univ) (fun p _ => hJ p) (by norm_num)
      have hbound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d × Fin d)))
        (fun p _ => (hNL p).trans_le (hFluc p.1 p.2))
      have hreal := hsum.trans hbound
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, ← pow_two] at hreal
      push_cast at hreal
      have hc : lpNorm (fun _ : ShellSequence d => matrixOperatorNorm B) 4 P.toMeasure =
          matrixOperatorNorm B := by
        rw [← toReal_eLpNorm, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P.toMeasure)]
        simp [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (matrixOperatorNorm_nonneg B),
          matrixOperatorNorm_nonneg B]
      rw [hc]
      exact add_le_add_right hreal _

end SpontaneousStochasticity.LocalBlock
