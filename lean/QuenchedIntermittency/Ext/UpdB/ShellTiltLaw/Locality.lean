module

public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.Locality
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Law
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Pullback.Independence
import Mathlib.Probability.Independence.Integration
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.MeanField
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Means

/-! # Locality of the shells under the tilted law

Steps D2(b) and D5.1 of `sections/13-bshells.tex`. Observations which read each shell `k` on two sets
at distance `√d 3^k`, one of which is at that distance from the tilted cubes of the shell, are
independent under `P̃`. An observation which reads every shell at that distance from the tilted cubes
has the same probability under `P̃` and under the model law. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

/-- The two sets are at distance at least `δ`. -/
@[expose] def FarSets (δ : ℝ) (U V : Set (Vec d)) : Prop := ∀ x ∈ U, ∀ y ∈ V, δ ≤ vecNorm (x - y)

theorem FarSets.symm {δ : ℝ} {U V : Set (Vec d)} (h : FarSets δ U V) : FarSets δ V U :=
  fun x hx y hy ↦ by
    have h1 : vecNorm (x - y) = vecNorm (y - x) := by
      rw [← neg_sub]
      exact norm_neg (WithLp.toLp 2 (y - x))
    rw [h1]
    exact h y hy x hx

/-- The union of the tilted cubes of the shell `k`, which is empty if the shell is not tilted. -/
@[expose] def tiltedSet (Z : Finset (Fin d → ℤ)) (S : Finset ℤ) (k : ℤ) : Set (Vec d) :=
  {x | k ∈ S ∧ ((3 : ℝ) ^ k)⁻¹ • x ∈ siteUnion Z}

theorem measurableSet_tiltedSet (Z : Finset (Fin d → ℤ)) (S : Finset ℤ) (k : ℤ) :
    MeasurableSet (tiltedSet Z S k) :=
  (MeasurableSet.const _).inter (measurable_const_smul _ (measurableSet_siteUnion Z))

/-- Step D2(b), with the constant `√d`: if `U` is far from `V` and from the tilted cubes, then the
values of the tilted shell on `U` and on `V` are independent. -/
theorem indep_fieldSigma_shellTilt (hs : PointRangeDependence M) (hA : ∀ z ∈ Z, IsTiltMatrix (A z))
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUV : FarSets (Real.sqrt d) U V) (hUZ : FarSets (Real.sqrt d) U (siteUnion Z)) :
    Indep (fieldSigma U) (fieldSigma V) (shellTilt M β Z A) := by
  have hprob := isProbabilityMeasure_shellTilt hs hA hβ hβ₁
  have hW := hV.union (measurableSet_siteUnion Z)
  have hind := indep_fieldSigma hs hU hW fun x hx y hy ↦ hy.elim (hUV x hx y) (hUZ x hx y)
  refine (Indep_iff _ _ _).2 fun E F hE hF ↦ ?_
  have hE0 := shellTilt_apply_eq_of_far hs hA hβ hβ₁ hU (fun x hx z hz y hy ↦
    hUZ x hx y (mem_siteUnion.2 ⟨z, hz, hy⟩)) hE
  have hEm := fieldSigma_le U _ hE
  have hFm := fieldSigma_le V _ hF
  have hD : Measurable[fieldSigma (V ∪ siteUnion Z)] fun j ↦ ENNReal.ofReal (tiltDensity M β Z A j) :=
    ENNReal.measurable_ofReal.comp ((measurable_tiltDensity_fieldSigma M β Z A).mono
      (fieldSigma_mono Set.subset_union_right) le_rfl)
  have hF' : MeasurableSet[fieldSigma (V ∪ siteUnion Z)] F :=
    fieldSigma_mono Set.subset_union_left _ hF
  have hG : Measurable[fieldSigma (V ∪ siteUnion Z)]
      (F.indicator fun j ↦ ENNReal.ofReal (tiltDensity M β Z A j)) := hD.indicator hF'
  have h1 : Measurable[fieldSigma U] (E.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    measurable_const.indicator hE
  have h2 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (fieldSigma_le _) (fieldSigma_le _) hind h1 hG
  have h3 : (fun j ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) j *
      F.indicator (fun j ↦ ENNReal.ofReal (tiltDensity M β Z A j)) j) =
      (E ∩ F).indicator fun j ↦ ENNReal.ofReal (tiltDensity M β Z A j) := by
    funext j
    by_cases hE' : j ∈ E <;> by_cases hF'' : j ∈ F <;> simp [hE', hF'']
  rw [h3, lintegral_indicator (hEm.inter hFm), lintegral_indicator hFm, lintegral_indicator hEm,
    setLIntegral_one] at h2
  rw [hE0, ShellTilt.shellTilt, withDensity_apply _ (hEm.inter hFm), withDensity_apply _ hFm, h2]

/-- The values of one shell on two far sets, one of which is far from the tilted cubes. -/
private theorem indep_shellValues_stackTilt [NeZero d] {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) (k : ℤ)
    {U V : Set (Vec d)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUV : FarSets (Real.sqrt d * 3 ^ k) U V) (hUZ : FarSets (Real.sqrt d * 3 ^ k) U (tiltedSet Z S k)) :
    Indep (shellValues U) (shellValues V) ((stackTilt M β Z A S).map fun ω ↦ ω k) := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  let N (ω : ℤ → ShellField d) := normalizedShell M.gamma k 0 (ω k)
  have hN : Measurable N := measurable_normalizedCoord M k
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = if k ∈ S then Z else ∅ := ⟨_, rfl⟩
  have hZm {z : Fin d → ℤ} (hz : z ∈ Z') : k ∈ S ∧ z ∈ Z := by
    rw [hZ'] at hz
    split_ifs at hz with h
    · exact ⟨h, hz⟩
    · simp at hz
  have hlaw : (stackTilt M β Z A S).map N = shellTilt M β Z' A :=
    hZ' ▸ map_normalizedCoord_stackTilt hM.2.2 hA hβ hβ₁ S k
  have hg : Measurable (scaledField (d := d) M.gamma k 0) :=
    (ShellField.measurable_translate _).comp (ShellField.continuous_rescale _ _).measurable
  have hmap : (stackTilt M β Z A S).map (fun ω ↦ ω k) =
      (shellTilt M β Z' A).map (scaledField M.gamma k 0) := by
    rw [← hlaw, Measure.map_map hg hN]
    exact congrArg (Measure.map · (stackTilt M β Z A S)) (funext fun ω : ℤ → ShellField d ↦
      (scaledField_normalizedShell M.gamma k (ω k)).symm)
  let D (x : Vec d) : Vec d := (3 : ℝ) ^ k • x
  have hD : Measurable D := measurable_const_smul _
  have hle (W : Set (Vec d)) : (shellValues W).comap (scaledField M.gamma k 0) ≤ fieldSigma (D ⁻¹' W) := by
    rw [shellValues, MeasurableSpace.comap_iSup]
    refine iSup_le fun x ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hx ↦ ?_
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    have hx' : ((3 : ℝ) ^ k)⁻¹ • (x - 0) ∈ D ⁻¹' W := by
      simpa only [D, Set.mem_preimage, sub_zero, smul_inv_smul₀ h3.ne'] using hx
    have he : (fun j : ShellField d ↦ j x) ∘ scaledField M.gamma k 0 =
        fun j ↦ (3 : ℝ) ^ (M.gamma * k) • j (((3 : ℝ) ^ k)⁻¹ • (x - 0)) :=
      funext fun j ↦ scaledField_apply _ _ _ _ _
    rw [he]
    refine @measurable_pi_iff _ _ _ (fieldSigma _) _ _ |>.2 fun a ↦
      @measurable_pi_iff _ _ _ (fieldSigma _) _ _ |>.2 fun b ↦ ?_
    exact (measurable_eval_fieldSigma hx' a b).const_mul _
  have hfar {W W' : Set (Vec d)} (h : FarSets (Real.sqrt d * 3 ^ k) W W') :
      FarSets (Real.sqrt d) (D ⁻¹' W) (D ⁻¹' W') := fun x hx y hy ↦ by
    have h1 := h _ hx _ hy
    rw [← smul_sub, Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos h3, mul_comm] at h1
    exact le_of_mul_le_mul_left h1 h3
  rw [hmap]
  refine (Algsuperdiff.Probability.indep_comap_iff_indep_map hg.aemeasurable
    (shellValues_le _) (shellValues_le _)).1 ?_
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (indep_fieldSigma_shellTilt hM.2.2
    (fun z hz ↦ hA z (hZm hz).2) hβ hβ₁ (hD hU) (hD hV) (hfar hUV) fun x hx y hy ↦ ?_) (hle V)) (hle U)
  obtain ⟨z, hz, hy⟩ := mem_siteUnion.1 hy
  refine hfar hUZ x hx y ⟨(hZm hz).1, ?_⟩
  rw [inv_smul_smul₀ h3.ne']
  exact mem_siteUnion.2 ⟨z, (hZm hz).2, hy⟩

/-- **Independence under the tilted law.** Two observations are independent under `P̃`, together with
their completions by the null sets of the model law, if they read each shell `k` on sets `U k`, `V k`
at distance `√d 3^k`, one of which is at this distance from the tilted cubes of the shell. -/
theorem indep_shellObs_stackTilt [NeZero d] {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ)
    {U V : ℤ → Set (Vec d)} (hU : ∀ k, MeasurableSet (U k)) (hV : ∀ k, MeasurableSet (V k))
    (hUV : ∀ k, FarSets (Real.sqrt d * 3 ^ k) (U k) (V k))
    (hZ : ∀ k, FarSets (Real.sqrt d * 3 ^ k) (U k) (tiltedSet Z S k) ∨
      FarSets (Real.sqrt d * 3 ^ k) (V k) (tiltedSet Z S k)) :
    Indep (completion M.P.toMeasure (shellObs U)) (completion M.P.toMeasure (shellObs V))
      (stackTilt M β Z A S) := by
  obtain ⟨hprob, hind, -, -⟩ := stackTilt_spec hM.2.2 hA hβ hβ₁ S
  refine indep_completion_of_ac (stackTilt_absolutelyContinuous M β Z A S) ?_
  exact Algsuperdiff.Probability.indep_iSup_of_indep_of_iIndep hind.iIndep
    (fun k ↦ (measurable_pi_apply k).comap_le) (fun k ↦ MeasurableSpace.comap_mono (shellValues_le _))
    (fun k ↦ MeasurableSpace.comap_mono (shellValues_le _)) fun k ↦
    (Algsuperdiff.Probability.indep_comap_iff_indep_map (measurable_pi_apply k).aemeasurable
      (shellValues_le _) (shellValues_le _)).2 <| (hZ k).elim
        (indep_shellValues_stackTilt hM hA hβ hβ₁ S k (hU k) (hV k) (hUV k))
        fun h ↦ (indep_shellValues_stackTilt hM hA hβ hβ₁ S k (hV k) (hU k) (hUV k).symm h).symm

theorem stackTilt_empty (M : ABKModel d) (β : ℝ) (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d) :
    stackTilt M β Z A ∅ = M.P.toMeasure := by
  simp [stackTilt, stackDensity]

/-- **Observations far from the tilt.** An event which reads each shell `k` at distance `√d 3^k` from
the tilted cubes of this shell has the same probability under `P̃` and under the model law. -/
theorem stackTilt_apply_eq_of_far [NeZero d] {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ)
    {U : ℤ → Set (Vec d)} (hU : ∀ k, MeasurableSet (U k))
    (hUZ : ∀ k, FarSets (Real.sqrt d * 3 ^ k) (U k) (tiltedSet Z S k)) {E : Set (ℤ → ShellField d)}
    (hE : MeasurableSet[completion M.P.toMeasure (shellObs U)] E) :
    stackTilt M β Z A S E = M.P.toMeasure E := by
  have hprob := isProbabilityMeasure_stackTilt hM.2.2 hA hβ hβ₁ S
  obtain ⟨F, hF, hEF⟩ := completion_le_eventuallyMeasurableSpace (shellObs U) M.P.toMeasure E hE
  rw [measure_congr ((stackTilt_absolutelyContinuous M β Z A S).ae_le hEF), measure_congr hEF]
  have hempty (k : ℤ) : tiltedSet Z ∅ k = ∅ := by simp [tiltedSet]
  have hind := indep_shellObs_stackTilt hM hA hβ hβ₁ ∅ hU (measurableSet_tiltedSet Z S) hUZ
    fun k ↦ .inl fun x _ y hy ↦ by rw [hempty] at hy; exact hy.elim
  rw [stackTilt_empty] at hind
  have hD : Measurable[shellObs (tiltedSet Z S)]
      fun ω ↦ ENNReal.ofReal (stackDensity M β Z A S ω) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_fun_prod S fun k hk ↦ ?_)
    suffices h : Measurable[(shellValues (tiltedSet Z S k)).comap fun ω ↦ ω k]
        fun ω : ℤ → ShellField d ↦ tiltDensity M β Z A (normalizedShell M.gamma k 0 (ω k)) from
      h.mono (comap_le_shellObs _ k) le_rfl
    refine Measurable.comp (g := fun j ↦ tiltDensity M β Z A (normalizedShell M.gamma k 0 j)) ?_
      (comap_measurable _)
    refine (measurable_tiltDensity_fieldSigma M β Z A).comp ?_
    refine measurable_iff_comap_le.2 ?_
    rw [fieldSigma, MeasurableSpace.comap_iSup]
    refine iSup_le fun x ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hx ↦ ?_
    rw [MeasurableSpace.comap_comp]
    refine measurable_iff_comap_le.1 ?_
    have he : (fun j : ShellField d ↦ j x) ∘ normalizedShell M.gamma k 0 =
        fun j ↦ ((3 : ℝ) ^ (M.gamma * k))⁻¹ • j (0 + (3 : ℝ) ^ k • x) :=
      funext fun j ↦ normalizedShell_apply _ _ _ _ _
    have hx' : 0 + (3 : ℝ) ^ k • x ∈ tiltedSet Z S k := by
      refine ⟨hk, ?_⟩
      rwa [zero_add, inv_smul_smul₀ (by positivity)]
    rw [he]
    refine @measurable_pi_iff _ _ _ (shellValues _) _ _ |>.2 fun a ↦
      @measurable_pi_iff _ _ _ (shellValues _) _ _ |>.2 fun b ↦ ?_
    exact (((measurable_pi_apply b).comp (measurable_pi_apply a)).comp
      (measurable_eval_shellValues hx')).const_mul _
  have hle {W : ℤ → Set (Vec d)} : shellObs W ≤ completion M.P.toMeasure (shellObs W) := le_sup_left
  have h1 : Measurable[shellObs U] (F.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hF
  have h2 := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (shellObs_le _) (shellObs_le _) (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hle) hle)
    h1 hD
  have hFm := shellObs_le U _ hF
  have h3 : ∫⁻ ω, ENNReal.ofReal (stackDensity M β Z A S ω) ∂M.P.toMeasure = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact hprob.measure_univ
  rw [h3, mul_one, lintegral_indicator hFm, setLIntegral_one] at h2
  rw [stackTilt, withDensity_apply _ hFm, ← lintegral_indicator hFm, ← h2]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ F <;> simp [hω]

end QuenchedIntermittency.ShellTiltLaw
