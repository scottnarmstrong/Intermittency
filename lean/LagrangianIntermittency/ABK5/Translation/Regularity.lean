module

public import AnomalousScaling.Exports.LagrangianP2

/-!
# Translation covariance of the localized regularity

Superdiffusion proves `localizedError M n y ω = localizedError M n 0 (τ_y ω)` (public
`localizedError_eq_translateCutoffSample`) but only for the error half.  This file proves the
analogue for `localizedRegularity` (ABK26 (5.17), the translation rule for `Q`; `07:84–90`).

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Support/LocalizedTranslation.lean`
(route: the Dirichlet solutions and the normalized forcing class are moved between `y + □_n` and
`□_n`; for the regularity one adds the transport of the continuous representatives and of the Hölder
gauge).
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Algsuperdiff.Frozen.Assumptions Homogenization
  MeasureTheory

namespace LagrangianIntermittency.ABK5

variable {d : ℕ}

/-- Translations of the cutoff sample compose: `τ_z τ_w ω = τ_{z+w} ω`. -/
theorem liabkloc_translateCutoffSample_add (z w : Vec d) (omega : Cutoff.CutoffSample d) :
    Cutoff.translateCutoffSample z (Cutoff.translateCutoffSample w omega) =
      Cutoff.translateCutoffSample (z + w) omega := by
  apply Subtype.ext
  funext k
  apply ShellField.ext
  intro x
  simp [ShellField.translateSequence_apply, ShellField.translate_apply, add_assoc]

private theorem cubeSetAt_zero (n : ℤ) :
    cubeSetAt (0 : Vec d) n = openCubeSet (originCube d n) := by
  ext x
  simp [cubeSetAt]

/-- The origin-centred reading of a witness on `y + □_n`. -/
private noncomputable def toOrigin (n : ℤ) (y : Vec d) (u : H1Function (cubeSetAt y n)) :
    H1Function (cubeSetAt (0 : Vec d) n) :=
  castH1 (cubeSetAt_zero n).symm (originPullback y n u)

/-- The witness on `y + □_n` obtained from one on the origin cube. -/
private noncomputable def fromOrigin (n : ℤ) (y : Vec d) (u : H1Function (cubeSetAt (0 : Vec d) n)) :
    H1Function (cubeSetAt y n) :=
  translateSolution y n (castH1 (cubeSetAt_zero n) u)

private theorem originPullback_zero (n : ℤ) (u : H1Function (cubeSetAt (0 : Vec d) n)) :
    originPullback 0 n u = castH1 (cubeSetAt_zero n) u := by
  apply h1Function_ext <;> funext x <;> simp [originPullback]

private theorem originPullback_toOrigin (n : ℤ) (y : Vec d) (u : H1Function (cubeSetAt y n)) :
    originPullback 0 n (toOrigin n y u) = originPullback y n u := by
  apply h1Function_ext <;> funext x <;> simp [originPullback, toOrigin]

private theorem originPullback_fromOrigin (n : ℤ) (y : Vec d)
    (u : H1Function (cubeSetAt (0 : Vec d) n)) :
    originPullback y n (fromOrigin n y u) = castH1 (cubeSetAt_zero n) u :=
  originPullback_translateSolution y n (castH1 (cubeSetAt_zero n) u)

private theorem normalizedForceAt_translate_iff (n : ℤ) (y : Vec d) (g : Vec d → Vec d) :
    NormalizedForceAt y n g ↔ NormalizedForceAt 0 n (fun x => g (y + x)) := by
  rw [normalizedForceAt_def, normalizedForceAt_def, cubeSetAt_zero]
  constructor
  · exact holderSeminormBoundOn_originCube_of_cubeSetAt
  · intro h x hx z hz
    have hx' : x - y ∈ openCubeSet (originCube d n) := mem_cubeSetAt_iff.1 hx
    have hz' : z - y ∈ openCubeSet (originCube d n) := mem_cubeSetAt_iff.1 hz
    simpa [add_comm] using h (x - y) hx' (z - y) hz'

private theorem toOrigin_solution (M : ABKModel d) (n : ℤ) (y : Vec d)
    (omega : Cutoff.CutoffSample d) {g : Vec d → Vec d} {u : H1Function (cubeSetAt y n)}
    (hu : IsDirichletSolutionAt ((Cutoff.coefficientCutoff M.nu n omega).toCoeffField) y n u g) :
    IsDirichletSolutionAt
      ((Cutoff.coefficientCutoff M.nu n (Cutoff.translateCutoffSample y omega)).toCoeffField)
      0 n (toOrigin n y u) (fun x => g (y + x)) := by
  rw [isDirichletSolutionAt_iff_origin]
  have hu' := (isDirichletSolutionAt_iff_origin
    ((Cutoff.coefficientCutoff M.nu n omega).toCoeffField) y n u g).1 hu
  rw [originPullback_toOrigin, ← coefficientCutoff_add_eq_translateCutoffSample]
  simpa only [zero_add] using hu'

private theorem fromOrigin_solution (M : ABKModel d) (n : ℤ) (y : Vec d)
    (omega : Cutoff.CutoffSample d) {g : Vec d → Vec d}
    {u : H1Function (cubeSetAt (0 : Vec d) n)}
    (hu : IsDirichletSolutionAt
      ((Cutoff.coefficientCutoff M.nu n (Cutoff.translateCutoffSample y omega)).toCoeffField)
      0 n u g) :
    IsDirichletSolutionAt ((Cutoff.coefficientCutoff M.nu n omega).toCoeffField) y n
      (fromOrigin n y u) (fun x => g (x - y)) := by
  rw [isDirichletSolutionAt_iff_origin, originPullback_fromOrigin]
  have hu' := (isDirichletSolutionAt_iff_origin
    ((Cutoff.coefficientCutoff M.nu n (Cutoff.translateCutoffSample y omega)).toCoeffField)
    0 n u g).1 hu
  rw [originPullback_zero] at hu'
  rw [coefficientCutoff_add_eq_translateCutoffSample]
  simpa [add_comm] using! hu'

/-- The regularity functional of a witness `u` on `y + □_n`: the infimum over the continuous
representatives (the inner term of `localizedRegularity`). -/
private noncomputable def regOf (c : ENNReal) (y : Vec d) (n : ℤ) (u : H1Function (cubeSetAt y n)) :
    ENNReal :=
  ⨅ r : Vec d → ℝ, ⨅ _ : IsCubeRepresentative y n u r,
    c * holderSeminormOn (cubeSetAt y n) (1 / 2) r

private theorem isCubeRepresentative_shift {y : Vec d} {n : ℤ} {u : H1Function (cubeSetAt y n)}
    {u0 : H1Function (cubeSetAt (0 : Vec d) n)} (h : ∀ x, u0.toFun x = u.toFun (x + y))
    {r : Vec d → ℝ} (hr : IsCubeRepresentative 0 n u0 r) :
    IsCubeRepresentative y n u (fun x => r (x - y)) := by
  have hS := cubeSetAt_eq_translateSet y n
  have hr1 : r =ᵐ[volume.restrict (openCubeSet (originCube d n))] u0.toFun := by
    simpa only [cubeSetAt_zero] using hr.1
  have hr2 : ContinuousOn r (openCubeSet (originCube d n)) := by
    simpa only [cubeSetAt_zero] using hr.2
  have hae := (measurePreserving_subRight_restrict_translateSet y
    (openCubeSet (originCube d n))).quasiMeasurePreserving.ae_eq_comp hr1
  rw [← hS] at hae
  refine ⟨?_, ?_⟩
  · refine hae.trans (Filter.Eventually.of_forall fun x => ?_)
    simp [h]
  · refine hr2.comp (continuousOn_id.sub continuousOn_const) fun x hx => ?_
    simpa [mem_cubeSetAt_iff] using hx

private theorem isCubeRepresentative_shift' {y : Vec d} {n : ℤ} {u : H1Function (cubeSetAt y n)}
    {u0 : H1Function (cubeSetAt (0 : Vec d) n)} (h : ∀ x, u0.toFun x = u.toFun (x + y))
    {r : Vec d → ℝ} (hr : IsCubeRepresentative y n u r) :
    IsCubeRepresentative 0 n u0 (fun x => r (x + y)) := by
  have hS := cubeSetAt_eq_translateSet y n
  have hr1 : r =ᵐ[volume.restrict (translateSet y (openCubeSet (originCube d n)))] u.toFun := by
    simpa only [hS] using hr.1
  have hr2 : ContinuousOn r (translateSet y (openCubeSet (originCube d n))) := by
    simpa only [hS] using hr.2
  have hae := (measurePreserving_addRight_restrict_translateSet y
    (openCubeSet (originCube d n))).quasiMeasurePreserving.ae_eq_comp hr1
  rw [← cubeSetAt_zero] at hae
  refine ⟨hae.trans (Filter.Eventually.of_forall fun x => ?_), ?_⟩
  · simp [h]
  · refine (cubeSetAt_zero n ▸ hr2).comp (continuousOn_id.add continuousOn_const) fun x hx => ?_
    simpa [mem_translateSet_iff_sub_mem] using hx

private theorem regOf_le {c : ENNReal} {y : Vec d} {n : ℤ} {u : H1Function (cubeSetAt y n)}
    {u0 : H1Function (cubeSetAt (0 : Vec d) n)} (h : ∀ x, u0.toFun x = u.toFun (x + y)) :
    regOf c y n u ≤ regOf c 0 n u0 := by
  refine le_iInf fun r => le_iInf fun hr => ?_
  refine iInf_le_of_le (fun x => r (x - y)) (iInf_le_of_le (isCubeRepresentative_shift h hr) ?_)
  rw [holderSeminormOn_cubeSetAt_eq y n, holderSeminormOn_cubeSetAt_eq 0 n]
  simp [add_comm]

/-- The regularity functional only sees the witness through its shifted values. -/
private theorem regOf_eq {c : ENNReal} {y : Vec d} {n : ℤ} {u : H1Function (cubeSetAt y n)}
    {u0 : H1Function (cubeSetAt (0 : Vec d) n)} (h : ∀ x, u0.toFun x = u.toFun (x + y)) :
    regOf c y n u = regOf c 0 n u0 := by
  refine le_antisymm (regOf_le h) (le_iInf fun r => le_iInf fun hr => ?_)
  refine iInf_le_of_le (fun x => r (x + y)) (iInf_le_of_le (isCubeRepresentative_shift' h hr) ?_)
  rw [holderSeminormOn_cubeSetAt_eq y n, holderSeminormOn_cubeSetAt_eq 0 n]
  simp [add_comm]

/-- **The localized regularity at `y + □_n` is the origin value of the translated sample**
(the analogue of `localizedError_eq_translateCutoffSample`). -/
theorem liabkloc_localizedRegularity_translate (M : ABKModel d) (n : ℤ) (y : Vec d)
    (omega : Cutoff.CutoffSample d) :
    localizedRegularity M n y omega =
      localizedRegularity M n 0 (Cutoff.translateCutoffSample y omega) := by
  refine le_antisymm (localizedRegularity_le_iff.2 fun g hg u hu => ?_)
    (localizedRegularity_le_iff.2 fun g hg u hu => ?_)
  · have hg0 := (normalizedForceAt_translate_iff n y g).1 hg
    have hu0 := toOrigin_solution M n y omega hu
    refine le_trans (regOf_eq (u0 := toOrigin n y u) fun x => by simp [toOrigin]).le ?_
    exact le_iSup_of_le _ (le_iSup_of_le hg0 (le_iSup_of_le _ (le_iSup_of_le hu0 le_rfl)))
  · have hgy : NormalizedForceAt y n (fun x => g (x - y)) :=
      (normalizedForceAt_translate_iff n y _).2 (by simpa using hg)
    have hu0 := fromOrigin_solution M n y omega hu
    refine le_trans (regOf_eq (u := fromOrigin n y u) (u0 := u)
      fun x => by simp [fromOrigin, translateSolution]).ge ?_
    exact le_iSup_of_le _ (le_iSup_of_le hgy (le_iSup_of_le _ (le_iSup_of_le hu0 le_rfl)))

end LagrangianIntermittency.ABK5
