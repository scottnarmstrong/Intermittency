module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.AS
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.sampleStructure
public import AZCondensed.Frozen.Defs.incrementStructure
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Frozen.eq_solution_iff
import AnomalousScaling.Frozen.eq_solution_iff

/-! # Transport of the cell moments and the increments of `AZCondensed` to the compact vocabulary

The model and the Dirichlet problem are those of `Bridge.AS`. The definitions of the two libraries agree word for word
except for the constant `κ_{d,p}`, and the two solutions are equal because both solve the same problem. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace AZC

open Bridge
open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {P : Measure (Env d)} {γ cstar ν : ℝ}

/-! ### The model -/

theorem isShellModel_toModel (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) : AZCondensed.IsShellModel (toModel hd hγ hc hν hP) γ cstar :=
  have h := Bridge.isShellModel_toModel hd hγ hc hν hP
  ⟨h.1, h.2.1, h.2.2⟩

theorem isRotationInvariant_toModel (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hν : 0 < ν) (hP : IsShellModel P γ cstar) (hR : IsRotationInvariant P) :
    AZCondensed.IsRotationInvariant (toModel hd hγ hc hν hP) :=
  Bridge.isRotationInvariant_toModel hd hγ hc hν hP hR

/-! ### The solutions of the two libraries are equal -/

theorem solutionZeroTrace_eq [NeZero d] {U : Set (Homogenization.Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : Homogenization.CoeffField d)
    (ha : AnomalousScaling.IsUniformlyElliptic U a) (ξ : Homogenization.Vec d)
    (g : Homogenization.VectorL2 U) :
    AZCondensed.solutionZeroTrace U ⟨hU.1, hU.2.1⟩ a ha ξ g =
      AnomalousScaling.solutionZeroTrace U hU a ha ξ g :=
  ((AZCondensed.eq_solution_iff U ⟨hU.1, hU.2.1⟩ a ha ξ g _).mpr
    ((AnomalousScaling.eq_solution_iff U hU a ha ξ g _).mp rfl)).symm

theorem solutionGrad_eq [NeZero d] {U : Set (Homogenization.Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : Homogenization.CoeffField d)
    (ha : AnomalousScaling.IsUniformlyElliptic U a) (ξ : Homogenization.Vec d)
    (g : Homogenization.VectorL2 U) :
    AZCondensed.solutionGrad U ⟨hU.1, hU.2.1⟩ a ha ξ g = AnomalousScaling.solutionGrad U hU a ha ξ g := by
  unfold AZCondensed.solutionGrad AnomalousScaling.solutionGrad
  rw [solutionZeroTrace_eq hU]

theorem solutionFun_eq [NeZero d] {U : Set (Homogenization.Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (a : Homogenization.CoeffField d)
    (ha : AnomalousScaling.IsUniformlyElliptic U a) (ξ : Homogenization.Vec d)
    (g : Homogenization.VectorL2 U) :
    AZCondensed.solutionFun U ⟨hU.1, hU.2.1⟩ a ha ξ g =
      AnomalousScaling.TwoLevel.solutionFun U hU a ha ξ g := by
  unfold AZCondensed.solutionFun AnomalousScaling.TwoLevel.solutionFun
  rw [solutionZeroTrace_eq hU]

/-! ### The cell moments -/

theorem cellMoment_eq (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) :
    AZCondensed.cellMoment M n e e' p m R ω = AnomalousScaling.cellMoment M n e e' p m R ω := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hU := AnomalousScaling.rotCube_isDomain R.2 0 m
  have h := solutionGrad_eq hU (AnomalousScaling.coeffField M.nu m ω)
    (AnomalousScaling.coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1) e 0
  unfold AZCondensed.cellMoment AnomalousScaling.cellMoment
  refine congrArg₂ (· / ·) (finsum_mem_congr rfl fun z _ ↦ ?_) rfl
  exact congrArg (fun G ↦ |Homogenization.vecDot (Homogenization.matVecMul R.1 e')
    (Homogenization.volumeAverageVec (AnomalousScaling.rotCube R.1 (latticePt n z) n) G)| ^ p) h

theorem kappa_eq (p : ℝ) : kappa d p = AZCondensed.kappa d p := rfl

theorem ae_rotStructure (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ) (R : Matrix.orthogonalGroup (Fin d) ℝ),
      n + 2 ≤ m → rotStructure ν n e e' p m R ω =
        AZCondensed.rotStructure (toModel hd hγ hc hν hP) n e e' p m R (envEquiv ω) := by
  filter_upwards [ae_cellMoment hd hγ hc hν hP] with ω hω n e e' p m R hm
  unfold rotStructure AZCondensed.rotStructure
  rw [hω n e e' p m R hm, cellMoment_eq]
  rfl

theorem ae_sampleStructure (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ), n + 2 ≤ m →
      sampleStructure ν n e e' p m ω =
        AZCondensed.sampleStructure (toModel hd hγ hc hν hP) n e e' p m (envEquiv ω) := by
  filter_upwards [ae_rotStructure hd hγ hc hν hP] with ω h n e e' p m hm
  unfold sampleStructure AZCondensed.sampleStructure
  exact lintegral_congr fun R ↦ by rw [h _ _ _ _ _ _ hm]

theorem kappa_nonneg (p : ℝ) : 0 ≤ kappa d p := by
  unfold kappa
  rw [average_eq]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

theorem structureFunction_eq (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) {n m : ℤ} (hm : n + 2 ≤ m) (e e' : Vec d) (p : ℝ) :
    structureFunction P ν n e e' p m =
      AZCondensed.structureFunction (toModel hd hγ hc hν hP) n e e' p m := by
  have hlib : ∀ ω, AZCondensed.sampleStructure (toModel hd hγ hc hν hP) n e e' p m ω =
      ENNReal.ofReal (AZCondensed.normalization e' p)⁻¹ * ∫⁻ R, ENNReal.ofReal
        (AZCondensed.cellMoment (toModel hd hγ hc hν hP) n e e' p m R ω)
          ∂AZCondensed.haarO d := fun ω ↦ by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun R ↦ ?_
    rw [← ENNReal.ofReal_mul]
    · rfl
    · exact inv_nonneg.2 (mul_nonneg (kappa_nonneg p) (Real.rpow_nonneg (norm_nonneg _) _))
  have hmap : (toModel hd hγ hc hν hP).P.toMeasure = P.map envEquiv := rfl
  unfold structureFunction AZCondensed.structureFunction
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmap, lintegral_map_equiv]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sampleStructure hd hγ hc hν hP] with ω h
  rw [h n e e' p m hm, hlib]

/-! ### The increments -/

/-- The average of the increments in one rotated cube, for the library's solution. -/
def libIncrement (M : ABKModel d) (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  haveI := AZCondensed.neZero_of_model M
  ⨍⁻ x in AZCondensed.rotCube R.1 0 (m - 2),
    ENNReal.ofReal (|AZCondensed.solutionFun (AZCondensed.rotCube R.1 0 m)
        (AZCondensed.rotCube_isDomain R.2 0 m) (AZCondensed.coeffField M.nu m ω)
        (AZCondensed.coeffField_isUniformlyElliptic M.nu_pos m ω
          (AZCondensed.rotCube_isDomain R.2 0 m).2) e 0
        (x + r • Homogenization.matVecMul R.1 e') -
      AZCondensed.solutionFun (AZCondensed.rotCube R.1 0 m)
        (AZCondensed.rotCube_isDomain R.2 0 m) (AZCondensed.coeffField M.nu m ω)
        (AZCondensed.coeffField_isUniformlyElliptic M.nu_pos m ω
          (AZCondensed.rotCube_isDomain R.2 0 m).2) e 0 x| ^ p) ∂volume

private theorem abs_apply_le_vnorm (x : Vec d) (i : Fin d) : |x i| ≤ vnorm x :=
  PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) i

private theorem shift_mem {e' : Vec d} (he' : vnorm e' = 1) {m : ℤ} {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ (3 : ℝ) ^ (m - 5)) (R : Mat d) {x : Vec d} (hx : x ∈ rotCube R 0 (m - 2)) :
    x + r • R *ᵥ e' ∈ rotCube R 0 m := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y + r • e', fun i ↦ ?_, by simp only [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
  have h2 : (3 : ℝ) ^ m = (3 : ℝ) ^ (m - 5) * 243 := by
    rw [show m = m - 5 + 5 by ring, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have h3 : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ (m - 5) * 27 := by
    rw [show m - 2 = m - 5 + 3 by ring, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (m - 5) := zpow_pos (by norm_num) _
  have hy' := hy i
  have he : |r * e' i| ≤ (3 : ℝ) ^ (m - 5) := by
    rw [abs_mul, abs_of_pos hr]
    have := abs_apply_le_vnorm e' i
    rw [he'] at this
    nlinarith
  simp only [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy' ⊢
  rw [h2]
  rw [h3] at hy'
  calc |y i + r * e' i| ≤ |y i| + |r * e' i| := abs_add_le _ _
    _ < (3 : ℝ) ^ (m - 5) * 243 / 2 := by linarith

theorem ae_rotIncrement (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    ∀ᵐ ω ∂P, ∀ (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ) (R : Matrix.orthogonalGroup (Fin d) ℝ),
      vnorm e' = 1 → 0 < r → r ≤ (3 : ℝ) ^ (m - 5) → rotIncrement ν e e' p m r R ω =
        libIncrement (toModel hd hγ hc hν hP) e e' p m r R (envEquiv ω) := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [ae_solution hd hγ hc hν hP] with ω hω e e' p m r R he' hr hrm
  have hU := AnomalousScaling.rotCube_isDomain R.2 0 m
  have hU2 := AnomalousScaling.rotCube_isDomain R.2 0 (m - 2)
  have hu := (ae_restrict_iff' hU.1.measurableSet).1 (hω e m R).1
  have hu' := (measurePreserving_add_right (volume : Measure (Vec d))
    (r • R.1 *ᵥ e')).quasiMeasurePreserving.ae hu
  have hlib := solutionFun_eq hU (AnomalousScaling.coeffField ν m (envEquiv ω))
    (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) hU.2.1) e 0
  unfold rotIncrement libIncrement
  rw [rotCube_eq]
  refine laverage_congr ((ae_restrict_iff' hU2.1.measurableSet).2 ?_)
  filter_upwards [hu, hu'] with x hx hx' hmem
  have hmem' : x ∈ rotCube R.1 0 (m - 2) := by rwa [rotCube_eq]
  have h1 : x + r • R.1 *ᵥ e' ∈ AnomalousScaling.rotCube R.1 0 m := by
    rw [← rotCube_eq]
    exact shift_mem he' hr hrm R.1 hmem'
  have h0 : x ∈ AnomalousScaling.rotCube R.1 0 m := by
    rw [← rotCube_eq]
    obtain ⟨y, hy, rfl⟩ := hmem'
    refine ⟨y, fun i ↦ (hy i).trans_le ?_, rfl⟩
    have : (3 : ℝ) ^ (m - 2) ≤ (3 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  refine congrArg (fun q : ℝ ↦ ENNReal.ofReal (|q| ^ p)) (congrArg₂ (· - ·) ?_ ?_)
  · exact (hx' h1).trans (congrFun hlib.symm _)
  · exact (hx h0).trans (congrFun hlib.symm _)

theorem incrementStructure_eq (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) {e e' : Vec d} {p : ℝ} {m : ℤ} {r : ℝ} (he : vnorm e = 1)
    (he' : vnorm e' = 1) (hp : 2 ≤ p) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)) :
    incrementStructure P ν e e' p m r =
      AZCondensed.incrementStructure (toModel hd hγ hc hν hP) e e' p m r he he' hp hr hrm := by
  have hmap : (toModel hd hγ hc hν hP).P.toMeasure = P.map envEquiv := rfl
  have h : AZCondensed.incrementStructure (toModel hd hγ hc hν hP) e e' p m r he he' hp hr hrm =
      ENNReal.ofReal (AZCondensed.kappa d p * r ^ p)⁻¹ * ∫⁻ ω, ∫⁻ R,
        libIncrement (toModel hd hγ hc hν hP) e e' p m r R ω ∂AZCondensed.haarO d
          ∂(toModel hd hγ hc hν hP).P.toMeasure := rfl
  rw [h, hmap, lintegral_map_equiv]
  unfold incrementStructure
  refine congrArg₂ (· * ·) rfl (lintegral_congr_ae ?_)
  filter_upwards [ae_rotIncrement hd hγ hc hν hP] with ω h
  exact lintegral_congr fun R ↦ h e e' p m r R he' hr hrm

instance isFiniteMeasure_haarO : IsFiniteMeasure (haarO d) := by
  have : CompactSpace (Matrix.orthogonalGroup (Fin d) ℝ) := orthogonalGroup_compact
  unfold haarO
  infer_instance

theorem aemeasurable_rotIncrement (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar)
    (hν : 0 < ν) (hP : IsShellModel P γ cstar) {e e' : Vec d} {p : ℝ} {m : ℤ} {r : ℝ}
    (he' : vnorm e' = 1) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5))
    (h : AEMeasurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
      libIncrement (toModel hd hγ hc hν hP) e e' p m r t.2 t.1)
      ((toModel hd hγ hc hν hP).P.toMeasure.prod (AZCondensed.haarO d))) :
    AEMeasurable (fun t : Env d × Matrix.orthogonalGroup (Fin d) ℝ ↦
      rotIncrement ν e e' p m r t.2 t.1) (P.prod (haarO d)) := by
  have := hP.isProbabilityMeasure
  have hφ : MeasurePreserving (Prod.map (envEquiv (d := d)) id) (P.prod (haarO d))
      ((P.map envEquiv).prod (haarO d)) :=
    (envEquiv.measurable.measurePreserving P).prod (MeasurePreserving.id _)
  refine (AEMeasurable.comp_quasiMeasurePreserving h hφ.quasiMeasurePreserving).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_rotIncrement hd hγ hc hν hP)] with t ht
  exact (ht e e' p m r t.2 he' hr hrm).symm

end AZC
end
end IntermittencyChallenge
end
