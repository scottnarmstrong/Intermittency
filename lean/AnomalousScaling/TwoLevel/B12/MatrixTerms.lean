module

public import AnomalousScaling.TwoLevel.B12.MatrixPairing
public import AnomalousScaling.Fresh.Shell.Matrix
public import AnomalousScaling.Common.SubGaussian.Cond.Hoeffding
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.TwoLevel.B12.ShellCentering
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The single-shell and cross-shell matrices of the linear slope

The upper term is represented by its parent dipole pairing minus the
inner-cube gradient average. The lower term pairs the constant forcing
against the parent and child dipoles. The cross term uses the gradient
of one upper shell and its inner-cube average in the respective pairings.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The lower-shell matrix `Θ_k` at AZ 09:502. -/
@[expose] noncomputable def lowerShellTheta (σ : ℝ) (U W : Set (Vec d))
    (g h : Fin d → Vec d → Vec d) (j : ShellField d) : Mat d :=
  -σ⁻¹ • (twoLevelDipolePairing U g j (fun l _ ↦ basisVec l) -
    twoLevelDipolePairing W h j (fun l _ ↦ basisVec l))

variable [NeZero d] {U : Set (Vec d)}

/-- The upper-shell matrix `Θ_k` at AZ 09:502, in the dipole representation of the fit. -/
@[expose] noncomputable def upperShellTheta (σ : ℝ)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (I : Set (Vec d))
    (g : Fin d → Vec d → Vec d) (j : ShellField d) : Mat d :=
  -σ⁻¹ • (twoLevelDipolePairing U g j (fun l _ ↦ basisVec l) +
    volumeAverageMat I (Fresh.oneShellMatrix hU j))

/-- The cross-shell matrix `B_{k,k'}` at AZ 09:502. -/
@[expose] noncomputable def crossShellSlope (σc σL : ℝ)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (W I : Set (Vec d))
    (g h : Fin d → Vec d → Vec d) (j j' : ShellField d) : Mat d :=
  let G x := σL⁻¹ • Fresh.oneShellMatrix hU j' x
  let T := volumeAverageMat I G
  (-σc⁻¹) • (twoLevelDipolePairing U g j (fun l x ↦ fun i ↦ G x i l) -
    twoLevelDipolePairing W h j (fun l _ ↦ fun i ↦ T i l))

omit [NeZero d] in
private theorem twoLevelDipolePairing_measurable_const {U : Set (Vec d)}
    {g : Fin d → Vec d → Vec d} (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U)) :
    Measurable fun j ↦ twoLevelDipolePairing U g j (fun l _ ↦ basisVec l) := by
  have hm := measurable_twoLevelDipolePairing (α := ShellField d) hg
    (F := fun l (_ : ShellField d × Vec d) ↦ basisVec l) fun _ ↦ measurable_const
  have h : Measurable fun j : ShellField d ↦ (j, j) := measurable_id.prodMk measurable_id
  have hh := hm.comp h
  exact hh

omit [NeZero d] in
private theorem stronglyMeasurable_twoLevel_matrix {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Mat d}
    (hA : Measurable A) : StronglyMeasurable A := by
  change StronglyMeasurable (fun ω (i l : Fin d) ↦ A ω i l)
  exact Measurable.stronglyMeasurable
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hA))

omit [NeZero d] in
theorem lowerShellTheta_integral_eq_zero (M : ABKModel d) (k : ℤ)
    {U W : Set (Vec d)} {g h : Fin d → Vec d → Vec d} (σ : ℝ)
    (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U))
    (hh : ∀ i, AEStronglyMeasurable (h i) (volume.restrict W)) :
    ∫ ω, lowerShellTheta σ U W g h (ω k) ∂M.P.toMeasure = 0 := by
  have hp := stronglyMeasurable_twoLevel_matrix (twoLevelDipolePairing_measurable_const hg)
  have hq := stronglyMeasurable_twoLevel_matrix (twoLevelDipolePairing_measurable_const hh)
  have hm : StronglyMeasurable (lowerShellTheta σ U W g h) :=
    (hp.sub hq).const_smul (-σ⁻¹)
  refine integral_of_odd_shell_eq_zero M k hm fun j ↦ ?_
  simp only [lowerShellTheta, twoLevelDipolePairing_negate, neg_sub_neg, ← smul_neg, neg_sub]

private theorem measurable_twoLevelShellAverage
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (I : Set (Vec d)) (t : ℝ) :
    Measurable fun j : ShellField d ↦ volumeAverageMat I (fun x ↦ t • Fresh.oneShellMatrix hU j x) := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦ ?_
  have h : Measurable fun p : ShellField d × Vec d ↦ (t • Fresh.oneShellMatrix hU p.1 p.2) i l :=
    ((Fresh.measurable_uncurry_oneShellMatrix_apply hU i l).comp measurable_swap).const_mul t
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict I)).measurable.const_mul _

theorem upperShellTheta_integral_eq_zero (M : ABKModel d) (k : ℤ)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (I : Set (Vec d))
    {g : Fin d → Vec d → Vec d} (σ : ℝ)
    (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U)) :
    ∫ ω, upperShellTheta σ hU I g (ω k) ∂M.P.toMeasure = 0 := by
  have hm : Measurable fun j : ShellField d ↦ volumeAverageMat I (Fresh.oneShellMatrix hU j) := by
    simpa only [one_smul] using measurable_twoLevelShellAverage hU I 1
  have hp := stronglyMeasurable_twoLevel_matrix (twoLevelDipolePairing_measurable_const hg)
  have hT := stronglyMeasurable_twoLevel_matrix hm
  have hΘ : StronglyMeasurable (upperShellTheta σ hU I g) := (hp.add hT).const_smul (-σ⁻¹)
  refine integral_of_odd_shell_eq_zero M k hΘ fun j ↦ ?_
  have he : volumeAverageMat I (Fresh.oneShellMatrix hU (ShellField.negate j)) =
      -volumeAverageMat I (Fresh.oneShellMatrix hU j) := by
    ext i l
    simp only [volumeAverageMat, volumeAverage, Fresh.oneShellMatrix_negate, Matrix.neg_apply,
      integral_neg, mul_neg]
  rw [upperShellTheta, he, twoLevelDipolePairing_negate, ← neg_add, smul_neg]
  rfl

private theorem measurable_crossShellSlope_swap (σc σL : ℝ)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (W I : Set (Vec d))
    {g h : Fin d → Vec d → Vec d}
    (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U))
    (hh : ∀ i, AEStronglyMeasurable (h i) (volume.restrict W)) :
    Measurable fun p : ShellField d × ShellField d ↦ crossShellSlope σc σL hU W I g h p.2 p.1 := by
  let G (j : ShellField d) (x : Vec d) := σL⁻¹ • Fresh.oneShellMatrix hU j x
  have hG : Measurable fun p : ShellField d × Vec d ↦ G p.1 p.2 := by
    exact measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦
      ((Fresh.measurable_uncurry_oneShellMatrix_apply hU i l).comp measurable_swap).const_mul σL⁻¹
  have hT : Measurable fun j ↦ volumeAverageMat I (G j) :=
    measurable_twoLevelShellAverage hU I σL⁻¹
  have hp := measurable_twoLevelDipolePairing hg (fun l p i ↦ G p.1 p.2 i l) fun l ↦
    measurable_pi_iff.2 fun i ↦ (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hG)
  have hq := measurable_twoLevelDipolePairing (α := ShellField d) hh
    (fun l p i ↦ volumeAverageMat I (G p.1) i l) fun l ↦ measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp (hT.comp measurable_fst))
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun l ↦ ?_
  exact (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hp)).sub
    ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hq))).const_mul (-σc⁻¹)

omit [NeZero d] in
private theorem condCentred_odd_crossShell (M : ABKModel d) {k k' : ℤ} (hkk : k ≠ k')
    (F : ShellField d × ShellField d → Mat d) (hF : Measurable F)
    (hneg : ∀ a b, F (a, ShellField.negate b) = -F (a, b)) :
    CondCentred (mΩ := MeasurableSpace.pi) (fun ω ↦ F (ω k', ω k))
      (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k') inferInstance)
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  let Ω := ℤ → ShellField d
  let G : MeasurableSpace Ω := MeasurableSpace.comap (fun ω : Ω ↦ ω k') inferInstance
  let μ : @Measure Ω MeasurableSpace.pi := @ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P
  let Φ (p : Ω × ShellField d) := F (p.1 k', p.2)
  have hk : Measurable[MeasurableSpace.pi] fun ω : Ω ↦ ω k := measurable_pi_apply k
  have hk' : Measurable[MeasurableSpace.pi] fun ω : Ω ↦ ω k' := measurable_pi_apply k'
  have hind : Indep (_mΩ := MeasurableSpace.pi) G
      (MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance) μ :=
    M.shellPrefix.independent.iIndep.indep hkk.symm
  have hkG : Measurable[G] fun ω : Ω ↦ ω k' := Measurable.of_comap_le le_rfl
  have hΦ : Measurable[G.prod inferInstance] Φ :=
    hF.comp ((hkG.comp measurable_fst).prodMk measurable_snd)
  have hs : StronglyMeasurable[G.prod inferInstance] Φ := stronglyMeasurable_twoLevel_matrix hΦ
  have hzero (ω : Ω) : ∫ ξ, Φ (ω, ξ k) ∂μ = 0 := by
    have hs' : Measurable fun j : ShellField d ↦ Φ (ω, j) := hΦ.comp measurable_prodMk_left
    exact integral_of_odd_shell_eq_zero M k (stronglyMeasurable_twoLevel_matrix hs') (hneg (ω k'))
  exact condCentred_comp_of_indep (Φ := Φ) hk'.comap_le hk hind hs
    (Filter.Eventually.of_forall hzero)

/-- Each cross matrix is centred conditionally on the upper shell. -/
theorem condCentred_crossShellSlope (M : ABKModel d) {k k' : ℤ} (hkk : k ≠ k') (σc σL : ℝ)
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (W I : Set (Vec d))
    {g h : Fin d → Vec d → Vec d}
    (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U))
    (hh : ∀ i, AEStronglyMeasurable (h i) (volume.restrict W)) :
    CondCentred (mΩ := MeasurableSpace.pi) (fun ω ↦ crossShellSlope σc σL hU W I g h (ω k) (ω k'))
      (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k') inferInstance)
      (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  exact condCentred_odd_crossShell M hkk (fun p ↦ crossShellSlope σc σL hU W I g h p.2 p.1)
    (measurable_crossShellSlope_swap σc σL hU W I hg hh) fun a b ↦ by
      simp only [crossShellSlope, twoLevelDipolePairing_negate, neg_sub_neg, ← smul_neg, neg_sub]

end AnomalousScaling.TwoLevel
