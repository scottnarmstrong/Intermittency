module

public import AnomalousScaling.TwoLevel.B12.MatrixTerms
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.TwoLevel.B12.LocalizedPairing
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Fresh.Fresh.SecondMoments
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Fresh.Cov.CubeMoments
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section3.Provider.Stream.IncrementLinftyNorm

/-!
# Integrable shell matrices and their conditional expectation

Second moments of the two random matrix factors and spatial integrability
of the dipole gradients suffice for the expectations in AZ 09:504.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem integrable_twoLevel_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Mat d} (h : ∀ i j, Integrable (fun ω ↦ A ω i j) μ) :
    Integrable A μ := by
  change Integrable (fun (ω : Ω) (i j : Fin d) ↦ A ω i j) μ
  exact integrable_pi_iff.2 fun i ↦ integrable_pi_iff.2 (h i)

private theorem twoLevel_shell_eval_measurable (k : ℤ) :
    Measurable fun p : (ℤ → ShellField d) × Vec d ↦ p.1 k p.2 := by
  have h : Continuous fun p : ShellField d × Vec d ↦ p.1 p.2 :=
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.fst.comp continuous_fst).prodMk continuous_snd)
  have hmap : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ (p.1 k, p.2) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
  exact h.measurable.comp hmap

private theorem twoLevel_l2_product_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {B C : ℝ}
    (hB : (∫ ω, f ω ^ 2 ∂μ) ≤ B) (hC : (∫ ω, g ω ^ 2 ∂μ) ≤ C) :
    ∫ ω, ‖f ω * g ω‖ ∂μ ≤ (B + C) / 2 := by
  have hi {u : Ω → ℝ} (hu : MemLp u 2 μ) : Integrable (fun ω ↦ u ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  calc
    _ ≤ ∫ ω, (f ω ^ 2 + g ω ^ 2) / 2 ∂μ := by
      refine integral_mono (hf.integrable_mul hg).norm (((hi hf).add (hi hg)).div_const _) ?_
      intro ω
      change ‖f ω * g ω‖ ≤ (f ω ^ 2 + g ω ^ 2) / 2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith only [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
    _ ≤ _ := by
      rw [integral_div, integral_add (hi hf) (hi hg)]
      linarith only [hB, hC]

private theorem integrable_twoLevel_pairing_of_second_moments (M : ABKModel d) (k : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {g : Vec d → Vec d} (hg : MemVectorL2 U g)
    {F : (ℤ → ShellField d) × Vec d → Mat d} (hF : Measurable F) {B : ℝ}
    (hB : ∀ x ∈ U, MemLp (fun ω ↦ matrixOperatorNorm (F (ω, x))) 2 M.P.toMeasure ∧
      ∫ ω, matrixOperatorNorm (F (ω, x)) ^ 2 ∂M.P.toMeasure ≤ B) (s : Fin d) :
    Integrable (fun ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x)
      (matVecMul (F (ω, x)) (basisVec s)))) M.P.toMeasure := by
  let Ω := ℤ → ShellField d
  let μ : Measure Ω := M.P.toMeasure
  let ν := (volume : Measure (Vec d)).restrict U
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
  let g' := hg.aestronglyMeasurable.mk g
  have hg' : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgEq : g =ᵐ[ν] g' := hg.aestronglyMeasurable.ae_eq_mk
  let J (p : Ω × Vec d) := matrixOperatorNorm (p.1 k p.2)
  let N (p : Ω × Vec d) := matrixOperatorNorm (F p)
  let a (x : Vec d) := vecNorm (g' x) * vecNorm (basisVec s)
  let K (p : Ω × Vec d) := a p.2 * (J p * N p)
  have hJ : Measurable J :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (twoLevel_shell_eval_measurable k)
  have hN : Measurable N := ShellField.continuous_matrixOperatorNorm.measurable.comp hF
  have ha : Integrable a ν := by
    have hh := ((HilbertVec.ofVecL d).comp_memLp' (hg.ae_eq hgEq)).norm
    exact (hh.integrable one_le_two).mul_const _
  have ham : Measurable a :=
    (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp hg').mul_const _
  have hK : Measurable K := (ham.comp measurable_snd).mul (hJ.mul hN)
  let D := 2 * (3 : ℝ) ^ (M.gamma * k)
  have hD (x : Vec d) : MemLp (fun ω ↦ J (ω, x)) 2 μ ∧ ∫ ω, J (ω, x) ^ 2 ∂μ ≤ (3 * D) ^ 2 :=
    Fresh.memLp_two_and_integral_sq_le_of_psi2Norm
      (hJ.comp (measurable_id.prodMk measurable_const)) (by dsimp only [D]; positivity)
      (psi2Norm_twoLevel_shellValue_le M k x)
  have ha₀ (x : Vec d) : 0 ≤ a x := mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)
  have hKi : Integrable K (μ.prod ν) := by
    refine (integrable_prod_iff' hK.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hU] with x hx
      have hi := ((hD x).1.integrable_mul (hB x hx).1).const_mul (a x)
      exact hi
    · refine (ha.mul_const (((3 * D) ^ 2 + B) / 2)).mono'
        hK.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hU] with x hx
      let u := ∫ ω, ‖K (ω, x)‖ ∂μ
      change ‖u‖ ≤ a x * _
      rw [Real.norm_of_nonneg (show 0 ≤ u from integral_nonneg fun _ ↦ norm_nonneg _)]
      change (∫ ω, ‖a x * (J (ω, x) * N (ω, x))‖ ∂μ) ≤ _
      simp only [norm_mul, Real.norm_of_nonneg (ha₀ x), integral_const_mul]
      have h := twoLevel_l2_product_integral_le (hD x).1 (hB x hx).1 (hD x).2 (hB x hx).2
      simp only [norm_mul] at h
      exact mul_le_mul_of_nonneg_left h (ha₀ x)
  let P (p : Ω × Vec d) := vecDot (g' p.2) (matVecMul (p.1 k p.2)
    (matVecMul (F p) (basisVec s)))
  have hP : Measurable P := by
    refine Finset.measurable_fun_sum _ fun r _ ↦
      ((measurable_pi_apply r).comp (hg'.comp measurable_snd)).mul ?_
    refine Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp
        (twoLevel_shell_eval_measurable k))).mul ?_
    refine Finset.measurable_fun_sum _ fun t _ ↦
      (((measurable_pi_apply t).comp ((measurable_pi_apply j).comp hF)).mul_const _)
  have hPi : Integrable P (μ.prod ν) := by
    refine hKi.mono' hP.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans ?_
    have h₁ := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm
      (p.1 k p.2) (matVecMul (F p) (basisVec s))
    have h₂ := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (F p) (basisVec s)
    refine (mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_left h₂ (matrixOperatorNorm_nonneg _))) (vecNorm_nonneg _)).trans_eq ?_
    dsimp only [K, a, J, N]
    ring
  refine hPi.integral_prod_left.congr (.of_forall fun ω ↦ ?_)
  exact integral_congr_ae (hgEq.symm.mono fun x hx ↦ by
    change vecDot (g' x) _ = vecDot (g x) _
    rw [hx])

private theorem integrable_twoLevelDipolePairing_one (M : ABKModel d) (k : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {g : Fin d → Vec d → Vec d} (hg : ∀ i, MemVectorL2 U (g i)) :
    Integrable (fun ω ↦ twoLevelDipolePairing U g (ω k) (fun s _ ↦ basisVec s)) M.P.toMeasure := by
  refine integrable_twoLevel_matrix_of_entries fun r s ↦ ?_
  have h := integrable_twoLevel_pairing_of_second_moments M k hU hUb (hg r)
    (F := fun _ ↦ (1 : Mat d)) measurable_const
    (B := matrixOperatorNorm (1 : Mat d) ^ 2)
    (fun _ _ ↦ ⟨memLp_const _, by simp⟩) s
  simpa only [twoLevelDipolePairing, show ∀ v : Vec d, matVecMul (1 : Mat d) v = v from Matrix.one_mulVec] using h

/-- The lower-shell matrix is integrable. -/
theorem integrable_lowerShellTheta (M : ABKModel d) (k : ℤ) (σ : ℝ)
    {b y : Vec d} {m L : ℤ} {g h : Fin d → Vec d → Vec d}
    (hg : ∀ i, MemVectorL2 (cube b m) (g i)) (hh : ∀ i, MemVectorL2 (cube y L) (h i)) :
    Integrable (fun ω ↦ lowerShellTheta σ (cube b m) (cube y L) g h (ω k)) M.P.toMeasure :=
  ((integrable_twoLevelDipolePairing_one M k (cube_isDomain b m).1.measurableSet
    (cube_isDomain b m).2.1 hg).sub
    (integrable_twoLevelDipolePairing_one M k (cube_isDomain y L).1.measurableSet
      (cube_isDomain y L).2.1 hh)).fun_smul _

variable [NeZero d]

private theorem twoLevel_oneShellAverage_l2 (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (k m : ℤ) (b : Vec d)
    {I : Set (Vec d)} (hIm : MeasurableSet I) (hI : I ⊆ cube b m) (hI0 : 0 < volume I) :
    let T (ω : ℤ → ShellField d) := volumeAverageMat I (Fresh.oneShellMatrix (cube_isDomain b m) (ω k))
    Measurable T ∧ MemLp (fun ω ↦ matrixOperatorNorm (T ω)) 2 M.P.toMeasure := by
  intro T
  have hm : Measurable T := measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
    (Fresh.measurable_average_oneShellMatrix (cube_isDomain b m) hIm hI hI0 i j).comp
      (measurable_pi_apply k)
  obtain ⟨C, hC, h⟩ := Fresh.exists_psi2Norm_oneShellAverage_le d
  exact ⟨hm, (Fresh.memLp_two_and_integral_sq_le_of_psi2Norm
    (ShellField.continuous_matrixOperatorNorm.measurable.comp hm) (by positivity)
    (h M γ cstar hM k m b I hIm hI hI0)).1⟩

/-- The upper-shell fit matrix is integrable. -/
theorem integrable_upperShellTheta (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (k : ℤ) (σ : ℝ) {b : Vec d} {m : ℤ} {I : Set (Vec d)} {g : Fin d → Vec d → Vec d}
    (hIm : MeasurableSet I) (hI : I ⊆ cube b m) (hI0 : 0 < volume I)
    (hg : ∀ i, MemVectorL2 (cube b m) (g i)) :
    Integrable (fun ω ↦ upperShellTheta σ (cube_isDomain b m) I g (ω k)) M.P.toMeasure := by
  obtain ⟨hm, hT⟩ := twoLevel_oneShellAverage_l2 M hM k m b hIm hI hI0
  have hi := integrable_twoLevelDipolePairing_one M k (cube_isDomain b m).1.measurableSet
    (cube_isDomain b m).2.1 hg
  let T (ω : ℤ → ShellField d) := volumeAverageMat I (Fresh.oneShellMatrix (cube_isDomain b m) (ω k))
  have hiT : Integrable T M.P.toMeasure := by
    refine integrable_twoLevel_matrix_of_entries fun r s ↦ ?_
    have hTmeas : Measurable T := hm
    refine (hT.integrable one_le_two).mono'
      ((measurable_pi_apply s).comp ((measurable_pi_apply r).comp hTmeas)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_entry_le_matrixOperatorNorm _ r s
  exact (hi.add hiT).fun_smul (-σ⁻¹)

omit [NeZero d] in
private theorem twoLevel_average_smul (I : Set (Vec d)) (t : ℝ) (A : Vec d → Mat d) :
    volumeAverageMat I (fun x ↦ t • A x) = t • volumeAverageMat I A := by
  ext i j
  simp only [volumeAverageMat, volumeAverage, Matrix.smul_apply, smul_eq_mul, integral_const_mul]
  ring

omit [NeZero d] in
private theorem integrable_twoLevel_scaledDipolePairing (M : ABKModel d) (k : ℤ)
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    {g : Fin d → Vec d → Vec d} (hg : ∀ i, MemVectorL2 U (g i))
    {F : (ℤ → ShellField d) × Vec d → Mat d} (hm : Measurable F) {B : ℝ}
    (hB : ∀ x ∈ U, MemLp (fun ω ↦ matrixOperatorNorm (F (ω, x))) 2 M.P.toMeasure ∧
      ∫ ω, matrixOperatorNorm (F (ω, x)) ^ 2 ∂M.P.toMeasure ≤ B) (t : ℝ) :
    Integrable (fun ω ↦ twoLevelDipolePairing U g (ω k)
      (fun s x r ↦ (t • F (ω, x)) r s)) M.P.toMeasure := by
  have hscaled (x : Vec d) (hx : x ∈ U) :
      MemLp (fun ω ↦ matrixOperatorNorm (t • F (ω, x))) 2 M.P.toMeasure ∧
        ∫ ω, matrixOperatorNorm (t • F (ω, x)) ^ 2 ∂M.P.toMeasure ≤ |t| ^ 2 * B := by
    simp only [Provider.Stream.matrixOperatorNorm_smul_real]
    refine ⟨(hB x hx).1.const_mul _, ?_⟩
    simp only [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hB x hx).2 (sq_nonneg _)
  refine integrable_twoLevel_matrix_of_entries fun r s ↦ ?_
  have h := integrable_twoLevel_pairing_of_second_moments M k hU hUb (hg r)
    (F := fun p ↦ t • F p) (hm.const_smul t) hscaled s
  have he (A : Mat d) : matVecMul A (basisVec s) = fun r ↦ A r s :=
    Matrix.mulVec_single_one A s
  simpa only [twoLevelDipolePairing, he] using h

private theorem twoLevel_oneShellMatrix_l2 (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (k m : ℤ) (b : Vec d) :
    let S (p : (ℤ → ShellField d) × Vec d) := Fresh.oneShellMatrix (cube_isDomain b m) (p.1 k) p.2
    Measurable S ∧ ∃ B : ℝ, ∀ x ∈ cube b m,
      MemLp (fun ω ↦ matrixOperatorNorm (S (ω, x))) 2 M.P.toMeasure ∧
        ∫ ω, matrixOperatorNorm (S (ω, x)) ^ 2 ∂M.P.toMeasure ≤ B := by
  intro S
  let Ω := ℤ → ShellField d
  have hS : Measurable S := measurable_pi_iff.2 fun r ↦ measurable_pi_iff.2 fun s ↦ by
    have ht : Measurable fun p : Ω × Vec d ↦ (p.2, p.1 k) :=
      measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst)
    have h := (Fresh.measurable_uncurry_oneShellMatrix_apply (cube_isDomain b m) r s).comp ht
    exact h
  obtain ⟨C, hC, hp⟩ := Fresh.exists_psi2Norm_oneShellMatrix_le d
  refine ⟨hS, (3 * (C * (3 : ℝ) ^ (γ * k))) ^ 2, fun x hx ↦ ?_⟩
  have hm : Measurable fun ω : Ω ↦ matrixOperatorNorm (S (ω, x)) :=
    (ShellField.continuous_matrixOperatorNorm.measurable.comp hS).comp
      (measurable_id.prodMk measurable_const)
  exact Fresh.memLp_two_and_integral_sq_le_of_psi2Norm hm (by positivity)
    (hp M γ cstar hM k m b x hx)

private theorem integrable_crossShellSlope (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (k k' : ℤ) (σc σL : ℝ)
    {b y : Vec d} {m L : ℤ} {I : Set (Vec d)}
    {g h : Fin d → Vec d → Vec d} (hIm : MeasurableSet I) (hI : I ⊆ cube b m)
    (hI0 : 0 < volume I) (hg : ∀ i, MemVectorL2 (cube b m) (g i))
    (hh : ∀ i, MemVectorL2 (cube y L) (h i)) :
    Integrable (fun ω ↦ crossShellSlope σc σL (cube_isDomain b m) (cube y L) I g h (ω k) (ω k'))
      M.P.toMeasure := by
  obtain ⟨hS, B, hB⟩ := twoLevel_oneShellMatrix_l2 M hM k' m b
  obtain ⟨hTm, hT⟩ := twoLevel_oneShellAverage_l2 M hM k' m b hIm hI hI0
  have hp := integrable_twoLevel_scaledDipolePairing M k (cube_isDomain b m).1.measurableSet
    (cube_isDomain b m).2.1 hg hS (B := B) hB σL⁻¹
  let T (ω : ℤ → ShellField d) := volumeAverageMat I (Fresh.oneShellMatrix (cube_isDomain b m) (ω k'))
  have ha := integrable_twoLevel_scaledDipolePairing M k (cube_isDomain y L).1.measurableSet
    (cube_isDomain y L).2.1 hh (F := fun p ↦ T p.1) (hTm.comp measurable_fst)
    (B := ∫ ω, matrixOperatorNorm (T ω) ^ 2 ∂M.P.toMeasure) (fun _ _ ↦ ⟨hT, le_rfl⟩) σL⁻¹
  have hi := (hp.sub ha).fun_smul (-σc⁻¹)
  simp only [Pi.sub_apply] at hi
  simp only [crossShellSlope, twoLevel_average_smul]
  exact hi

/-- The integrability of each cross matrix turns conditional centering into a vanishing
conditional expectation with respect to the upper shell. -/
theorem integrable_condExp_crossShellSlope_eq_zero (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) {k k' : ℤ} (hkk : k ≠ k') (σc σL : ℝ)
    {b y : Vec d} {m L : ℤ} {I : Set (Vec d)}
    {g h : Fin d → Vec d → Vec d} (hIm : MeasurableSet I) (hI : I ⊆ cube b m)
    (hI0 : 0 < volume I) (hg : ∀ i, MemVectorL2 (cube b m) (g i))
    (hh : ∀ i, MemVectorL2 (cube y L) (h i)) :
    let X (ω : ℤ → ShellField d) :=
      crossShellSlope σc σL (cube_isDomain b m) (cube y L) I g h (ω k) (ω k')
    Integrable X M.P.toMeasure ∧
      M.P.toMeasure[X | MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k') inferInstance]
        =ᵐ[M.P.toMeasure] 0 := by
  intro X
  have hX : Integrable X M.P.toMeasure := integrable_crossShellSlope M hM k k' σc σL hIm hI hI0 hg hh
  let Ω := ℤ → ShellField d
  let μ : Measure Ω := M.P.toMeasure
  let G := MeasurableSpace.comap (fun ω : Ω ↦ ω k') inferInstance
  let : MeasurableSpace Ω := MeasurableSpace.pi
  have hm : G ≤ (MeasurableSpace.pi : MeasurableSpace Ω) := (measurable_pi_apply k').comap_le
  have hcent : CondCentred X G μ := condCentred_crossShellSlope M hkk σc σL
    (cube_isDomain b m) (cube y L) I (fun i ↦ (hg i).aestronglyMeasurable)
      (fun i ↦ (hh i).aestronglyMeasurable)
  refine ⟨hX, ?_⟩
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (g := (0 : Ω → Mat d)) hm hX
    (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_const
  rw [hcent s hs hX.integrableOn]
  simp

end AnomalousScaling.TwoLevel
