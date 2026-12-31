module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import ScalarMultifractal.Dimension.Local.Setting.Objects
import AnomalousScaling.Block.Defect3.EnergyMeasurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import ScalarMultifractal.Thin.Block.Form

/-! # Locality of the energy tensor of a window (Lemma 9.6)

Source: `sections/09-thin.tex:78`: the energy tensors `𝕐^{(W)}_T` of the cubes `T ⊆ W = x + □_m` are
computed from the shells of the scales at most `m` on the closure of `W`. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- The energy tensor is symmetric. -/
theorem windowEnergyTensor_symm (M : ABKModel d) (x : Vec d) (m : ℤ) (T : Set (Vec d))
    (ω : ℤ → ShellField d) (i j : Fin d) :
    windowEnergyTensor M x m T ω i j = windowEnergyTensor M x m T ω j i := by
  have := neZero_of_model M
  change M.nu / sigmaBar M m * (_ * ∫ y in T, ((windowGradMatrix M.nu_pos x m ω y).transpose *
    windowGradMatrix M.nu_pos x m ω y) i j) = M.nu / sigmaBar M m * (_ * ∫ y in T,
      ((windowGradMatrix M.nu_pos x m ω y).transpose * windowGradMatrix M.nu_pos x m ω y) j i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

/-- The energy in one direction depends on the shells of the scales at most `m` on `closure W`. -/
private theorem measurable_quadForm_window [NeZero d] (M : ABKModel d) (x : Vec d) (m : ℤ)
    {T : Set (Vec d)} (hT : T ⊆ cube x m) {U : Set (Vec d)} (hU : closure (cube x m) ⊆ U)
    (e : Vec d) :
    Measurable[sigmaLE M m U] fun ω ↦
      quadForm (fun _ : Unit ↦ e) (windowEnergyTensor M x m T ω) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M m U
  have hD := cube_isDomain x m
  have : IsFiniteMeasure (volume.restrict (cube x m)) :=
    isFiniteMeasure_restrict.2 hD.2.1.measure_lt_top.ne
  let ha (ω : ℤ → ShellField d) := coeffField_isUniformlyElliptic M.nu_pos m ω hD.2.1
  let w (ω : ℤ → ShellField d) := solutionZeroTrace (cube x m) hD (coeffField M.nu m ω) (ha ω) e 0
  have hw : StronglyMeasurable w := stronglyMeasurable_solutionZeroTrace M.nu_pos hD
    (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j) (coeffField_add_swap M.nu m)
    (fun z hz i j ↦ Root.measurable_coeffField_sigmaLE M M.nu le_rfl (hU hz) i j) ha e 0
  let c : HilbertVectorL2 (cube x m) := (memLp_const (HilbertVec.ofVec e)).toLp _
  have hg : StronglyMeasurable fun ω ↦ c + ZeroTraceSobolev.gradient (w ω) :=
    stronglyMeasurable_const.add
      ((ZeroTraceSobolev.gradient (U := cube x m)).continuous.comp_stronglyMeasurable hw)
  have hE := (Block.blk_measurable_foEnergy hT (sigmaBar M m) M.nu hg
    (G := fun ω ↦ solutionGrad (cube x m) hD (coeffField M.nu m ω) (ha ω) e 0) fun ω ↦ by
      filter_upwards [Lp.coeFn_add c (ZeroTraceSobolev.gradient (w ω)),
        MemLp.coeFn_toLp (memLp_const (HilbertVec.ofVec e)),
        coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω))] with z h₁ h₂ h₃
      rw [h₁, Pi.add_apply, h₂]
      change _ = HilbertVec.ofVec (e + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (w ω)) z)
      rw [h₃]
      rfl).pow_const (2 : ℕ)
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have key (ω : ℤ → ShellField d) : quadForm (fun _ : Unit ↦ e) (windowEnergyTensor M x m T ω) =
      FirstOrder.foEnergy (sigmaBar M m) M.nu T
        (solutionGrad (cube x m) hD (coeffField M.nu m ω) (ha ω) e 0) ^ 2 := by
    have h := energyOn_solutionGrad M x m hT ω fun _ : Unit ↦ e
    rw [energyOn, Finset.univ_unique, Finset.sum_singleton] at h
    rw [FirstOrder.foEnergy, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le,
      Real.sq_sqrt M.nu_pos.le, normalizedL2On_sq, ← inv_mul_cancel_left₀ hσ.ne'
        (quadForm (fun _ : Unit ↦ e) (windowEnergyTensor M x m T ω)), ← h]
    simp only [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, volumeAverage, integral_const_mul]
    ring
  simp only [key]
  exact hE

/-- **Locality of the energy tensor.** The entries of `𝕐^{(W)}_T`, `T ⊆ W = x + □_m`, depend on the
shells of the scales at most `m` on the closure of `W`. -/
theorem measurable_windowEnergyTensor_sigmaLE (M : ABKModel d) (x : Vec d) (m : ℤ)
    {T : Set (Vec d)} (hT : T ⊆ cube x m) {U : Set (Vec d)} (hU : closure (cube x m) ⊆ U) :
    Measurable[sigmaLE M m U] fun ω ↦ windowEnergyTensor M x m T ω := by
  have := neZero_of_model M
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M m U
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have h (e : Vec d) := measurable_quadForm_window M x m hT hU e
  have key (ω : ℤ → ShellField d) : windowEnergyTensor M x m T ω i j =
      (quadForm (fun _ : Unit ↦ Pi.single i 1 + Pi.single j 1) (windowEnergyTensor M x m T ω) -
        quadForm (fun _ : Unit ↦ Pi.single i 1 - Pi.single j 1) (windowEnergyTensor M x m T ω)) / 4 := by
    have hs := windowEnergyTensor_symm M x m T ω i j
    have hb (u v : Vec d) (Y : Mat d) : quadForm (fun _ : Unit ↦ u + v) Y -
        quadForm (fun _ : Unit ↦ u - v) Y =
        2 * ∑ a, ∑ b, u a * v b * Y a b + 2 * ∑ a, ∑ b, v a * u b * Y a b := by
      simp only [quadForm_eq_sum, Finset.univ_unique, Finset.sum_singleton, Pi.add_apply,
        Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have he (i j : Fin d) (Y : Mat d) : ∑ a, ∑ b, (Pi.single i 1 : Vec d) a *
        (Pi.single j 1 : Vec d) b * Y a b = Y i j := by
      simp [Pi.single_apply]
    rw [hb, he, he, ← hs]
    ring
  simp only [key]
  exact ((h _).sub (h _)).div_const 4

end ScalarMultifractal.Thin.Block
