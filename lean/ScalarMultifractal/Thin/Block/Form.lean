module

public import MatrixChaos.Frozen.Defs.frobNorm
public import ScalarMultifractal.Thin.Block.Comparison
import LagrangianIntermittency.Peclet.Upper.Pathwise
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import MatrixChaos.Common.Euler.MomentsQ.Increment
import AnomalousScaling.Root.Near.Radius
import MatrixChaos.Energy.Pair.Near
import ScalarMultifractal.QR.Pointwise.Algebra

/-! # The quadratic form of a family of slopes (Section 9.2)

Source: `sections/09-thin.tex:59-80`. For slopes `S = (S_a)` the source writes
`D_T(v) = P_I tr(D₁ 𝕐_T)` with `D₁ = |S|⁻² S Sᵗ`. Here `tr(S Sᵗ Y) = ∑_a S_a · Y S_a`, so the
matrix `D₁` is not needed. The energies of the affine solutions with the slopes `S_a` are
`σ̄_m ∑_a S_a · 𝕐_T S_a`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- `tr(S Sᵗ Y) = ∑_a S_a · Y S_a`. -/
@[expose] noncomputable def quadForm (S : ι → Vec d) (Y : Mat d) : ℝ :=
  ∑ a, vecDot (S a) (matVecMul Y (S a))

theorem quadForm_eq_sum (S : ι → Vec d) (Y : Mat d) :
    quadForm S Y = ∑ a, ∑ i, ∑ j, S a i * S a j * Y i j := by
  simp only [quadForm, vecDot, matVecMul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

theorem quadForm_sub (S : ι → Vec d) (Y Z : Mat d) :
    quadForm S (Y - Z) = quadForm S Y - quadForm S Z := by
  simp only [quadForm_eq_sum, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem quadForm_smul_left (c : ℝ) (S : ι → Vec d) (Y : Mat d) :
    quadForm (fun a ↦ c • S a) Y = c ^ 2 * quadForm S Y := by
  simp only [quadForm_eq_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

theorem slopeSq_smul (c : ℝ) (S : ι → Vec d) : slopeSq (fun a ↦ c • S a) = c ^ 2 * slopeSq S := by
  simp only [slopeSq, vecNormSq, vecDot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- `|x · A y| ≤ |A| |x| |y|` with the Frobenius norm. -/
private theorem abs_vecDot_matVecMul_le (A : Mat d) (x y : Vec d) :
    |vecDot x (matVecMul A y)| ≤ MatrixChaos.frobNorm A * (vecNorm x * vecNorm y) := by
  have h₁ : |vecDot x (matVecMul A y)| ≤ vecNorm x * vecNorm (matVecMul A y) :=
    abs_vecDot_le_vecNorm_mul_vecNorm _ _
  have h₂ : vecNorm (matVecMul A y) ≤ MatrixChaos.frobNorm A * vecNorm y := by
    have hv (z : Vec d) : vecNorm z = MatrixChaos.euclidNorm z := by
      rw [← Real.sqrt_sq (vecNorm_nonneg z), vecNorm_sq_eq_vecNormSq]
      rfl
    rw [hv, hv]
    exact (MatrixChaos.Energy.euclidNorm_mulVec_le_matrixOpNorm A y).trans
      (mul_le_mul_of_nonneg_right (QR.Pointwise.matrixOpNorm_le_frobNorm A) (Real.sqrt_nonneg _))
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (vecNorm_nonneg x)).trans_eq (by ring))

/-- `|tr(S Sᵗ Y)| ≤ |Y| |S|²`. -/
theorem abs_quadForm_le (S : ι → Vec d) (Y : Mat d) :
    |quadForm S Y| ≤ MatrixChaos.frobNorm Y * slopeSq S := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [slopeSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ (abs_vecDot_matVecMul_le Y (S a) (S a)).trans_eq ?_
  rw [← sq, vecNorm_sq_eq_vecNormSq]

/-- `Y ↦ tr(S Sᵗ Y)` is continuous. -/
theorem continuous_quadForm (S : ι → Vec d) : Continuous fun Y : Mat d ↦ quadForm S Y := by
  simp only [quadForm_eq_sum]
  exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

/-- The energies of the affine solutions on the window `W = x + □_m`:
`∑_a ⨍_T ν|∇F(W, S_a, 0; a_m)|² = σ̄_m ∑_a S_a · 𝕐^{(W)}_T S_a` for `T ⊆ W`. -/
theorem energyOn_solutionGrad [NeZero d] (M : ABKModel d) (x : Vec d) (m : ℤ) {T : Set (Vec d)}
    (hT : T ⊆ cube x m) (ω : ℤ → ShellField d) (S : ι → Vec d) :
    energyOn M.nu T (fun a ↦ solutionGrad (cube x m) (cube_isDomain x m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1) (S a) 0) =
      sigmaBar M m * quadForm S (windowEnergyTensor M x m T ω) := by
  have hσ : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hU := cube_isDomain x m
  have ha := coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1
  set G : Vec d → Vec d → Vec d := fun ξ ↦ solutionGrad (cube x m) hU (coeffField M.nu m ω) ha ξ 0
    with hG
  let g (i : Fin d) : Vec d → Vec d := G (Pi.single i 1)
  have hg (i : Fin d) : MemVectorL2 T (g i) :=
    (TwoLevel.memLp_slope_add_grad x m (Pi.single i 1) _).mono_measure
      (Measure.restrict_mono hT le_rfl)
  -- `∇F(W, ζ) = ∑_i ζ_i ∇F(W, e_i)`
  have hlin (ζ : Vec d) : ∀ᵐ y ∂volume.restrict T, G ζ y = ∑ i, ζ i • g i y := by
    refine ae_restrict_of_ae_restrict_of_subset hT ?_
    have hz : ∀ᵐ y ∂volume.restrict (cube x m), G 0 y = 0 := by
      filter_upwards [LagrangianIntermittency.lipeu_solutionGrad_linear hU ha 1 0 0] with y hy
      simp only [one_smul, add_zero, smul_zero] at hy
      simpa using hy
    have hs (s : Finset (Fin d)) : ∀ᵐ y ∂volume.restrict (cube x m),
        G (∑ i ∈ s, ζ i • (Pi.single i 1 : Vec d)) y = ∑ i ∈ s, ζ i • g i y := by
      classical
      induction s using Finset.induction_on with
      | empty => filter_upwards [hz] with y hy; simpa using hy
      | insert i s hi ih =>
        filter_upwards [ih, LagrangianIntermittency.lipeu_solutionGrad_linear hU ha (ζ i)
          (Pi.single i 1) (∑ i ∈ s, ζ i • (Pi.single i 1 : Vec d))] with y h₁ h₂
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← h₁]
        exact h₂
    have hζ : (∑ i, ζ i • (Pi.single i 1 : Vec d)) = ζ := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have := hs Finset.univ
    rwa [hζ] at this
  have hi (i j : Fin d) : Integrable (fun y ↦ vecDot (g i y) (g j y)) (volume.restrict T) := by
    simp only [vecDot]
    exact integrable_finsetSum _ fun k _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp_memLp' (hg i)).integrable_mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp_memLp' (hg j))
  have hterm (ζ : Vec d) : volumeAverage T (fun y ↦ M.nu * vecNormSq (G ζ y)) =
      M.nu * ∑ i, ∑ j, ζ i * ζ j * volumeAverage T fun y ↦ vecDot (g i y) (g j y) := by
    have h₁ : ∫ y in T, M.nu * vecNormSq (G ζ y) =
        ∫ y in T, M.nu * ∑ i, ∑ j, ζ i * ζ j * vecDot (g i y) (g j y) := by
      refine integral_congr_ae ((hlin ζ).mono fun y hy ↦ congrArg (M.nu * ·) ?_)
      simp only [hy, vecNormSq, vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [volumeAverage, h₁, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hi i j).const_mul _]
    simp only [volumeAverage, integral_finsetSum _ fun j _ ↦ (hi _ j).const_mul _,
      integral_const_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hent (i j : Fin d) : windowEnergyTensor M x m T ω i j =
      M.nu / sigmaBar M m * volumeAverage T fun y ↦ vecDot (g i y) (g j y) := rfl
  simp only [energyOn, quadForm_eq_sum, hent]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ (hterm (S a)).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

/-- `tr(S Sᵗ 𝕐^{(W)}_T) ≥ 0`. -/
theorem quadForm_windowEnergyTensor_nonneg (M : ABKModel d) (x : Vec d) (m : ℤ) {T : Set (Vec d)}
    (hT : T ⊆ cube x m) (ω : ℤ → ShellField d) (S : ι → Vec d) :
    0 ≤ quadForm S (windowEnergyTensor M x m T ω) := by
  have := neZero_of_model M
  have h := energyOn_nonneg M.nu_pos.le T (fun a ↦ solutionGrad (cube x m) (cube_isDomain x m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain x m).2.1)
    (S a) 0)
  rw [energyOn_solutionGrad M x m hT ω S] at h
  exact nonneg_of_mul_nonneg_right h (Annealed.sigmaBar M m).2

/-- `|tr(S Sᵗ Y) - tr(S' S'ᵗ Y)| ≤ 2 |Y| η` if `|S_a|, |S'_a| ≤ 1` and `∑_a |S_a - S'_a| ≤ η`. -/
theorem abs_quadForm_sub_le {S S' : ι → Vec d} {η : ℝ} (hS : ∀ a, vecNorm (S a) ≤ 1)
    (hS' : ∀ a, vecNorm (S' a) ≤ 1) (hη : ∑ a, vecNorm (S a - S' a) ≤ η) (Y : Mat d) :
    |quadForm S Y - quadForm S' Y| ≤ 2 * MatrixChaos.frobNorm Y * η := by
  have hY := MatrixChaos.frobNorm_nonneg Y
  have h (a : ι) : |vecDot (S a) (matVecMul Y (S a)) - vecDot (S' a) (matVecMul Y (S' a))| ≤
      2 * MatrixChaos.frobNorm Y * vecNorm (S a - S' a) := by
    have h₀ : vecDot (S a) (matVecMul Y (S a)) - vecDot (S' a) (matVecMul Y (S' a)) =
        vecDot (S a - S' a) (matVecMul Y (S a)) + vecDot (S' a) (matVecMul Y (S a - S' a)) := by
      simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
      ring
    have h₁ := (abs_vecDot_matVecMul_le Y (S a - S' a) (S a)).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (vecNorm_nonneg _) (hS a)) hY)
    have h₂ := (abs_vecDot_matVecMul_le Y (S' a) (S a - S' a)).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (vecNorm_nonneg _) (hS' a)) hY)
    rw [h₀]
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])
  rw [quadForm, quadForm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ h a).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hη (by positivity)

/-- **The net `𝒩`.** Finitely many unit families `S'` such that every unit family is within `η` of
one of them. -/
theorem exists_slope_net (ι : Type) [Fintype ι] (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset (ι → Vec d), (∀ S ∈ N, slopeSq S = 1) ∧
      ∀ S : ι → Vec d, slopeSq S = 1 → ∃ S' ∈ N, ∑ a, vecNorm (S a - S' a) ≤ η := by
  classical
  have hcont : Continuous fun S : ι → Vec d ↦ slopeSq S := by
    simp only [slopeSq, vecNormSq, vecDot]
    fun_prop
  have hle {S : ι → Vec d} (hS : slopeSq S = 1) (a : ι) (i : Fin d) : |S a i| ≤ 1 := by
    have h₁ : S a i * S a i ≤ vecNormSq (S a) :=
      Finset.single_le_sum (f := fun i ↦ S a i * S a i) (fun i _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
    have h₂ : vecNormSq (S a) ≤ slopeSq S :=
      Finset.single_le_sum (f := fun a ↦ vecNormSq (S a)) (fun a _ ↦ vecNormSq_nonneg _)
        (Finset.mem_univ a)
    exact abs_le_one_iff_mul_self_le_one.2 (by linarith only [h₁, h₂, hS])
  have hK : IsCompact {S : ι → Vec d | slopeSq S = 1} := by
    refine (isCompact_closedBall (0 : ι → Vec d) 1).of_isClosed_subset
      (isClosed_eq hcont continuous_const) fun S hS ↦ ?_
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ hle hS a i
  have hd : Continuous fun p : (ι → Vec d) × (ι → Vec d) ↦ ∑ a, vecNorm (p.1 a - p.2 a) := by
    have hv : Continuous (vecNorm : Vec d → ℝ) := Root.rootNear_continuous_vecNorm
    exact continuous_finsetSum _ fun a _ ↦ hv.comp (by fun_prop)
  obtain ⟨N, hN, hcov⟩ := hK.elim_nhds_subcover (fun S' ↦ {S | ∑ a, vecNorm (S a - S' a) < η})
    fun S' _ ↦ by
      refine (isOpen_lt (hd.comp (by fun_prop : Continuous fun S : ι → Vec d ↦ (S, S')))
        continuous_const).mem_nhds ?_
      simpa [vecNorm] using hη
  refine ⟨N, hN, fun S hS ↦ ?_⟩
  obtain ⟨S', hS', h⟩ := Set.mem_iUnion₂.1 (hcov hS)
  exact ⟨S', hS', h.le⟩

/-- The members of a unit family have norm at most one. -/
theorem vecNorm_le_one_of_slopeSq_eq_one {S : ι → Vec d} (hS : slopeSq S = 1) (a : ι) :
    vecNorm (S a) ≤ 1 := by
  have h : vecNormSq (S a) ≤ slopeSq S :=
    Finset.single_le_sum (f := fun a ↦ vecNormSq (S a)) (fun a _ ↦ vecNormSq_nonneg _)
      (Finset.mem_univ a)
  rw [hS, ← vecNorm_sq_eq_vecNormSq] at h
  exact (sq_le_one_iff₀ (vecNorm_nonneg _)).1 h

end ScalarMultifractal.Thin.Block
