module

public import AnomalousScaling.Block.Defect3.OscillationMoment
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.TwoLevel.ChainB.Oscillation
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Block.Defect3.Potential
import AnomalousScaling.Block.Defect3.PotentialSolution
import AnomalousScaling.TwoLevel.B12.ShellResponse
import Algsuperdiff.Section3.Cutoff.Limit
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Measurable fields for the cell defect

The affine correction and fresh potential satisfy the weak equations in
AZ Step 1, with the finite-shell forcing on the good event. Their normalized
value norms have the second bound of AZ (e.blk.moments).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped Pointwise
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_potential_weak_equation {d : ℕ} [NeZero d] {x : Vec d} {L m : ℤ}
    (hLm : L ≤ m) {σ : ℝ} (hσ : 0 < σ) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (ξ : Vec d) (ψ : H10Function (cube x m))
    (hψ : ∀ w : H10Function (cube x m),
      (∫ z in cube x m, vecDot (ψ.toH1Function.grad z) (w.toH1Function.grad z)) =
        -σ⁻¹ * ∑ k ∈ Finset.Ioc L m, ∫ z in cube x m,
          vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z)) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x m) ψ.toH1Function
      (fun p ↦ matVecMul (shellBand ω L m p) ξ) := by
  intro w
  have hband (z : Vec d) : shellBand ω L m z = ∑ k ∈ Finset.Ioc L m, ω k z := by
    simp only [shellBand, cutoffSum, dite_eq_left hω]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hLm,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have : IsFiniteMeasure (volume.restrict (cube x m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain x m).2.1.measure_lt_top.ne
  have hf (k : ℤ) := memLp_twoLevel_shell_mulVec (z := x) (m := m) (ω k)
    (F := fun _ ↦ ξ) (memLp_const ξ)
  have he (z : Vec d) :
      vecDot (matVecMul (shellBand ω L m z) ξ) (w.toH1Function.grad z) =
        ∑ k ∈ Finset.Ioc L m, vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z) := by
    let T : Mat d →+ ℝ :=
      { toFun := fun A ↦ vecDot (matVecMul A ξ) (w.toH1Function.grad z)
        map_zero' := by simp [vecDot, matVecMul]
        map_add' := fun a b ↦ by
          change vecDot ((a + b).mulVec ξ) (w.toH1Function.grad z) = _
          rw [Matrix.add_mulVec, vecDot_add_left]
          rfl }
    change T (shellBand ω L m z) = ∑ k ∈ Finset.Ioc L m, T (ω k z)
    rw [hband z, map_sum]
  have hel (z : Vec d) :
      vecDot (matVecMul (σ • (1 : Mat d)) (ψ.toH1Function.grad z)) (w.toH1Function.grad z) =
        σ * vecDot (ψ.toH1Function.grad z) (w.toH1Function.grad z) := by
    change vecDot ((σ • (1 : Mat d)).mulVec _) _ = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, vecDot_smul_left]
  simp_rw [hel, he]
  rw [integral_const_mul, hψ w, integral_finsetSum _ (fun k _ ↦
    integrableOn_vecDot_of_memVectorL2 (hf k) w.toH1Function.grad_memVectorL2)]
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hσ.ne', neg_mul, one_mul]

/-- Joint witnesses for the two equations and the value moments of the cell
defect, with the affine-correction oscillation estimate on the same witness. -/
theorem blk_exists_defect_fields_of_sqrt_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p * Real.sqrt γ ≤ 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x : Vec d) (L : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let m := L + (g : ℤ)
      let V := cube x m
      ∃ (ℓ : H1Function V) (f ψ : (ℤ → ShellField d) → H10Function V),
        (∀ z, ℓ.toFun z = vecDot ξ z) ∧ (∀ z, ℓ.grad z = ξ) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.toScalarL2) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.gradToHilbertVectorL2) ∧
        (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V (ℓ + (f ω).toH1Function) 0) ∧
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn
          (fun _ ↦ (Annealed.sigmaBar M L : ℝ) • (1 : Mat d)) V (ψ ω).toH1Function
            (fun z ↦ matVecMul (shellBand ω L m z) ξ)) ∧
        (∀ q : ℝ, 2 ≤ q → q ≤ 128 * p →
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure +
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (ψ ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
        ∀ (y : Vec d), y ∈ V → cube y (m - 1) ⊆ V → ∀ l : ℤ, L ≤ l →
          ∀ q : ℝ, 4 ≤ q → q ≤ 128 * p →
            eLpNorm (fun ω ↦ chainOsc x m (f ω).toH1Function.toFun l y)
              (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * (1 + (g : ℝ)) * Real.sqrt (q * γ)) := by
  obtain ⟨A, δa, hA, hδa, hδa256, ha⟩ := blk_exists_oscillation_moment_of_sqrt_bound d hd cstar hcstar κ hκ J₀
  obtain ⟨B, δb, hB, hδb, _, hb⟩ := blk_exists_potential_moment_of_sqrt_bound d hd cstar hcstar κ hκ J₀
  refine ⟨A + B, min δa δb, by positivity, lt_min hδa hδb, (min_le_left _ _).trans hδa256, ?_⟩
  intro γ p hγ hγle hp hpsγ M hM hrot x L g hg hgh ξ hξ m V
  obtain ⟨ℓ, f, hℓ, hℓg, hfm, hfgm, hf, hχ, hosc⟩ :=
    ha γ p hγ (hγle.trans (min_le_left _ _)) hp hpsγ M hM hrot x m g hg hgh ξ hξ
  have hV : V = translateSet x (openCubeSet (originCube d m)) := by
    ext z
    rw [show V = cube x m from rfl, cube, mem_translateSet_iff_sub_mem,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  have hpotential := blk_exists_measurable_potential x L m (Annealed.sigmaBar M L) ξ
  dsimp only at hpotential
  rw [← hV] at hpotential
  obtain ⟨ψ, hψm, hψ⟩ := hpotential
  have hξ' : euclideanNorm ξ = 1 := by
    unfold euclideanNorm
    rw [← vecNorm_sq_eq_vecNormSq, hξ]
    norm_num
  have hb' := hb γ p hγ (hγle.trans (min_le_right _ _)) hpsγ M hM x L g hg hgh ξ hξ'
  dsimp only at hb'
  have hVm : translateSet x (openCubeSet (originCube d (L + (g : ℤ)))) = V := hV.symm
  rw [hVm] at hb'
  have hφ := hb' ψ hψm.aestronglyMeasurable (Filter.Eventually.of_forall hψ)
  refine ⟨ℓ, f, ψ, hℓ, hℓg, hfm, hfgm, hf, ?_, ?_, ?_⟩
  · filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    exact blk_potential_weak_equation (x := x) (m := m) (by change L ≤ L + (g : ℤ); omega)
      (Annealed.sigmaBar M L).2 hω ξ (ψ ω) (hψ ω)
  · intro q hq hqp
    refine (add_le_add (hχ q hq hqp) (hφ q hq)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  · intro y hy hyV l hl q hq hqp
    refine (hosc y hy hyV l (by dsimp only [m]; omega) q hq hqp).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (by positivity)) (Real.sqrt_nonneg _)

theorem blk_exists_defect_fields (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar)
    (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x : Vec d) (L : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let m := L + (g : ℤ)
      let V := cube x m
      ∃ (ℓ : H1Function V) (f ψ : (ℤ → ShellField d) → H10Function V),
        (∀ z, ℓ.toFun z = vecDot ξ z) ∧ (∀ z, ℓ.grad z = ξ) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.toScalarL2) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.gradToHilbertVectorL2) ∧
        (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V (ℓ + (f ω).toH1Function) 0) ∧
        (∀ᵐ ω ∂M.P.toMeasure, IsDivFormWeakSolutionOn
          (fun _ ↦ (Annealed.sigmaBar M L : ℝ) • (1 : Mat d)) V (ψ ω).toH1Function
            (fun z ↦ matVecMul (shellBand ω L m z) ξ)) ∧
        (∀ q : ℝ, 2 ≤ q → q ≤ 128 * p →
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure +
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (ψ ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
        ∀ (y : Vec d), y ∈ V → cube y (m - 1) ⊆ V → ∀ l : ℤ, L ≤ l →
          ∀ q : ℝ, 4 ≤ q → q ≤ 128 * p →
            eLpNorm (fun ω ↦ chainOsc x m (f ω).toH1Function.toFun l y)
              (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * (1 + (g : ℝ)) * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, h⟩ := blk_exists_defect_fields_of_sqrt_bound d hd cstar hcstar κ hκ J₀
  refine ⟨C, γ₀, hC, hγ₀, hγ₀max, ?_⟩
  rintro c hc hc1 γ p ⟨hγ, hγle, hp, hpc⟩
  apply h γ p hγ hγle (one_le_two.trans hp)
  exact (Proof.recurrence_blockLength_range hκ hc hc1 hγ₀max ⟨hγ, hγle, hp, hpc⟩).2.2.2.2.1

end AnomalousScaling.Block
