module

public import AnomalousScaling.TwoLevel.B12.UpperThetaMoment
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.TwoLevel.Dipole.Representer
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing the upper fit contributions

The scale-gap factor from the local fit estimate is summable. The
resulting bound has no loss in the band length.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

theorem measurable_upperShellTheta_apply {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {I : Set (Vec d)}
    (hIm : MeasurableSet I) (hIU : I ⊆ U) (hI0 : 0 < volume I) (σ : ℝ)
    {g : Fin d → Vec d → Vec d} (hg : ∀ i, AEStronglyMeasurable (g i) (volume.restrict U))
    (r s : Fin d) : Measurable fun j ↦ upperShellTheta σ hU I g j r s := by
  have hp := measurable_twoLevelDipolePairing (α := ShellField d) hg
    (fun l _ ↦ basisVec l) (fun _ ↦ measurable_const)
  have he : Measurable fun j : ShellField d ↦ (j, j) := measurable_id.prodMk measurable_id
  have hh : Measurable fun j : ShellField d ↦ twoLevelDipolePairing U g j (fun l _ ↦ basisVec l) r s :=
    (measurable_pi_apply s).comp ((measurable_pi_apply r).comp (hp.comp he))
  exact (hh.add (Fresh.measurable_average_oneShellMatrix hU hIm hIU hI0 r s)).const_mul (-σ⁻¹)

private theorem twoLevel_fit_weights_sum_le (L m : ℤ) :
    ∑ k ∈ Finset.Ioc L m, (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L)) ≤ 3 := by
  classical
  let s := Finset.Ioc L m
  let n (k : ℤ) := (k - L).toNat
  have hn (k : ℤ) (hk : k ∈ s) : (n k : ℤ) = k - L :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 hk).1.le)
  have hinj : Set.InjOn n (s : Set ℤ) := by
    intro k hk l hl hkl
    have hh := congrArg (fun t : ℕ ↦ (t : ℤ)) hkl
    rw [hn k hk, hn l hl] at hh
    omega
  have hnat (r : ℕ) : 1 + r ≤ 2 ^ r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ]
      omega
  have hterm (k : ℤ) (hk : k ∈ s) :
      (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L)) ≤ (2 / 3 : ℝ) ^ n k := by
    rw [← hn k hk, Int.cast_natCast, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hnat (n k)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_image hinj]
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).sum_le_tsum
    _ (fun _ _ ↦ by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)]
  norm_num

/-- The full upper-band fresh-fit contribution, with the diffusivity factor explicit. -/
theorem exists_psi2Norm_upperTheta_sum_apply_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b y z : Vec d) (m L l : ℤ), cube z l ⊆ cube y L → cube y L ⊆ cube b m →
      ∀ (φ : Fin d → H10Function (cube b m)),
        (∀ r (v : H10Function (cube b m)),
          ∫ x in cube b m, vecDot ((φ r).toH1Function.grad x) (v.toH1Function.grad x) =
            ∫ x in cube z l, 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * l)) *
              vecDot (basisVec r) (x - z) * v x) →
        ∀ (σ : ℝ), 0 < σ → ∀ r s : Fin d,
        psi2Norm (fun ω : ℤ → ShellField d ↦ ∑ k ∈ Finset.Ioc L m,
          upperShellTheta σ (cube_isDomain b m) (cube y (L - 2))
            (fun r ↦ (φ r).toH1Function.grad) (ω k) r s) M.P.toMeasure ≤
          ENNReal.ofReal (C * σ⁻¹ * (3 : ℝ) ^ (γ * m)) := by
  obtain ⟨C, hC, hc⟩ := exists_psi2Norm_upperShellTheta_entry_le d
  refine ⟨3 * C, by positivity, ?_⟩
  intro M γ cstar hM b y z m L l hV hW φ hφ σ hσ r s
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let I := cube y (L - 2)
  let hU := cube_isDomain b m
  let hI := cube_isDomain y (L - 2)
  have hIU : I ⊆ cube b m := by
    refine le_trans ?_ hW
    rw [show I = Metric.ball y ((3 : ℝ) ^ (L - 2) / 2) from azDipole_cube_eq_ball y _,
      show cube y L = Metric.ball y ((3 : ℝ) ^ L / 2) from azDipole_cube_eq_ball y _]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  let X (k : ℤ) (ω : ℤ → ShellField d) :=
    upperShellTheta σ hU I (fun i ↦ (φ i).toH1Function.grad) (ω k) r s
  have hX (k : ℤ) : Measurable (X k) :=
    (measurable_upperShellTheta_apply hU hI.1.measurableSet hIU (hI.1.measure_pos _ hI.2.2)
      σ (fun i ↦ (φ i).toH1Function.grad_memVectorL2.aestronglyMeasurable) r s).comp (measurable_pi_apply k)
  let D := C * σ⁻¹ * (3 : ℝ) ^ (γ * m)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let w (k : ℤ) := (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L))
  have hw (k : ℤ) (hk : k ∈ Finset.Ioc L m) : 0 ≤ w k := by
    have hgap : (0 : ℝ) ≤ ((k - L : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 (Finset.mem_Ioc.1 hk).1.le
    dsimp only [w]
    positivity
  change psi2Norm (fun ω ↦ ∑ k ∈ Finset.Ioc L m, X k ω) M.P.toMeasure ≤ _
  refine (psi2Norm_sum_le (Finset.Ioc L m) (fun k _ ↦ (hX k).aestronglyMeasurable)).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.Ioc L m, ENNReal.ofReal (D * w k) := by
      refine Finset.sum_le_sum fun k hk ↦ (hc M γ cstar hM b y z m L l k
        (Finset.mem_Ioc.1 hk).1.le hV hW φ hφ σ hσ r s).trans ?_
      apply ENNReal.ofReal_le_ofReal
      dsimp only [D, w]
      simp only [mul_assoc]
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.1 hk).2
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (mul_le_mul_of_nonneg_left hkm hγ.le)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (hw k hk)) (inv_nonneg.2 hσ.le)) hC.le
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ mul_nonneg hD (hw k hk)), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (twoLevel_fit_weights_sum_le L m) hD).trans_eq
        (by dsimp only [D]; ring))

end AnomalousScaling.TwoLevel
