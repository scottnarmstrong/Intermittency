module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Slopes.Matrix.Power
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Slopes.BandRowB.CellMatrixBounds
import AZCondensed.Slopes.BandRowB.Stationarity
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section3.Provider.Affine.KuhnInterpolation
import Algsuperdiff.Section3.Provider.Homogenization.UnionDirectionNet
import Algsuperdiff.Section5.Support.VecGauge

/-! Bounds on a single cell matrix used in the interior fluctuation estimate. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal BigOperators Matrix.Norms.L2Operator Pointwise

namespace AZCondensed.Slopes

noncomputable section

private theorem band_affine_observation_pair_sup {d : ℕ} (M : ABKModel d)
    (n j : ℤ) (hj : n + 2 ≤ j) (p : ℝ) (e' : Vec d) (he' : vecNorm e' = 1)
    (obs : Observation d n) (ω : ℤ → ShellField d) (ξ : Vec d)
    (hξ : Real.sqrt d * vecNorm ξ ≤ 1) :
    (ENNReal.ofReal (latticeAverage 0 n (j - 2) (fun x ↦
      |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M 0 j ω ξ))
        (harmonicCubeGrad M 0 j ω ξ)| ^ p))) ^ (1 / p) ≤ maximalAverage M n e' obs p j 0 ω := by
  have := neZero_of_model M
  let U := cube (0 : Vec d) j
  have hU := Maximal.affine_cube_domain (0 : Vec d) j
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let hDom := Model.cube_isDomain (0 : Vec d) j
  let a := coeffField M.nu j ω
  let ha : IsUniformlyElliptic U a := coeffField_isUniformlyElliptic M.nu_pos j ω hDom.2.1
  obtain ⟨w, hw, hg, hweak⟩ :=
    Maximal.affine_solution_rep hU ⟨hDom.1, hDom.2.1⟩ a ha ξ
  let u := H1Function.affineOnIsSobolevRegularDomain hU.isSobolevRegularDomain ξ + w.toH1Function
  have hnorm : IsNormalizedPair M j U a u 0 := by
    constructor
    · intro v
      have hh := hweak v
      apply hh.trans
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx]
    obtain ⟨hA, hB⟩ := Maximal.affine_solution_maximum M ω 0 j ξ
    exact (le_max_left _ _).trans ((hB u hw).trans (ENNReal.ofReal_le_one.mpr (hA.trans hξ)))
  let f := shrinkingAverageLimit (harmonicCubeFun M 0 j ω ξ)
  obtain ⟨hf, hf'⟩ := harmonicCubeFun_continuousRepresentative M 0 j ω ξ
  have hre : Set.EqOn (shrinkingAverageLimit u) f U := by
    intro x hx
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hDom.1 x hx
    have hball : euclideanBall x s ⊆ U := fun y hy ↦ hsub (euclideanBall_subset_metricBall hs hy)
    exact shrinkingAverageLimit_eq_of_local hs (hf.mono hball)
      (ae_restrict_of_ae_restrict_of_subset hball (hf'.trans hw.symm))
  have hobs {x : Vec d} (hx : x ∈ cube 0 (j - 2)) :
      observationValue n e' obs x f (harmonicCubeGrad M 0 j ω ξ) =
      observationValue n e' obs x (shrinkingAverageLimit u) u.grad := by
    cases obs with
    | none =>
      change vecDot e' (volumeAverageVec (cube x n) (harmonicCubeGrad M 0 j ω ξ)) =
        vecDot e' (volumeAverageVec (cube x n) u.grad)
      congr 1
      funext i
      change volumeAverage (cube x n) (fun y ↦ harmonicCubeGrad M 0 j ω ξ y i) =
        volumeAverage (cube x n) (fun y ↦ u.grad y i)
      have hh := ae_restrict_of_ae_restrict_of_subset (band_observation_cell_subset hj hx) hg
      have hEq : (fun y ↦ harmonicCubeGrad M 0 j ω ξ y i) =ᵐ[volume.restrict (cube x n)]
          (fun y ↦ u.grad y i) := hh.mono fun y hy ↦ (congrFun hy i).symm
      unfold volumeAverage
      rw [integral_congr_ae hEq]
    | some rv =>
      let y := x + (3 : ℝ) ^ n • rv.val.2
      have hy : y ∈ U := by
        simpa only [zero_smul, add_zero] using band_increment_points_mem hj hx rv.property.2.2 he'
          (r := 0) le_rfl (zpow_nonneg (by norm_num) _)
      have hy' : y + rv.val.1 • e' ∈ U :=
        band_increment_points_mem hj hx rv.property.2.2 he'
          ((zpow_pos (by norm_num) _).trans rv.property.1).le rv.property.2.1
      change (f (y + rv.val.1 • e') - f y) / rv.val.1 =
        (shrinkingAverageLimit u (y + rv.val.1 • e') - shrinkingAverageLimit u y) / rv.val.1
      rw [hre hy, hre hy']
  have he : latticeAverage 0 n (j - 2) (fun x ↦ |observationValue n e' obs x f
      (harmonicCubeGrad M 0 j ω ξ)| ^ p) =
      latticeAverage 0 n (j - 2) (fun x ↦ |observationValue n e' obs x
        (shrinkingAverageLimit u) u.grad| ^ p) := by
    unfold latticeAverage
    congr 1
    apply finsum_mem_congr rfl
    intro b hb
    have hx : (0 : Vec d) + ((3 : ℝ) ^ n • fun i ↦ (b i : ℝ)) ∈ cube 0 (j - 2) := by
      rw [zero_add, cube, zero_vadd]
      exact hb
    exact congrArg (fun t : ℝ ↦ |t| ^ p) (hobs hx)
  have hzero : (3 : ℝ) ^ (j - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  rw [he]
  rw [maximalAverage, hzero]
  exact le_iSup_of_le u (le_iSup_of_le 0 (le_iSup_of_le hnorm le_rfl))

private theorem band_latticeAverage_nonneg {d : ℕ} {n i : ℤ} (z : Vec d)
    {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ latticeAverage z n i f := by
  unfold latticeAverage
  rw [← finsum_subtype_eq_finsum_cond]
  exact div_nonneg (finsum_nonneg fun _ ↦ hf _) (by positivity)

private theorem band_latticeAverage_scaling {d : ℕ} {n i : ℤ} (z : Vec d)
    (hni : n ≤ i) (a : ℝ) (f : Vec d → ℝ) :
    latticeAverage z n i (fun x ↦ a * f x) = a * latticeAverage z n i f := by
  have hf : (cellIndex d n i).Finite := Set.finite_of_ncard_ne_zero (by
    rw [Prelim.ncard_cellIndex hni]; positivity)
  let := hf.fintype
  simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
    ← Finset.mul_sum, mul_div_assoc]

/-- Proposition 8.4 (matrix second moment). The cell matrix norm is bounded by the observation
average, which is controlled by the affine-coordinate averages and the maximal function. -/
theorem cell_matrix_norm_le_maximal_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (e_max_elementary_means :
      ∀ (M : ABKModel d) (γ cstar : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n j : ℤ), n + 2 ≤ j → ∀ p : ℝ, 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n)
      (z : Fin d → ℤ) (ω : ℤ → ShellField d) (ξ : Vec d),
      let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (z l : ℝ)
      let T := fun ζ : Vec d ↦ latticeAverage y n (j - 2)
        (fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M y j ω ζ))
          (harmonicCubeGrad M y j ω ζ)| ^ p)
      let η := fun x ↦ observationVector M n e' obs y j x ω
      T ξ ^ (1 / p) =
        (latticeAverage y n (j - 2) (fun x ↦ |vecDot (η x) ξ| ^ p)) ^ (1 / p) ∧
      T ξ ^ (1 / p) ≤ vecNorm ξ *
        (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) ∧
      (latticeAverage y n (j - 2) (fun x ↦ vecNorm (η x) ^ p)) ^ (1 / p) *
        vecNorm ξ ≤ vecNorm ξ * ∑ l : Fin d, T (Pi.single l 1) ^ (1 / p)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n j : ℤ), n + 2 < j → ∀ (p : ℝ), 2 ≤ p →
      p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
      ∀ (e' : Vec d), vecNorm e' = 1 → ∀ (obs : Observation d n) (ω : ℤ → ShellField d),
      let η := fun x ↦ observationVector M n e' obs 0 j x ω
      let H : Mat d := fun l i ↦ latticeAverage 0 n (j - 2) (fun y ↦ powerRankOne p (η y) l i)
      let A := latticeAverage 0 n (j - 2) (fun x ↦ vecNorm (η x) ^ p)
      let T := fun ξ : Vec d ↦ latticeAverage 0 n (j - 2)
        (fun x ↦ |observationValue n e' obs x (shrinkingAverageLimit (harmonicCubeFun M 0 j ω ξ))
          (harmonicCubeGrad M 0 j ω ξ)| ^ p)
      let R := maximalAverage M n e' obs p j 0 ω
      ‖H‖ ≤ A ∧ A ≤ C₁ ^ p * ∑ i : Fin d, T (Pi.single i 1) ∧
      ENNReal.ofReal (C₁ ^ p * ∑ i : Fin d, T (Pi.single i 1)) ≤ ENNReal.ofReal (C₂ ^ p) * R ^ p := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d, (d : ℝ) ^ 2 * Real.sqrt d, by positivity, by positivity, ?_⟩
  intro M γ cstar hM hR n j hj p hp hp' e' he' obs ω η H A T R
  let D := Real.sqrt d
  let b := D⁻¹
  have hD : 0 < D := by dsimp only [D]; positivity
  have hb : 0 < b := inv_pos.mpr hD
  have hp0 : 0 < p := by linarith
  have he0 : (3 : ℝ) ^ (j - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  have hn : n ≤ j - 2 := by omega
  have hT (ξ : Vec d) : 0 ≤ T ξ :=
    band_latticeAverage_nonneg _ (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hA : 0 ≤ A := band_latticeAverage_nonneg _ (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
  have htrace := band_lattice_matrix_norm_trace hn (0 : Vec d) hp η
  refine ⟨htrace.1.trans_eq htrace.2, ?_, ?_⟩
  · let i₀ : Fin d := ⟨0, by omega⟩
    have hi₀ : vecNorm (Pi.single i₀ (1 : ℝ)) = 1 :=
      Algsuperdiff.Section3.Provider.Homogenization.vecNorm_single_one _
    have hmeans := (e_max_elementary_means M γ cstar hM hR n j hj.le p hp hp' e' he' obs 0 ω
      (Pi.single i₀ 1)).2.2
    simp only [he0, hi₀, mul_one, one_mul] at hmeans
    let B := ∑ i : Fin d, T (Pi.single i 1)
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hT _
    have hroot : A ^ (1 / p : ℝ) ≤ (d : ℝ) * B ^ (1 / p : ℝ) := by
      refine hmeans.trans ?_
      calc
        _ ≤ ∑ _ : Fin d, B ^ (1 / p : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hT _)
            (Finset.single_le_sum (fun i _ ↦ hT (Pi.single i 1)) (Finset.mem_univ i)) (by positivity)
        _ = _ := by simp
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hroot hp0.le
    rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB, one_div, inv_mul_cancel₀ hp0.ne',
      Real.rpow_one, Real.rpow_one] at hr
    exact hr
  · have hscale (ξ : Vec d) : T (b • ξ) = b ^ p * T ξ := by
      have hline (ζ : Vec d) :
          T ζ = latticeAverage 0 n (j - 2) (fun x ↦ |vecDot (η x) ζ| ^ p) := by
        have h := (e_max_elementary_means M γ cstar hM hR n j hj.le p hp hp' e' he' obs 0 ω ζ).1
        simp only [he0] at h
        have hr : 0 < (1 / p : ℝ) := by positivity
        have hnon := band_latticeAverage_nonneg 0 (fun x ↦
          Real.rpow_nonneg (abs_nonneg (vecDot (η x) ζ)) p) (n := n) (i := j - 2)
        exact Real.rpow_left_injOn hr.ne' (hT ζ) hnon h
      rw [hline ξ, hline (b • ξ)]
      simp_rw [Algsuperdiff.Section3.Provider.Affine.vecDot_smul_right', abs_mul, abs_of_nonneg hb.le,
        Real.mul_rpow hb.le (abs_nonneg _)]
      exact band_latticeAverage_scaling 0 hn _ _
    have hcoord (i : Fin d) : ENNReal.ofReal (T (Pi.single i 1)) ≤
        ENNReal.ofReal (D ^ p) * R ^ p := by
      let ξ : Vec d := Pi.single i 1
      have hnorm : Real.sqrt d * vecNorm (b • ξ) ≤ 1 := by
        rw [Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_nonneg hb.le,
          Algsuperdiff.Section3.Provider.Homogenization.vecNorm_single_one, mul_one]
        exact (mul_inv_cancel₀ hD.ne').le
      have hi := band_affine_observation_pair_sup M n j hj.le p e' he' obs ω (b • ξ) hnorm
      change ENNReal.ofReal (T (b • ξ)) ^ (1 / p) ≤ R at hi
      have hip := ENNReal.rpow_le_rpow hi hp0.le
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, hscale,
        ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)] at hip
      calc
        _ = ENNReal.ofReal (D ^ p) * (ENNReal.ofReal (b ^ p) * ENNReal.ofReal (T ξ)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _),
            ← Real.mul_rpow hD.le hb.le, show D * b = 1 from mul_inv_cancel₀ hD.ne',
            Real.one_rpow, ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl hip
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hT (Pi.single i 1))]
    have hsum : (∑ i : Fin d, ENNReal.ofReal (T (Pi.single i 1))) ≤
        (d : ℝ≥0∞) * (ENNReal.ofReal (D ^ p) * R ^ p) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i)
    refine (mul_le_mul' le_rfl hsum).trans ?_
    have hdim : (d : ℝ≥0∞) ≤ ENNReal.ofReal ((d : ℝ) ^ p) := by
      rw [← ENNReal.ofReal_natCast d]
      exact ENNReal.ofReal_le_ofReal (by
        conv_lhs => rw [← Real.rpow_one (d : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    refine (mul_le_mul' le_rfl (mul_le_mul' hdim le_rfl)).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)),
      ← Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) (by positivity : 0 ≤ (d : ℝ)),
      ← Real.mul_rpow (mul_nonneg (by positivity : 0 ≤ (d : ℝ)) (by positivity)) hD.le,
      ← pow_two]

end

end AZCondensed.Slopes
