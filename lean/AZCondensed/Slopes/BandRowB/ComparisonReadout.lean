module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.observationVector
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
public import Algsuperdiff.Section4.Support.Events
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Model.Solution.InteriorRepresentative
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Slopes.BandRowB.CellDefect
import AZCondensed.Slopes.BandRowB.MatrixComparison
import AZCondensed.Slopes.BandRowB.Stationarity
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceExistence

/-! Applying the maximal average to the comparison pair. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section4.Provider.ExcessDecay
open DivergenceFormProcess.Decay
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Slopes

noncomputable section

private theorem band_scaled_solutionPair {d : ℕ} (M : ABKModel d) (j : ℤ)
    (V : Set (Vec d)) (a : CoeffField d) (w : H1Function V) (g : VectorL2 V)
    (hw : IsDivFormWeakSolutionOn a V w g) (B : ℝ) (hB : 0 < B)
    (hN : normalizedSize M j V w g ≤ ENNReal.ofReal B) :
    IsNormalizedPair M j V a (B⁻¹ • w) (B⁻¹ • g) := by
  let t := B⁻¹
  have ht : 0 < t := inv_pos.mpr hB
  have hg : (↑(t • g) : Vec d → Vec d) =ᵐ[volume.restrict V] t • (↑g : Vec d → Vec d) :=
    Lp.coeFn_smul t g
  constructor
  · intro φ
    have hL : (fun x ↦ vecDot (matVecMul (a x) ((t • w).grad x)) (φ.toH1Function.grad x)) =
        fun x ↦ t * vecDot (matVecMul (a x) (w.grad x)) (φ.toH1Function.grad x) := by
      funext x
      rw [H1Function.smul_grad]
      change vecDot (matVecMul (a x) (t • w.grad x)) _ = _
      rw [matVecMul_smul, vecDot_smul_left]
    have hR : (fun x ↦ vecDot ((t • g) x) (φ.toH1Function.grad x)) =ᵐ[volume.restrict V]
        fun x ↦ t * vecDot (g x) (φ.toH1Function.grad x) := by
      filter_upwards [hg] with x hx
      rw [hx, Pi.smul_apply, vecDot_smul_left]
    change (∫ x in V, _) = -(∫ x in V, vecDot ((t • g : VectorL2 V) x) (φ.toH1Function.grad x))
    rw [hL, integral_const_mul, integral_congr_ae hR, integral_const_mul, hw φ, mul_neg]
  · have hs : sizeDelta M j V (↑(t • g : VectorL2 V) : Vec d → Vec d) ≤
        ENNReal.ofReal t * sizeDelta M j V g :=
      (band_sizeDelta_congr_ae M j hg).le.trans (band_sizeDelta_smul_le M j V t ht _)
    change normalizedSize M j V (t • w) (t • g) ≤ 1
    unfold normalizedSize at hN ⊢
    rw [H1Function.smul_toFun]
    change ENNReal.ofReal (oscillationScaled j V (fun y ↦ t * w y)) + _ ≤ 1
    rw [band_oscillation_mul V j t ht.le, ENNReal.ofReal_mul ht.le]
    refine (add_le_add le_rfl hs).trans ?_
    rw [← mul_add]
    refine (mul_le_mul' le_rfl hN).trans_eq ?_
    rw [← ENNReal.ofReal_mul ht.le, show t * B = 1 from inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one]

private theorem band_compared_readout {d : ℕ} (M : ABKModel d)
    (n j c : ℤ) (hj : n + 2 ≤ j)
    (z y e' ξ : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (ω : ℤ → ShellField d)
    (hy : y ∈ cube z (j - 2)) (hV' : cube z j ⊆ cube 0 c)
    (w : H1Function (cube z j)) {t : ℝ}
    (hw : w.toFun =ᵐ[volume.restrict (cube z j)]
      fun x ↦ harmonicCubeFun M 0 c ω ξ x - harmonicCubeFun M z j ω ξ x)
    (hg : w.grad =ᵐ[volume.restrict (cube z j)]
      fun x ↦ harmonicCubeGrad M 0 c ω ξ x - harmonicCubeGrad M z j ω ξ x)
    (hu : MemLp (harmonicCubeGrad M 0 c ω ξ) 2 (volume.restrict (cube z j)))
    (hv : MemLp (harmonicCubeGrad M z j ω ξ) 2 (volume.restrict (cube z j))) :
    observationValue n e' obs y (shrinkingAverageLimit (t • w).toFun) (t • w).grad =
      t * (observationValue n e' obs y (shrinkingAverageLimit (harmonicCubeFun M 0 c ω ξ))
          (harmonicCubeGrad M 0 c ω ξ) -
        observationValue n e' obs y (shrinkingAverageLimit (harmonicCubeFun M z j ω ξ))
          (harmonicCubeGrad M z j ω ξ)) := by
  let V := cube z j
  let F := harmonicCubeFun M 0 c ω ξ
  let G := harmonicCubeFun M z j ω ξ
  let DF := harmonicCubeGrad M 0 c ω ξ
  let DG := harmonicCubeGrad M z j ω ξ
  have hVy (x : Vec d) (i : ℤ) : x - z ∈ cube 0 i ↔ x ∈ cube z i := by
    simp only [Prelim.mem_cube_iff_coord, Pi.sub_apply, Pi.zero_apply, sub_zero]
  have hy₀ : y - z ∈ cube 0 (j - 2) := (hVy y _).2 hy
  cases obs with
  | none =>
    have hsub : cube y n ⊆ V := by
      intro x hx
      have hh : x - z ∈ cube (y - z) n := by
        simpa only [Prelim.mem_cube_iff_coord, Pi.sub_apply, sub_sub_sub_cancel_right] using hx
      exact (hVy x j).1 (band_observation_cell_subset hj hy₀ hh)
    have hμ : IsFiniteMeasure (volume.restrict (cube y n)) :=
      (Maximal.affine_cube_domain y n).isFiniteMeasure_restrict_volume
    have hFu : IntegrableOn DF (cube y n) volume :=
      (hu.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
    have hFv : IntegrableOn DG (cube y n) volume :=
      (hv.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
    have hAvg : volumeAverageVec (cube y n) (t • w).grad =
        t • (volumeAverageVec (cube y n) DF - volumeAverageVec (cube y n) DG) := by
      funext i
      have hGrad : (fun x ↦ (t • w).grad x i) =ᵐ[volume.restrict (cube y n)]
          (fun x ↦ t * (DF x i - DG x i)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hg] with x hx
        rw [H1Function.smul_grad]
        change t * w.grad x i = _
        rw [hx, Pi.sub_apply]
      have hfi : IntegrableOn (fun x ↦ DF x i) (cube y n) volume :=
        (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).integrable_comp hFu
      have hgi : IntegrableOn (fun x ↦ DG x i) (cube y n) volume :=
        (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).integrable_comp hFv
      change volumeAverage (cube y n) (fun x ↦ (t • w).grad x i) =
        t * (volumeAverage (cube y n) (fun x ↦ DF x i) - volumeAverage (cube y n) (fun x ↦ DG x i))
      simp only [volumeAverage]
      rw [integral_congr_ae hGrad, integral_const_mul, integral_sub hfi hgi]
      ring
    simp only [observationValue, hAvg, vecDot_smul_right, Algsuperdiff.StochasticProcess.Common.Regularity.Ported.vecDot_sub_right, DF, DG]
  | some rv =>
    obtain ⟨hF, hF'⟩ := harmonicCubeFun_continuousRepresentative M 0 c ω ξ
    obtain ⟨hG, hG'⟩ := harmonicCubeFun_continuousRepresentative M z j ω ξ
    let a (x : Vec d) := t * (shrinkingAverageLimit F x - shrinkingAverageLimit G x)
    have hcont : ContinuousOn a V := continuousOn_const.mul ((hF.mono hV').sub hG)
    have hrep : a =ᵐ[volume.restrict V] (t • w).toFun := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hV' hF', hG', hw] with x hx hy hz
      rw [H1Function.smul_toFun]
      change t * _ = t * w x
      rw [hx, hy, hz]
    have hread : Set.EqOn (shrinkingAverageLimit (t • w).toFun) a V := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Model.cube_isDomain z j).1 x hx
      have hh : euclideanBall x r ⊆ V := fun y hy ↦ hball (euclideanBall_subset_metricBall hr hy)
      exact shrinkingAverageLimit_eq_of_local hr (hcont.mono hh)
        (ae_restrict_of_ae_restrict_of_subset hh hrep)
    let yv := y + (3 : ℝ) ^ n • rv.val.2
    have hx : yv ∈ V := by
      apply (hVy yv j).1
      have he : yv - z = (y - z) + (3 : ℝ) ^ n • rv.val.2 := by dsimp only [yv]; abel
      rw [he]
      simpa only [zero_smul, add_zero] using band_increment_points_mem hj hy₀ rv.property.2.2 he'
        (r := 0) le_rfl (zpow_nonneg (by norm_num) _)
    have hx' : yv + rv.val.1 • e' ∈ V := by
      apply (hVy _ j).1
      have he : yv + rv.val.1 • e' - z = (y - z) + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' :=
        by dsimp only [yv]; abel
      rw [he]
      exact band_increment_points_mem hj hy₀ rv.property.2.2 he'
        ((zpow_pos (by norm_num) _).trans rv.property.1).le rv.property.2.1
    change (shrinkingAverageLimit (t • w).toFun (yv + rv.val.1 • e') -
        shrinkingAverageLimit (t • w).toFun yv) / rv.val.1 =
      t * ((shrinkingAverageLimit F (yv + rv.val.1 • e') - shrinkingAverageLimit F yv) / rv.val.1 -
        (shrinkingAverageLimit G (yv + rv.val.1 • e') - shrinkingAverageLimit G yv) / rv.val.1)
    rw [hread hx, hread hx']
    dsimp only [a]
    ring

/-- The arithmetic comparison average for unit boundary data is
controlled by the maximal function times any positive bound on the defect. -/
theorem affine_comparison_readout_le_maximal_of_inputs {d : ℕ} (M : ABKModel d)
    (n j c : ℤ) (hj : n + 2 ≤ j) (hjc : j < c) (a : Fin d → ℤ)
    (ha : a ∈ cellIndex d (j - 2) (c - 2)) (p : ℝ) (hp : 2 ≤ p)
    (e' ξ : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (ω : ℤ → ShellField d) (B : ℝ) (hB : 0 < B)
    (e_inc_vector :
      ∀ (M : ABKModel d) (n m : ℤ) (z y e' ξ : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → ∀ obs : Observation d n, (obs.isSome → vecNorm e' = 1) →
      ∀ ω : ℤ → ShellField d,
        vecDot (observationVector M n e' obs z m y ω) ξ =
          observationValue n e' obs y (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
            (harmonicCubeGrad M z m ω ξ)) :
    let z := triadicLatticePoint (j - 2) a
    let V := cube z j
    let u := harmonicCubeFun M 0 c ω ξ
    let v := harmonicCubeFun M z j ω ξ
    let g' := fun x ↦ (u x - volumeAverage V u) •
      skewFieldDiv (fun x ↦ coeffField M.nu c ω x - coeffField M.nu j ω x) x
    MemVectorL2 V g' →
    (∀ φ : H10Function V,
      (∫ x in V, vecDot (matVecMul (coeffField M.nu j ω x)
        (harmonicCubeGrad M 0 c ω ξ x - harmonicCubeGrad M z j ω ξ x))
        (φ.toH1Function.grad x)) = -(∫ x in V, vecDot (g' x) (φ.toH1Function.grad x))) →
    ENNReal.ofReal (oscillationScaled j V (fun x ↦ u x - v x)) + sizeDelta M j V g' ≤ ENNReal.ofReal B →
    (ENNReal.ofReal (latticeAverage z n (j - 2) fun y ↦
      |vecDot (observationVector M n e' obs 0 c y ω - observationVector M n e' obs z j y ω) ξ| ^ p)) ^
      (1 / p) ≤ ENNReal.ofReal B * maximalAverage M n e' obs p j a ω := by
  intro z V u v g' hmem heq hN
  let W := cube (0 : Vec d) c
  have hz : z ∈ cube 0 (c - 2) := by rw [cube, zero_vadd]; exact ha
  have hV' : V ⊆ W := band_cell_subset hjc hz
  have hW := Maximal.affine_cube_domain (0 : Vec d) c
  have hV := Maximal.affine_cube_domain z j
  let : NeZero d := neZero_of_model M
  let : IsFiniteMeasure (volumeMeasureOn W) := hW.isFiniteMeasure_restrict_volume
  let : IsFiniteMeasure (volumeMeasureOn V) := hV.isFiniteMeasure_restrict_volume
  let aW := coeffField M.nu c ω
  let aV := coeffField M.nu j ω
  obtain ⟨w, hw, hgW, _⟩ := Maximal.affine_solution_rep hW
    ⟨(Model.cube_isDomain (0 : Vec d) c).1, (Model.cube_isDomain (0 : Vec d) c).2.1⟩ aW
    (coeffField_isUniformlyElliptic M.nu_pos c ω (Model.cube_isDomain (0 : Vec d) c).2.1) ξ
  obtain ⟨w', hw', hgV, _⟩ := Maximal.affine_solution_rep hV
    ⟨(Model.cube_isDomain z j).1, (Model.cube_isDomain z j).2.1⟩ aV
    (coeffField_isUniformlyElliptic M.nu_pos j ω (Model.cube_isDomain z j).2.1) ξ
  let F := H1Function.affineOnIsSobolevRegularDomain hW.isSobolevRegularDomain ξ + w.toH1Function
  let G := H1Function.affineOnIsSobolevRegularDomain hV.isSobolevRegularDomain ξ + w'.toH1Function
  let U := F.restrict hV.isOpen hV' - G
  let g := hmem.toLp g'
  have hg' : (↑g : Vec d → Vec d) =ᵐ[volume.restrict V] g' := hmem.coeFn_toLp
  have hw' : G.toFun =ᵐ[volume.restrict V] v := hw'
  have hwV : F.toFun =ᵐ[volume.restrict V] u :=
    ae_restrict_of_ae_restrict_of_subset hV' hw
  have hU : U.toFun =ᵐ[volume.restrict V] fun x ↦ u x - v x := by
    filter_upwards [hwV, hw'] with x hx hy
    simp only [U, H1Function.sub_toFun, H1Function.restrict]
    rw [hx, hy]
  have hgV' : G.grad =ᵐ[volume.restrict V] harmonicCubeGrad M z j ω ξ := hgV
  have hgW' : F.grad =ᵐ[volume.restrict V] harmonicCubeGrad M 0 c ω ξ :=
    ae_restrict_of_ae_restrict_of_subset hV' hgW
  have hGrad : U.grad =ᵐ[volume.restrict V]
      fun x ↦ harmonicCubeGrad M 0 c ω ξ x - harmonicCubeGrad M z j ω ξ x := by
    filter_upwards [hgW', hgV'] with x hx hy
    simp only [U, H1Function.sub_grad, H1Function.restrict]
    rw [hx, hy]
  have hweak : IsDivFormWeakSolutionOn aV V U g := by
    intro φ
    exact (integral_congr_ae (hGrad.mono fun x hx ↦ congrArg
      (fun X ↦ vecDot (matVecMul (aV x) X) (φ.toH1Function.grad x)) hx)).trans ((heq φ).trans
      (congrArg Neg.neg (integral_congr_ae (hg'.mono fun x hx ↦ congrArg
        (fun X ↦ vecDot X (φ.toH1Function.grad x)) hx.symm))))
  have hosc : oscillationScaled j V U.toFun = oscillationScaled j V (fun x ↦ u x - v x) := by
    have hAvg : volumeAverage V U.toFun = volumeAverage V (fun x ↦ u x - v x) := by
      unfold volumeAverage
      rw [integral_congr_ae hU]
    simp only [oscillationScaled, hAvg]
    apply congrArg ((3 : ℝ) ^ (-j) * ·)
    exact Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
      (hU.mono fun x hx ↦ congrArg (· - volumeAverage V (fun x ↦ u x - v x)) hx)
  have hsize : normalizedSize M j V U g ≤ ENNReal.ofReal B := by
    rw [normalizedSize, hosc, band_sizeDelta_congr_ae M j hg']
    exact hN
  let t := B⁻¹
  have ht : 0 < t := inv_pos.mpr hB
  have hnorm := band_scaled_solutionPair M j V aV U g hweak B hB hsize
  have hUgrad : MemLp (harmonicCubeGrad M 0 c ω ξ) 2 (volume.restrict V) :=
    (memLp_congr_ae hgW').mp (F.restrict hV.isOpen hV').grad_memVectorL2
  have hVgrad : MemLp (harmonicCubeGrad M z j ω ξ) 2 (volume.restrict V) :=
    (memLp_congr_ae hgV').mp G.grad_memVectorL2
  let δ (y : Vec d) := vecDot (observationVector M n e' obs 0 c y ω -
    observationVector M n e' obs z j y ω) ξ
  let T := latticeAverage z n (j - 2) (fun y ↦ |δ y| ^ p)
  let Y := latticeAverage z n (j - 2) (fun y ↦
    |observationValue n e' obs y (shrinkingAverageLimit (t • U).toFun) (t • U).grad| ^ p)
  have he (b) (hb : b ∈ cellIndex d n (j - 2)) :
      observationValue n e' obs (z + triadicLatticePoint n b)
          (shrinkingAverageLimit (t • U).toFun) (t • U).grad =
        t * δ (z + triadicLatticePoint n b) := by
    let y := z + triadicLatticePoint n b
    obtain ⟨hyl, hyu, ⟨f, hf⟩⟩ := band_grid_interior (by omega : n ≤ j - 2)
      (by omega : j - 2 ≤ c - 2) ha hb
    have hz0 : (0 : Vec d) = (3 : ℝ) ^ (c - 2) • fun i ↦ ((0 : Fin d → ℤ) i : ℝ) := by
      simp only [Pi.zero_apply, Int.cast_zero]
      exact (smul_zero _).symm
    have hu := e_inc_vector M n c 0 y e' ξ (by omega) ⟨0, hz0⟩ ⟨f, hf.symm⟩ hyu obs (fun _ ↦ he') ω
    have hv := e_inc_vector M n j z y e' ξ hj ⟨a, rfl⟩ ⟨f, hf.symm⟩ hyl obs (fun _ ↦ he') ω
    change _ = t * vecDot (observationVector M n e' obs 0 c y ω -
      observationVector M n e' obs z j y ω) ξ
    rw [band_compared_readout M n j c hj z y e' ξ he' obs ω hyl hV' U hU hGrad hUgrad hVgrad,
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.vecDot_sub_left', hu, hv]
  have hY : Y = t ^ p * T := by
    let β := cellIndex d n (j - 2)
    have hβ : β.Finite := Set.finite_of_ncard_ne_zero (by
      change (cellIndex d n (j - 2)).ncard ≠ 0
      rw [Prelim.ncard_cellIndex (by omega : n ≤ j - 2)]; positivity)
    let := hβ.fintype
    simp only [Y, T, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
    simp_rw [show ∀ b : β, observationValue n e' obs (z + (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ))
      (shrinkingAverageLimit (t • U).toFun) (t • U).grad = t * δ (z + (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ))
        from fun b ↦ he b.val b.property,
      abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _), ← Finset.mul_sum, mul_div_assoc]
  have hT : 0 ≤ T := by
    unfold T latticeAverage
    rw [← finsum_subtype_eq_finsum_cond]
    exact div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  have hs : (ENNReal.ofReal Y) ^ (1 / p) ≤ maximalAverage M n e' obs p j a ω :=
    le_iSup_of_le (t • U) (le_iSup_of_le (t • g) (le_iSup_of_le hnorm le_rfl))
  have hp₀ : 0 < p := by linarith
  rw [hY, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le p),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg ht.le _) (by positivity), ← Real.rpow_mul ht.le,
    mul_one_div_cancel hp₀.ne', Real.rpow_one] at hs
  calc
    _ = ENNReal.ofReal B * (ENNReal.ofReal t * (ENNReal.ofReal T) ^ (1 / p)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le, show B * t = 1 from mul_inv_cancel₀ hB.ne',
        ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hs

end

end AZCondensed.Slopes
