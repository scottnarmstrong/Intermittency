module

public import SpontaneousStochasticity.Omit.CenteredResidual
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.CoarsePoincare
import SpontaneousStochasticity.Omit.LocalRealization
import Algsuperdiff.Section4.Support.Dirichlet
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts
import SpontaneousStochasticity.Composite.BlockGauges
import Algsuperdiff.Section24.Sensitivity.Provider.LambdaUnconditional.CubeScaling
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The coarse-ellipticity bound for the mean gradient -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.BadEvents Algsuperdiff.Section4.Support
open Algsuperdiff.Section24.Sensitivity.Provider.LambdaUnconditional
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Blocksetup Interfaces.Energy Grad Diffstat
open scoped ENNReal

/-- Uses `e.cg.poincare`. -/
private theorem omission_cg_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : {v : ℝ // 0 < v}) (σ : ℝ), 0 < σ →
      ∀ (n : ℤ) (k : C(Vec d, Mat d)) (hk : ∀ x, (k x).transpose = -k x)
        (u : H1Function (openCubeSet (originCube d n))),
      IsAHarmonicGradient (fun x => ν.1 • (1 : Mat d) + k x)
        (openCubeSet (originCube d n)) u.grad →
      let Q := originCube d n
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      let a := blockCenteredCoeffFamily ν 0 k hk false
      let L := σ * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
      let D := blockNormalizedEnergy ν σ (openCubeSet Q) u.grad
      ‖HilbertVec.ofVec (volumeAverageVec U u.grad)‖ ≤ C * Real.sqrt L * D := by
  obtain ⟨C, hC, hcg⟩ := Blocksetup.cgPoincareStmt_cond d
  refine ⟨C, hC, ?_⟩
  intro ν σ hσ n k hk u hu Q U a L D
  have hz : cubeBasePoint Q = 0 := by
    funext i
    change ((0 : ℤ) : ℝ) * (3 : ℝ) ^ n = 0
    simp
  have hU : openCubeSet Q = U := by
    rw [Composite.composite_openCubeSet_eq, hz]
    rfl
  let A : CoeffField d := fun x => ν.1 • (1 : Mat d) + k x
  have hsymm (x : Vec d) : symmPart (A x) = ν.1 • (1 : Mat d) :=
    DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl (hk x)
  obtain ⟨Λ, hEll⟩ := exists_isEllipticFieldOn_of_symmPart_eq_of_isCompact
    (W := U) (K := closure U)
    (by rw [← hU]; exact measurableSet_openCubeSet Q)
    (by rw [← hU]; exact (isBounded_openCubeSet Q).isCompact_closure)
    subset_closure ν.2 hsymm
    (by
      have he (x : Vec d) : A x - ν.1 • (1 : Mat d) = k x := add_sub_cancel_left _ _
      simp_rw [he]
      exact k.continuous.continuousOn)
  obtain ⟨x, hx⟩ := (show U.Nonempty from hU ▸ openCubeSet_nonempty Q)
  have hlam : ν.1 ≤ Λ := (hEll.2 x hx).2.1
  let v : H1Function U := Homogenization.Book.Ch03.castH1Domain hU u
  have hv : v.grad = u.grad := Homogenization.Book.Ch03.castH1Domain_grad hU u
  have hWeak : IsDivFormWeakSolutionOn A U v 0 := by
    intro φ
    have hh : IsAHarmonicGradient A U v.grad := by rw [hv, ← hU]; exact hu
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hh.2 φ
  have hloc : CoeffOn.AEEq ((Affine.centeredAffineCoeffFamily ν.2 hlam hEll).coeffOn Q) (a.coeffOn Q) := by
    filter_upwards [self_mem_ae_restrict (measurableSet_openCubeSet Q)] with y hy
    rw [Affine.centered_affine_coeff_apply ν.2 hlam hEll hy, add_zero]
    change A y = ν.1 • (1 : Mat d) + k (y + 0)
    rw [add_zero]
  have hinv :=  lambdaSq_inv_eq_of_aeeq_of_openCubeSet_subset (subset_refl (openCubeSet Q))
    _ _ hloc (s := 1 / 4) (q := .finite 2) (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])
  have he := (hcg n 0 ν.1 σ ν.1 Λ ν.2 hσ ν.2 hlam A hEll (fun y _ => hsymm y) v hWeak).2
  rw [hinv, hv] at he
  exact he.trans_eq (congrArg (fun V => C * Real.sqrt L * blockNormalizedEnergy ν σ V u.grad) hU.symm)

private theorem omission_mean_gradient_moment {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → V} (hG : AEStronglyMeasurable G μ) {L D : Ω → ℝ} {C A B : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hn : ∀ᵐ ω ∂μ, 0 ≤ L ω ∧ 0 ≤ D ω)
    (hL : eLpNorm L 32 μ ≤ ENNReal.ofReal A) (hD : eLpNorm D 32 μ ≤ ENNReal.ofReal B)
    (hp : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C * Real.sqrt (L ω) * D ω) :
    MemLp G 16 μ ∧ eLpNorm G 16 μ ≤ ENNReal.ofReal (C * (1 + A) * B) := by
  have hX : eLpNorm ((fun _ : Ω => (1 : ℝ)) + L) 32 μ ≤ ENNReal.ofReal (1 + A) := by
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const' _ (by norm_num) (by norm_num), measure_univ, ENNReal.one_rpow, mul_one, enorm_one,
      ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
    exact add_le_add_right hL _
  let : ENNReal.HolderTriple 32 32 16 := by
    have h : (32 : ℝ).HolderTriple 32 16 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  let X := (fun _ : Ω => (1 : ℝ)) + L
  let Y := C • (X • D)
  have hP : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ ‖Y ω‖ := by
    filter_upwards [hn, hp] with ω hω hpoint
    have hs : Real.sqrt (L ω) ≤ 1 + L ω := by
      apply (Real.sqrt_le_iff).2
      constructor
      · linarith only [hω.1]
      · nlinarith only [sq_nonneg (L ω), hω.1]
    have hpos : 0 ≤ C * (1 + L ω) * D ω :=
      mul_nonneg (mul_nonneg hC (by linarith only [hω.1])) hω.2
    change ‖G ω‖ ≤ |C * ((1 + L ω) * D ω)|
    rw [← mul_assoc, abs_of_nonneg hpos]
    exact hpoint.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) hω.2)
  have hD' : MemLp D 32 μ := hD.trans_lt ENNReal.ofReal_lt_top
  have hX' : MemLp X 32 μ := hX.trans_lt ENNReal.ofReal_lt_top
  have hnorm := eLpNorm_mono_ae (p := 16) hG hP
  change _ ≤ eLpNorm (C • (X • D)) 16 μ at hnorm
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at hnorm
  have hmul := eLpNorm_smul_le_mul_eLpNorm (p := 32) (q := 32) (r := 16)
    hX'.aestronglyMeasurable hD'.aestronglyMeasurable
  have h := hnorm.trans (mul_le_mul_right (hmul.trans (mul_le_mul' hX hD)) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC, ← mul_assoc] at h
  exact ⟨h.trans_lt ENNReal.ofReal_lt_top, h⟩

/-- Order-sixteen mean gradient bound on the neutral box from the
coarse Poincaré inequality and the corresponding normalized inverse
ellipticity and energy. Uses `e.cg.poincare`. -/
theorem exists_omission_mean_gradient_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
        (ν : {v : ℝ // 0 < v}) (σ : ℝ), 0 < σ →
        ∀ (n : ℤ) (e : Vec d) (A B : ℝ), 0 ≤ A →
          let F := stationaryCorrection hP hκ ν e
          let L := fun ω =>
            let k : C(Vec d, Mat d) := ⟨κ ω, hκ.2.1 ω⟩
            let a := blockCenteredCoeffFamily ν 0 k (hκ.2.2.1 ω) false
            σ * (lambdaSq (originCube d n) (1 / 4) (.finite 2) a)⁻¹
          let D := fun ω => blockNormalizedEnergy ν σ (openCube 0 ((3 : ℝ) ^ n))
            (blockGradientRealization e F ω)
          eLpNorm L 32 P.toMeasure ≤ ENNReal.ofReal A →
          eLpNorm D 32 P.toMeasure ≤ ENNReal.ofReal B →
            let G := fun ω => HilbertVec.ofVec e + omissionBoxAverage hP n F ω
            MemLp G 16 P.toMeasure ∧
              eLpNorm G 16 P.toMeasure ≤ ENNReal.ofReal (C * (1 + A) * B) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hcg⟩ := omission_cg_bound d
  refine ⟨C, hC, ?_⟩
  intro gamma cstar P hP κ ρ hκ ν σ hσ n e A B hA F L D hL hD G
  have hm : StronglyMeasurable G := stronglyMeasurable_const.add (Lp.stronglyMeasurable _)
  have hn : ∀ᵐ ω ∂P.toMeasure, 0 ≤ L ω ∧ 0 ≤ D ω := ae_of_all _ fun ω =>
    ⟨mul_nonneg hσ.le (inv_nonneg.mpr (lambdaSq_nonneg _ _ (by norm_num) (by norm_num))),
      mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)⟩
  apply omission_mean_gradient_moment hm.aestronglyMeasurable hC.le hA hn hL hD
  filter_upwards [ae_omission_stationary_gradient_on_boxes hP hκ ν e,
    omissionBoxFullGradient_toVec_ae hP n e F] with ω hω hmean
  let Q := originCube d n
  let k : C(Vec d, Mat d) := ⟨κ ω, hκ.2.1 ω⟩
  obtain ⟨_, hglob⟩ := hω
  obtain ⟨u, _, hu, hh⟩ := hglob Q
  have h := hcg ν σ hσ n k (hκ.2.2.1 ω) u hh
  have hU : openCubeSet Q = openCube (0 : Vec d) ((3 : ℝ) ^ n) := by
    rw [Composite.composite_openCubeSet_eq]
    congr 1
    funext i
    change ((0 : ℤ) : ℝ) * (3 : ℝ) ^ n = 0
    simp
  dsimp only at h
  change u.grad = blockGradientRealization e F ω at hu
  rw [hu, ← hmean, HilbertVec.ofVec_toVec] at h
  have he := congrArg (fun V => blockNormalizedEnergy ν σ V (blockGradientRealization e F ω)) hU
  rw [he] at h
  exact h

end SpontaneousStochasticity.Omit
