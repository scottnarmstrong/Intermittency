module

public import Algsuperdiff.StochasticProcess.Common.Regularity.SectorReflectionGeometry
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryOddPairing
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryReflectedCoeff
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicityTransferFace
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepPartialReflection

/-!
# Odd reflection with a bounded divergence load

Adapted from the Superdiffusion library:
`Algsuperdiff/StochasticProcess/Common/Regularity/Freezing/BoundaryReflectionChain.lean`. The
original scalar-source unfolding is extended to a total flux, with the divergence source reflected
by the same coordinate signs as the gradient.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported

variable {d : ℕ}

private theorem killed_matVecMul_zero_vec (A : Mat d) :
    matVecMul A (0 : Vec d) = 0 := by
  funext j
  simp [matVecMul]

private theorem killed_matVecMul_sub_vec (A : Mat d) (u v : Vec d) :
    matVecMul A (u - v) = matVecMul A u - matVecMul A v := by
  funext j
  simp only [matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem killed_mem_faceHalf_reflection_of_notMem
    {U : Set (Vec d)} {i : Fin d} {c sigma : ℝ} (hsigma : sigma ≠ 0)
    (hUsymm : ∀ z : Vec d, coordFaceReflection c i z ∈ U ↔ z ∈ U)
    {y : Vec d} (hyU : y ∈ U) (hyH : y ∉ faceHalf U i c sigma) (hyplane : y i ≠ c) :
    coordFaceReflection c i y ∈ faceHalf U i c sigma := by
  refine ⟨(hUsymm y).2 hyU, ?_⟩
  have hle : ¬ (0 < sigma * (c - y i)) := fun hpos => hyH ⟨hyU, hpos⟩
  have hnezero : sigma * (c - y i) ≠ 0 := by
    intro hzero
    rcases mul_eq_zero.1 hzero with hcase | hcase
    · exact hsigma hcase
    · exact hyplane (by linarith only [hcase])
  have hneg : sigma * (c - y i) < 0 := lt_of_le_of_ne (not_lt.1 hle) hnezero
  show (0 : ℝ) < sigma * (c - coordFaceReflection c i y i)
  rw [coordFaceReflection_coord]
  have hid : sigma * (c - (2 * c - y i)) = -(sigma * (c - y i)) := by ring
  rw [hid]
  exact neg_pos.2 hneg

/-- The reflected coefficient applied to the odd extension of a gradient is the
odd extension of the original flux. -/
private theorem killed_reflected_flux_identity
    {U : Set (Vec d)} {i : Fin d} {c sigma : ℝ} (hsigma : sigma ≠ 0)
    (hUsymm : ∀ z : Vec d, coordFaceReflection c i z ∈ U ↔ z ∈ U)
    (b : CoeffField d) (G : Vec d → Vec d) {y : Vec d}
    (hyU : y ∈ U) (hyplane : y i ≠ c) :
    matVecMul (faceReflectedCoeff c i sigma b y)
        (oddFaceExtendGrad c i (zeroExtendGrad (faceHalf U i c sigma) G) y) =
      oddFaceExtendGrad c i
        (zeroExtendGrad (faceHalf U i c sigma)
          (fun z => matVecMul (b z) (G z))) y := by
  classical
  by_cases hyH : y ∈ faceHalf U i c sigma
  · have hry : coordFaceReflection c i y ∉ faceHalf U i c sigma :=
      coordFaceReflection_notMem_faceHalf hyH
    rw [faceReflectedCoeff_eq_on_faceHalf (U := U) b hyH]
    simp only [oddFaceExtendGrad, zeroExtendGrad_of_mem _ hyH,
      zeroExtendGrad_of_notMem _ hry, map_zero, sub_zero]
  · have hrmem : coordFaceReflection c i y ∈ faceHalf U i c sigma :=
      killed_mem_faceHalf_reflection_of_notMem hsigma hUsymm hyU hyH hyplane
    rw [faceReflectedCoeff_eq_reflected (U := U) b hyU hyH hyplane hsigma]
    simp only [oddFaceExtendGrad, zeroExtendGrad_of_notMem _ hyH,
      zeroExtendGrad_of_mem _ hrmem]
    rw [killed_matVecMul_sub_vec, killed_matVecMul_zero_vec,
      matVecMul_faceReflectMat_coordReflectionLinear]

private theorem killed_oddFlux_memL2 {W : Set (Vec d)} (hW : MeasurableSet W)
    {F : Vec d → Vec d} (hF : ∀ j, MemLp (fun y => F y j) 2 (volume.restrict W))
    (c : ℝ) (i : Fin d) (j : Fin d) :
    MemLp (fun y => oddFaceExtendGrad c i (zeroExtendGrad W F) y j) 2 (volume : Measure (Vec d)) := by
  have hZ : MemLp (fun y => zeroExtendGrad W F y j) 2 (volume : Measure (Vec d)) := by
    rw [zeroExtendGrad_apply_coord]
    exact (memLp_indicator_iff_restrict hW).2 (hF j)
  have hR := hZ.comp_measurePreserving (measurePreserving_coordFaceReflection c i)
  have h := hZ.sub (hR.const_mul (if j = i then (-1 : ℝ) else 1))
  change MemLp (fun y => zeroExtendGrad W F y j -
    (if j = i then (-1 : ℝ) else 1) * zeroExtendGrad W F (coordFaceReflection c i y) j)
    2 (volume : Measure (Vec d)) at h
  simpa only [oddFaceExtendGrad, Pi.sub_apply, coordReflectionLinear_apply_coord] using h

private theorem killed_oddFlux_add (W : Set (Vec d)) (F G : Vec d → Vec d)
    (c : ℝ) (i : Fin d) (y : Vec d) :
    oddFaceExtendGrad c i (zeroExtendGrad W (fun z => F z + G z)) y =
      oddFaceExtendGrad c i (zeroExtendGrad W F) y + oddFaceExtendGrad c i (zeroExtendGrad W G) y := by
  have hz (x : Vec d) : zeroExtendGrad W (fun z => F z + G z) x =
      zeroExtendGrad W F x + zeroExtendGrad W G x := by
    by_cases hx : x ∈ W
    · simp only [zeroExtendGrad_of_mem _ hx]
    · simp only [zeroExtendGrad_of_notMem _ hx, add_zero]
  simp only [oddFaceExtendGrad, hz, map_add]
  abel

private theorem killed_reflection_norm (i : Fin d) (y : Vec d) :
    euclideanNorm (coordReflectionLinear i y) = euclideanNorm y := by
  apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp
  rw [euclideanNorm_sq, euclideanNorm_sq]
  exact vecDot_coordReflectionLinear_coordReflectionLinear i y y

private theorem killed_oddFlux_bound {W : Set (Vec d)} {F : Vec d → Vec d} {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ᵐ y ∂volume.restrict W, euclideanNorm (F y) ≤ M)
    (hW : MeasurableSet W) (c : ℝ) (i : Fin d) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      euclideanNorm (oddFaceExtendGrad c i (zeroExtendGrad W F) y) ≤ 2 * M := by
  have hZ : ∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (zeroExtendGrad W F y) ≤ M := by
    filter_upwards [(ae_restrict_iff' hW).1 hF] with y hy
    by_cases hyW : y ∈ W
    · rw [zeroExtendGrad_of_mem _ hyW]
      exact hy hyW
    · rwa [zeroExtendGrad_of_notMem _ hyW, euclideanNorm_zero]
  filter_upwards [hZ, (measurePreserving_coordFaceReflection c i).quasiMeasurePreserving.ae hZ]
    with y hy hz
  rw [oddFaceExtendGrad, two_mul]
  have hmap (u v : Vec d) : HilbertVec.ofVec (u - v) = HilbertVec.ofVec u - HilbertVec.ofVec v := by
    simpa only [HilbertVec.ofVecL_apply] using map_sub (HilbertVec.ofVecL d) u v
  have htri (u v : Vec d) : euclideanNorm (u - v) ≤ euclideanNorm u + euclideanNorm v := by
    simp only [euclideanNorm_eq_norm_ofVec, hmap]
    exact norm_sub_le _ _
  exact (htri _ _).trans (add_le_add hy (by rwa [killed_reflection_norm]))

/-- Oddly unfold the solution and both loads through the faces of a sector. -/
theorem killed_oddReflection_with_divergence
    {x₀ : Vec d} {r : ℝ} (hr : 0 < r) {S : Finset (Fin d)} {sigma : Fin d → ℝ}
    (hsigma : ∀ i ∈ S, |sigma i| = 1)
    {a : CoeffField d} {delta M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hameas : Measurable a)
    (hcontrast : CoefficientIdentityDistanceLE (ballSector x₀ r S sigma) a delta)
    (v : H1Function (ballSector x₀ r S sigma))
    (hzt : LocalizedZeroTraceFunctionOn (ballSector x₀ r S sigma)
      (euclideanBall x₀ r) v.toFun)
    {g : Vec d → ℝ}
    (hgL2 : MemLp g 2 (volume.restrict (ballSector x₀ r S sigma)))
    (hgM : ∀ᵐ y ∂volume.restrict (ballSector x₀ r S sigma), |g y| ≤ M)
    (hflux : ∀ j, MemLp (fun y => matVecMul (a y) (v.grad y) j) 2
      (volume.restrict (ballSector x₀ r S sigma)))
    {G : Vec d → Vec d}
    (hGL2 : ∀ i, MemLp (fun y => G y i) 2 (volume.restrict (ballSector x₀ r S sigma)))
    (hGN : ∀ᵐ y ∂volume.restrict (ballSector x₀ r S sigma), euclideanNorm (G y) ≤ N)
    (hv : ∀ φ : H10Function (ballSector x₀ r S sigma),
      ∫ y in ballSector x₀ r S sigma, vecDot (matVecMul (a y) (v.grad y) + G y)
        (φ.toH1Function.grad y) ∂volume =
        ∫ y in ballSector x₀ r S sigma, g y * φ.toH1Function.toFun y ∂volume) :
    ∀ T : Finset (Fin d), T ⊆ S →
      ∃ (w : H1Function (partialReflectedBallSector x₀ r S sigma T))
        (b : CoeffField d) (h : Vec d → ℝ) (P : Vec d → Vec d),
        Measurable b ∧
        CoefficientIdentityDistanceLE
          (partialReflectedBallSector x₀ r S sigma T) b delta ∧
        MemLp h 2 (volume : Measure (Vec d)) ∧
        (∀ᵐ y ∂(volume : Measure (Vec d)), |h y| ≤ 2 ^ T.card * M) ∧
        (∀ j, MemLp (fun y => matVecMul (b y) (w.grad y) j) 2
          (volume.restrict (partialReflectedBallSector x₀ r S sigma T))) ∧
        (∀ j, MemLp (fun y => P y j) 2 (volume : Measure (Vec d))) ∧
        (∀ᵐ y ∂(volume : Measure (Vec d)), euclideanNorm (P y) ≤ 2 ^ T.card * N) ∧
        (∀ φ : H10Function (partialReflectedBallSector x₀ r S sigma T),
          ∫ y in partialReflectedBallSector x₀ r S sigma T,
            vecDot (matVecMul (b y) (w.grad y) + P y) (φ.toH1Function.grad y) ∂volume =
          ∫ y in partialReflectedBallSector x₀ r S sigma T,
            h y * φ.toH1Function.toFun y ∂volume) ∧
        (∀ y ∈ ballSector x₀ r S sigma, w.toFun y = v.toFun y) ∧
        (∀ j ∈ T, ∀ z : Vec d,
          w.toFun (coordFaceReflection (x₀ j) j z) = -w.toFun z) ∧
        LocalizedZeroTraceFunctionOn (partialReflectedBallSector x₀ r S sigma T)
          (euclideanBall x₀ r) w.toFun := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro _hsub
      have hWmeas : MeasurableSet (ballSector x₀ r S sigma) :=
        (isOpen_partialReflectedBallSector x₀ r S sigma ∅).measurableSet
      refine ⟨v, a, zeroExtend (ballSector x₀ r S sigma) g,
        zeroExtendGrad (ballSector x₀ r S sigma) G, hameas, hcontrast,
        (memLp_indicator_iff_restrict hWmeas).2 hgL2, ?_, hflux, ?_, ?_, ?_,
        fun y _hy => rfl, ?_, hzt⟩
      · have hgGlobal : ∀ᵐ y ∂(volume : Measure (Vec d)),
            y ∈ ballSector x₀ r S sigma → |g y| ≤ M :=
          (ae_restrict_iff' hWmeas).1 hgM
        filter_upwards [hgGlobal] with y hy
        by_cases hyW : y ∈ ballSector x₀ r S sigma
        · rw [zeroExtend_of_mem _ hyW]
          simpa only [Finset.card_empty, pow_zero, one_mul] using hy hyW
        · rw [zeroExtend_of_notMem _ hyW, abs_zero]
          simpa only [Finset.card_empty, pow_zero, one_mul] using hM
      · intro i
        rw [zeroExtendGrad_apply_coord]
        exact (memLp_indicator_iff_restrict hWmeas).2 (hGL2 i)
      · have hgGlobal := (ae_restrict_iff' hWmeas).1 hGN
        filter_upwards [hgGlobal] with y hy
        by_cases hyW : y ∈ ballSector x₀ r S sigma
        · rw [zeroExtendGrad_of_mem _ hyW]
          simpa only [Finset.card_empty, pow_zero, one_mul] using hy hyW
        · rw [zeroExtendGrad_of_notMem _ hyW, euclideanNorm_zero]
          simpa only [Finset.card_empty, pow_zero, one_mul] using hN
      · intro phi
        have hmain := hv phi
        have hcongr : ∫ y in partialReflectedBallSector x₀ r S sigma ∅,
              zeroExtend (ballSector x₀ r S sigma) g y *
                phi.toH1Function.toFun y ∂volume =
            ∫ y in partialReflectedBallSector x₀ r S sigma ∅,
              g y * phi.toH1Function.toFun y ∂volume := by
          refine setIntegral_congr_fun hWmeas fun y hy => ?_
          have hy' : y ∈ ballSector x₀ r S sigma := hy
          rw [zeroExtend_of_mem _ hy']
        have hleft : ∫ y in partialReflectedBallSector x₀ r S sigma ∅,
              vecDot (matVecMul (a y) (v.grad y) + zeroExtendGrad (ballSector x₀ r S sigma) G y)
                (phi.toH1Function.grad y) ∂volume =
            ∫ y in partialReflectedBallSector x₀ r S sigma ∅,
              vecDot (matVecMul (a y) (v.grad y) + G y)
                (phi.toH1Function.grad y) ∂volume := by
          refine setIntegral_congr_fun hWmeas fun y hy => ?_
          have hyW : y ∈ ballSector x₀ r S sigma := hy
          rw [zeroExtendGrad_of_mem _ hyW]
        rw [hcongr, hleft]
        exact hmain
      · intro j hj
        exact absurd hj (Finset.notMem_empty j)
  | @insert i T hiT ih =>
      intro hsub
      have hTsub : T ⊆ S := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      have hiS : i ∈ S := hsub (Finset.mem_insert_self i T)
      obtain ⟨w, b, h, P, hbmeas, hbcontrast, hhL2, hhM, hbflux, hPL2, hPN, hweq, hwpin, hwodd,
        hwzt⟩ := ih hTsub
      have hsigmai : |sigma i| = 1 := hsigma i hiS
      have hsigmai0 : sigma i ≠ 0 := by
        intro hzero
        rw [hzero, abs_zero] at hsigmai
        norm_num at hsigmai
      have hset : faceHalf (partialReflectedBallSector x₀ r S sigma (insert i T))
          i (x₀ i) (sigma i) = partialReflectedBallSector x₀ r S sigma T :=
        faceHalf_partialReflectedBallSector_insert hiS hiT
      have hPIdom : IsOpenBoundedConvexDomain
          (partialReflectedBallSector x₀ r S sigma (insert i T)) :=
        isOpenBoundedConvexDomain_partialReflectedBallSector x₀ hr S sigma (insert i T)
      have hPIopen : IsOpen (partialReflectedBallSector x₀ r S sigma (insert i T)) :=
        hPIdom.isOpen
      have hPImeas : MeasurableSet
          (partialReflectedBallSector x₀ r S sigma (insert i T)) :=
        hPIopen.measurableSet
      have hPTopen : IsOpen (partialReflectedBallSector x₀ r S sigma T) :=
        isOpen_partialReflectedBallSector x₀ r S sigma T
      have hPTmeas : MeasurableSet (partialReflectedBallSector x₀ r S sigma T) :=
        hPTopen.measurableSet
      have hPTfinite : IsFiniteMeasure
          (volume.restrict (partialReflectedBallSector x₀ r S sigma T)) :=
        (isOpenBoundedConvexDomain_partialReflectedBallSector x₀ hr S sigma
          T).isFiniteMeasure_restrict_volume
      have hsymmB : ∀ y : Vec d,
          coordFaceReflection (x₀ i) i y ∈
              partialReflectedBallSector x₀ r S sigma (insert i T) ↔
            y ∈ partialReflectedBallSector x₀ r S sigma (insert i T) :=
        mem_partialReflectedBallSector_coordFaceReflection_iff
          (S := S) (sigma := sigma) (r := r) (x₀ := x₀) (Finset.mem_insert_self i T)
      have hsymmBall := mem_euclideanBall_coordFaceReflection_center_iff x₀ r i
      have hBsub : partialReflectedBallSector x₀ r S sigma (insert i T) ⊆
          euclideanBall x₀ r := fun y hy => (mem_partialReflectedBallSector_iff.mp hy).1
      have hztT : LocalizedZeroTraceFunctionOn
          (partialReflectedBallSector x₀ r S sigma T)
          (partialReflectedBallSector x₀ r S sigma (insert i T)) w.toFun :=
        localizedZeroTraceFunctionOn_mono_window hBsub hwzt
      obtain ⟨w', hval', hgrad'⟩ := exists_h1Function_oddFaceExtend hPIdom hsymmB
        (h1FunctionOfSetEq hset.symm w)
        (by rw [h1FunctionOfSetEq_toFun, hset]; exact hztT)
      have hval : ∀ y, w'.toFun y = oddFaceExtend (x₀ i) i
          (zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun) y := by
        intro y
        rw [hval' y, h1FunctionOfSetEq_toFun, hset]
      have hgrad : ∀ y, w'.grad y = oddFaceExtendGrad (x₀ i) i
          (zeroExtendGrad (partialReflectedBallSector x₀ r S sigma T) w.grad) y := by
        intro y
        rw [hgrad' y, h1FunctionOfSetEq_grad, hset]
      have hplaneAE : ∀ᵐ y ∂(volume : Measure (Vec d)), y i ≠ x₀ i := by
        rw [ae_iff]
        simpa only [not_not] using
          Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.volume_coordHyperplane_eq_zero
            i (x₀ i)
      have hZL2 : MemLp (zeroExtend (partialReflectedBallSector x₀ r S sigma T) h) 2
          (volume : Measure (Vec d)) :=
        (memLp_indicator_iff_restrict hPTmeas).2 (hhL2.restrict _)
      have hZrL2 : MemLp (fun y => zeroExtend
          (partialReflectedBallSector x₀ r S sigma T) h
            (coordFaceReflection (x₀ i) i y)) 2 (volume : Measure (Vec d)) :=
        hZL2.comp_measurePreserving (measurePreserving_coordFaceReflection (x₀ i) i)
      have hOddScalarL2 : MemLp (oddFaceExtend (x₀ i) i
          (zeroExtend (partialReflectedBallSector x₀ r S sigma T) h)) 2
          (volume : Measure (Vec d)) := hZL2.sub hZrL2
      have hFluxTL2 : ∀ k : Fin d, MemLp (fun y => zeroExtendGrad
          (partialReflectedBallSector x₀ r S sigma T)
          (fun z => matVecMul (b z) (w.grad z)) y k) 2
          (volume : Measure (Vec d)) := by
        intro k
        rw [zeroExtendGrad_apply_coord]
        exact (memLp_indicator_iff_restrict hPTmeas).2 (hbflux k)
      have hOddFluxL2 : ∀ j : Fin d, MemLp (fun y => oddFaceExtendGrad (x₀ i) i
          (zeroExtendGrad (partialReflectedBallSector x₀ r S sigma T)
            (fun z => matVecMul (b z) (w.grad z))) y j) 2
          (volume : Measure (Vec d)) := by
        intro j
        have hFTr : MemLp (fun y => zeroExtendGrad
            (partialReflectedBallSector x₀ r S sigma T)
            (fun z => matVecMul (b z) (w.grad z))
            (coordFaceReflection (x₀ i) i y) j) 2 (volume : Measure (Vec d)) :=
          (hFluxTL2 j).comp_measurePreserving
            (measurePreserving_coordFaceReflection (x₀ i) i)
        have hcoord : (fun y => oddFaceExtendGrad (x₀ i) i
            (zeroExtendGrad (partialReflectedBallSector x₀ r S sigma T)
              (fun z => matVecMul (b z) (w.grad z))) y j) =
            fun y => zeroExtendGrad (partialReflectedBallSector x₀ r S sigma T)
                (fun z => matVecMul (b z) (w.grad z)) y j -
              (if j = i then (-1 : ℝ) else 1) *
                zeroExtendGrad (partialReflectedBallSector x₀ r S sigma T)
                  (fun z => matVecMul (b z) (w.grad z))
                  (coordFaceReflection (x₀ i) i y) j := by
          funext y
          rw [oddFaceExtendGrad]
          simp only [Pi.sub_apply]
          rw [coordReflectionLinear_apply_coord]
        rw [hcoord]
        exact (hFluxTL2 j).sub (hFTr.const_mul _)
      have hfluxIdentity : ∀ᵐ y ∂volume.restrict
          (partialReflectedBallSector x₀ r S sigma (insert i T)),
          matVecMul (faceReflectedCoeff (x₀ i) i (sigma i) b y) (w'.grad y) =
            oddFaceExtendGrad (x₀ i) i
              (zeroExtendGrad (partialReflectedBallSector x₀ r S sigma T)
                (fun z => matVecMul (b z) (w.grad z))) y := by
        filter_upwards [ae_restrict_mem hPImeas,
          (ae_restrict_of_ae hplaneAE :
            ∀ᵐ y ∂volume.restrict
              (partialReflectedBallSector x₀ r S sigma (insert i T)), y i ≠ x₀ i)]
          with y hyPI hyplane
        rw [hgrad y]
        have hstep := killed_reflected_flux_identity hsigmai0 hsymmB b
          w.grad hyPI hyplane
        rw [hset] at hstep
        exact hstep
      have hfluxPI : ∀ j : Fin d,
          MemLp (fun y => matVecMul (faceReflectedCoeff (x₀ i) i (sigma i) b y)
            (w'.grad y) j) 2 (volume.restrict
              (partialReflectedBallSector x₀ r S sigma (insert i T))) := by
        intro j
        refine ((hOddFluxL2 j).restrict _).ae_eq ?_
        filter_upwards [hfluxIdentity] with y hy
        rw [hy]
      let D := partialReflectedBallSector x₀ r S sigma T
      let F (z : Vec d) := matVecMul (b z) (w.grad z) + P z
      let Q := oddFaceExtendGrad (x₀ i) i (zeroExtendGrad D P)
      have hF (j : Fin d) : MemLp (fun z => F z j) 2 (volume.restrict D) := by
        exact (hbflux j).add ((hPL2 j).restrict D)
      have hQL2 : ∀ j, MemLp (fun z => Q z j) 2 (volume : Measure (Vec d)) :=
        killed_oddFlux_memL2 hPTmeas (fun j => (hPL2 j).restrict D) (x₀ i) i
      have htotal : ∀ᵐ y ∂volume.restrict
          (partialReflectedBallSector x₀ r S sigma (insert i T)),
          matVecMul (faceReflectedCoeff (x₀ i) i (sigma i) b y) (w'.grad y) + Q y =
            oddFaceExtendGrad (x₀ i) i (zeroExtendGrad D F) y := by
        filter_upwards [hfluxIdentity] with y hy
        rw [hy]
        exact (killed_oddFlux_add D (fun z => matVecMul (b z) (w.grad z)) P (x₀ i) i y).symm
      have htotalL2 : ∀ j, MemLp (fun y =>
          (matVecMul (faceReflectedCoeff (x₀ i) i (sigma i) b y) (w'.grad y) + Q y) j)
          2 (volume.restrict (partialReflectedBallSector x₀ r S sigma (insert i T))) :=
        fun j => (hfluxPI j).add ((hQL2 j).restrict _)
      -- the reflected coefficient and both sources
      refine ⟨w', faceReflectedCoeff (x₀ i) i (sigma i) b,
        oddFaceExtend (x₀ i) i
          (zeroExtend (partialReflectedBallSector x₀ r S sigma T) h), Q,
        measurable_faceReflectedCoeff hbmeas, ?_, ?_, ?_, hfluxPI, hQL2, ?_, ?_, ?_, ?_, ?_⟩
      · have hbase : CoefficientIdentityDistanceLE
            (faceHalf (partialReflectedBallSector x₀ r S sigma (insert i T))
              i (x₀ i) (sigma i)) b delta := by
          rw [hset]
          exact hbcontrast
        exact coefficientIdentityDistanceLE_faceReflectedCoeff hsigmai0 hPIopen
          hsymmB hbase
      · have hZ : MemLp (zeroExtend (partialReflectedBallSector x₀ r S sigma T) h) 2
            (volume : Measure (Vec d)) :=
          (memLp_indicator_iff_restrict hPTmeas).2 (hhL2.restrict _)
        have hZr : MemLp (fun y => zeroExtend
            (partialReflectedBallSector x₀ r S sigma T) h
              (coordFaceReflection (x₀ i) i y)) 2 (volume : Measure (Vec d)) :=
          hZ.comp_measurePreserving (measurePreserving_coordFaceReflection (x₀ i) i)
        exact hZ.sub hZr
      · have hZbound : ∀ᵐ y ∂(volume : Measure (Vec d)),
            |zeroExtend (partialReflectedBallSector x₀ r S sigma T) h y| ≤
              2 ^ T.card * M := by
          filter_upwards [hhM] with y hy
          by_cases hyT : y ∈ partialReflectedBallSector x₀ r S sigma T
          · rw [zeroExtend_of_mem _ hyT]
            exact hy
          · rw [zeroExtend_of_notMem _ hyT, abs_zero]
            positivity
        have hZrbound : ∀ᵐ y ∂(volume : Measure (Vec d)),
            |zeroExtend (partialReflectedBallSector x₀ r S sigma T) h
              (coordFaceReflection (x₀ i) i y)| ≤ 2 ^ T.card * M :=
          (measurePreserving_coordFaceReflection (x₀ i) i).quasiMeasurePreserving.ae
            hZbound
        filter_upwards [hZbound, hZrbound] with y hy hry
        have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
        rw [oddFaceExtend, hcard]
        calc
          |zeroExtend (partialReflectedBallSector x₀ r S sigma T) h y -
              zeroExtend (partialReflectedBallSector x₀ r S sigma T) h
                (coordFaceReflection (x₀ i) i y)| ≤
              |zeroExtend (partialReflectedBallSector x₀ r S sigma T) h y| +
                |zeroExtend (partialReflectedBallSector x₀ r S sigma T) h
                  (coordFaceReflection (x₀ i) i y)| := abs_sub _ _
          _ ≤ 2 ^ T.card * M + 2 ^ T.card * M := add_le_add hy hry
          _ = 2 ^ (T.card + 1) * M := by ring
      · rw [Finset.card_insert_of_notMem hiT, pow_succ]
        exact (killed_oddFlux_bound (mul_nonneg (by positivity) hN) (ae_restrict_of_ae hPN)
          hPTmeas (x₀ i) i).mono fun _ hy => hy.trans_eq (by ring)
      · refine killed_flux_weak_of_smooth htotalL2 (hOddScalarL2.restrict _) ?_
        intro φ hφ hφc hφPI
        have hφr : ContDiff ℝ (⊤ : ℕ∞) fun z => φ (coordFaceReflection (x₀ i) i z) := by
          simpa [Function.comp] using! hφ.comp (contDiff_coordFaceReflection (x₀ i) i)
        have hφrc : HasCompactSupport fun z => φ (coordFaceReflection (x₀ i) i z) :=
          hasCompactSupport_comp_coordFaceReflection hφc (x₀ i) i
        have hφrPI : tsupport (fun z => φ (coordFaceReflection (x₀ i) i z)) ⊆
            partialReflectedBallSector x₀ r S sigma (insert i T) :=
          tsupport_comp_coordFaceReflection_subset (x₀ i) i hsymmB hφPI
        have hψ : ContDiff ℝ (⊤ : ℕ∞)
            fun z => φ z - φ (coordFaceReflection (x₀ i) i z) := hφ.sub hφr
        have hψc : HasCompactSupport
            fun z => φ z - φ (coordFaceReflection (x₀ i) i z) := hφc.sub hφrc
        have hψPI : tsupport (fun z => φ z - φ (coordFaceReflection (x₀ i) i z)) ⊆
            partialReflectedBallSector x₀ r S sigma (insert i T) := by
          have hsupp : Function.support
              (fun z => φ z - φ (coordFaceReflection (x₀ i) i z)) ⊆
              tsupport φ ∪ tsupport (fun z => φ (coordFaceReflection (x₀ i) i z)) := by
            intro q hq
            simp only [Function.mem_support] at hq
            by_contra hcon
            simp only [Set.mem_union, not_or] at hcon
            have h1 : φ q = 0 := image_eq_zero_of_notMem_tsupport hcon.1
            have h2 : φ (coordFaceReflection (x₀ i) i q) = 0 :=
              image_eq_zero_of_notMem_tsupport
                (f := fun z => φ (coordFaceReflection (x₀ i) i z)) hcon.2
            exact hq (by rw [h1, h2, sub_self])
          have hclosed : IsClosed (tsupport φ ∪
              tsupport (fun z => φ (coordFaceReflection (x₀ i) i z))) :=
            (isClosed_tsupport φ).union (isClosed_tsupport _)
          exact (closure_minimal hsupp hclosed).trans (Set.union_subset hφPI hφrPI)
        have hψ0 : ∀ y : Vec d, y i = x₀ i →
            φ y - φ (coordFaceReflection (x₀ i) i y) = 0 := by
          intro y hy
          rw [coordFaceReflection_eq_self hy, sub_self]
        have hmemH10 : MemH10 (partialReflectedBallSector x₀ r S sigma T)
            fun z => φ z - φ (coordFaceReflection (x₀ i) i z) := by
          have h := memH10_faceHalf_of_contDiff_of_vanishing_on_face hPIdom hsigmai
            hψ hψc hψPI hψ0
          rwa [hset] at h
        have hFluxHalf : ∀ k : Fin d, MemLp (fun y => zeroExtendGrad
            (faceHalf (partialReflectedBallSector x₀ r S sigma (insert i T))
              i (x₀ i) (sigma i)) F y k) 2 (volume : Measure (Vec d)) := by
          intro k
          rw [hset, zeroExtendGrad_apply_coord]
          exact (memLp_indicator_iff_restrict hPTmeas).2 (hF k)
        have hScalarHalf : MemLp (zeroExtend
            (faceHalf (partialReflectedBallSector x₀ r S sigma (insert i T))
              i (x₀ i) (sigma i)) h) 2 (volume : Measure (Vec d)) := by
          rw [hset]
          exact hZL2
        have hleft : ∫ y in partialReflectedBallSector x₀ r S sigma (insert i T),
              vecDot (matVecMul (faceReflectedCoeff (x₀ i) i (sigma i) b y)
                (w'.grad y) + Q y) (euclideanGradient φ y) ∂volume =
            ∫ y in D, vecDot (F y)
                (euclideanGradient
                  (fun z => φ z - φ (coordFaceReflection (x₀ i) i z)) y) ∂volume := by
          have hcongr : ∫ y in partialReflectedBallSector x₀ r S sigma (insert i T),
                vecDot (matVecMul (faceReflectedCoeff (x₀ i) i (sigma i) b y)
                  (w'.grad y) + Q y) (euclideanGradient φ y) ∂volume =
              ∫ y in partialReflectedBallSector x₀ r S sigma (insert i T),
                vecDot (oddFaceExtendGrad (x₀ i) i (zeroExtendGrad D F) y)
                  (euclideanGradient φ y) ∂volume := by
            exact integral_congr_ae (htotal.mono fun y hy => congrArg
              (fun z => vecDot z (euclideanGradient φ y)) hy)
          rw [hcongr]
          have hmain := integral_vecDot_oddFaceExtendGrad_eq (U :=
              partialReflectedBallSector x₀ r S sigma (insert i T))
            hPIopen (i := i) (c := x₀ i) (sigma := sigma i) hsymmB
            hFluxHalf hφ hφc
          rw [hset] at hmain
          exact hmain
        have hright : ∫ y in partialReflectedBallSector x₀ r S sigma (insert i T),
              oddFaceExtend (x₀ i) i
                (zeroExtend (partialReflectedBallSector x₀ r S sigma T) h) y *
                φ y ∂volume =
            ∫ y in partialReflectedBallSector x₀ r S sigma T,
              h y * (φ y - φ (coordFaceReflection (x₀ i) i y)) ∂volume := by
          have hmain := integral_mul_oddFaceExtend_eq (U :=
              partialReflectedBallSector x₀ r S sigma (insert i T))
            hPIopen (i := i) (c := x₀ i) (sigma := sigma i) hsymmB
            (h := h) hScalarHalf hφ hφc
          rw [hset] at hmain
          exact hmain
        rw [hleft, hright]
        exact killed_flux_weak_test_smooth hPTopen hweq hψ hmemH10
      · intro y hy
        have hyT : y ∈ partialReflectedBallSector x₀ r S sigma T :=
          ballSector_subset_partialReflectedBallSector x₀ r S sigma T hy
        have hry : coordFaceReflection (x₀ i) i y ∉
            partialReflectedBallSector x₀ r S sigma T := by
          rw [← hset] at hyT ⊢
          exact coordFaceReflection_notMem_faceHalf hyT
        rw [hval y, oddFaceExtend_zeroExtend_of_mem w.toFun (x₀ i) i hyT hry]
        exact hwpin y hy
      · intro j hj z
        rcases Finset.mem_insert.mp hj with hji | hjT
        · subst hji
          rw [hval (coordFaceReflection (x₀ j) j z), hval z]
          exact oddFaceExtend_comp_coordFaceReflection (x₀ j) j _ z
        · have hji : j ≠ i := fun hcon => hiT (hcon ▸ hjT)
          have hjinv := mem_partialReflectedBallSector_coordFaceReflection_iff
            (S := S) (sigma := sigma) (r := r) (x₀ := x₀) hjT
          have hZodd : ∀ q : Vec d,
              zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun
                  (coordFaceReflection (x₀ j) j q) =
                -zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun q := by
            intro q
            by_cases hq : q ∈ partialReflectedBallSector x₀ r S sigma T
            · rw [zeroExtend_of_mem _ ((hjinv q).2 hq), zeroExtend_of_mem _ hq]
              exact hwodd j hjT q
            · rw [zeroExtend_of_notMem _ (fun hc => hq ((hjinv q).1 hc)),
                zeroExtend_of_notMem _ hq, neg_zero]
          rw [hval (coordFaceReflection (x₀ j) j z), hval z]
          show zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun
                (coordFaceReflection (x₀ j) j z)
              - zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun
                  (coordFaceReflection (x₀ i) i (coordFaceReflection (x₀ j) j z))
            = -(zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun z
              - zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun
                  (coordFaceReflection (x₀ i) i z))
          rw [hZodd z, coordFaceReflection_comm hji.symm _ _ z,
            hZodd (coordFaceReflection (x₀ i) i z)]
          ring
      · have htrans := localizedZeroTraceFunctionOn_oddFaceExtend hPTmeas hPIopen
          (by rw [← hset]; exact faceHalf_subset _ _ _ _) hsymmB hsymmBall hwzt
        have hfun : w'.toFun = oddFaceExtend (x₀ i) i
            (zeroExtend (partialReflectedBallSector x₀ r S sigma T) w.toFun) :=
          funext hval
        rw [hfun]
        exact htrans

end SpontaneousStochasticity.Resolvent
