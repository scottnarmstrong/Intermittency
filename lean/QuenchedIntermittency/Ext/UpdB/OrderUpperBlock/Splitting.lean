module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.TwoLevel.Defs.Skew
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Comparison
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Interior
import QuenchedIntermittency.Separation.Growth.Errors.Forcing
import QuenchedIntermittency.Separation.Growth.Errors.Weak
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.TwoLevel.B3.Equations
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit

/-! # The splitting of the solution on one block

On `W = x + □_l` a solution for the field `a + F` is written as

`u = w + ψ[ξ] + ψᵒ + φ + ρ`,

where `w` solves the equation of `a`, `ψ[ξ]` is the response to the shells inside
the block, `ψᵒ` the response to the outer shells, `φ` the response to the drift
applied to `u - ℓ`, and `ρ` the comparison error. This is the decomposition of
Step 5d of Section 11, with the bounds (i)–(iii) (`sections/12-order.tex:190–208`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder Algsuperdiff.Section5.Support
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- Finite linear combinations of zero-trace functions, pointwise. -/
theorem exists_zeroTrace_combination {U : Set (Vec d)} {ι : Type*} (T : Finset ι) (c : ι → ℝ)
    (ψ : ι → H10Function U) :
    ∃ Z : H10Function U, (∀ y, Z.toH1Function.toFun y = ∑ i ∈ T, c i * (ψ i).toH1Function.toFun y) ∧
      ∀ y, Z.toH1Function.grad y = ∑ i ∈ T, c i • (ψ i).toH1Function.grad y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun y ↦ by simp; rfl, fun y ↦ by simp; rfl⟩
  | insert i T hi ih =>
    obtain ⟨Z, hZ, hZg⟩ := ih
    refine ⟨c i • ψ i + Z, fun y ↦ ?_, fun y ↦ ?_⟩
    · rw [Finset.sum_insert hi, ← hZ]
      rfl
    · rw [Finset.sum_insert hi, ← hZg]
      rfl

/-- The value of a zero-trace solution of `-σΔz = ∇·g` is bounded by the size of `g`. -/
theorem exists_dirichlet_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Vec d) (l : ℤ) (σ : ℝ), 0 < σ → ∀ g : Vec d → Vec d,
      MemVectorL2 (cube x l) g → ∀ z : H10Function (cube x l),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x l) z.toH1Function g →
      cubeOscillation (cube x l) l z.toH1Function.toFun ≤
        C * (σ⁻¹ * normalizedL2On (cube x l) (fun y ↦ vecNorm (g y))) := by
  refine ⟨|schauderDirichletPoincareConst d * d|, abs_nonneg _, fun x l σ hσ g hg z hz ↦ ?_⟩
  have h₁ := oscillation_le_sub_const (x := x) (l := l) 0 z.toH1Function.memL2
  simp only [sub_zero] at h₁
  refine h₁.trans ((cube_dirichlet_value_bound z).trans ?_)
  exact mul_le_mul (le_abs_self _) (dirichlet_grad_bound hσ hg z hz)
    (normalizedL2On_nonneg _ _) (abs_nonneg _)

/-- A continuous matrix field applied to a fixed vector is square integrable on a cube. -/
theorem memVectorL2_matVecMul (x : Vec d) (l : ℤ) {K : Vec d → Mat d}
    (hK : ∀ i j, Continuous fun y ↦ K y i j) (e : Vec d) :
    MemVectorL2 (cube x l) fun y ↦ matVecMul (K y) e := by
  refine MemLp.of_eval fun i ↦ memScalarL2_of_continuous_of_isBoundedDomain
    (cube_isDomain x l).1.measurableSet (compare_cube_domain x l).1.isSobolevRegularDomain.2 ?_
  change Continuous fun y ↦ ∑ j, K y i j * e j
  exact continuous_finsetSum _ fun j _ ↦ (hK i j).mul continuous_const

/-- Domination passes to the normalized norm. -/
theorem normalizedL2On_le_mul {U : Set (Vec d)} (hU : MeasurableSet U) {f g : Vec d → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hg : MemLp g 2 (volume.restrict U)) (h : ∀ y ∈ U, |f y| ≤ K * |g y|) :
    normalizedL2On U f ≤ K * normalizedL2On U g := by
  rw [← abs_of_nonneg hK, ← normalizedL2On_const_mul]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ sq_nonneg _)
    (hg.const_mul K).integrable_sq ((ae_restrict_mem hU).mono fun y hy ↦ ?_)
  change f y ^ 2 ≤ (K * g y) ^ 2
  rw [← sq_abs (f y), ← sq_abs (K * g y), abs_mul, abs_of_nonneg hK]
  exact pow_le_pow_left₀ (abs_nonneg _) (h y hy) 2

/-- The divergence of `K ξ`. -/
private theorem vecFieldDiv_matVecMul {K : Vec d → Mat d} (hK : ∀ i j, ContDiff ℝ 1 fun y ↦ K y i j)
    (ξ : Vec d) (y : Vec d) :
    vecFieldDiv (fun p ↦ matVecMul (K p) ξ) y = vecDot (skewFieldDiv K y) ξ := by
  have h (i : Fin d) : fderiv ℝ (fun p ↦ matVecMul (K p) ξ i) y (basisVec i) =
      ∑ j, fderiv ℝ (fun p ↦ K p i j) y (basisVec i) * ξ j := by
    change fderiv ℝ (fun p ↦ ∑ j, K p i j * ξ j) y (basisVec i) = _
    rw [fderiv_fun_sum fun j _ ↦ (((hK i j).differentiable one_ne_zero) y).mul_const _]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_mul_const (((hK i j).differentiable one_ne_zero) y)]
    simp [mul_comm]
  rw [vecFieldDiv_apply]
  simp only [h, vecDot, skewFieldDiv_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The splitting on one block, with the bounds (i)–(iii) of Step 5d. The constant depends
only on the dimension; the volume factors of the smaller cubes enter later. -/
theorem exists_block_splitting (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) (l : ℤ) (a : CoeffField d) (F Fi Fo : Vec d → Mat d),
      (∀ i j, ContDiff ℝ 2 fun y ↦ F y i j) → (∀ i j, ContDiff ℝ 2 fun y ↦ Fi y i j) →
      (∀ i j, ContDiff ℝ 2 fun y ↦ Fo y i j) → (∀ y, matTranspose (F y) = -F y) →
      (∀ y, F y = Fi y + Fo y) →
      IsUniformlyElliptic (cube x l) a → IsUniformlyElliptic (cube x (l + 2)) (fun y ↦ a y + F y) →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x l), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube x (l + 2)), symmPart (a p + F p) = ν • (1 : Mat d)) →
      ∀ σ s s' : ℝ, 0 < σ → 0 < s → 0 < s' → s' ≤ 2 * s →
      ∀ H H' : Mat d, matTranspose H = -H → matTranspose H' = -H' →
      homogErrorS (1 / 64) 1 x l a σ ≤ 1 →
      homogErrorS (1 / 64) 1 x l (fun y ↦ a y + F y - H) s ≤ 1 →
      homogErrorS (1 / 64) 1 x (l + 2) (fun y ↦ a y + F y - H') s' ≤ 1 →
      ∀ β βo : ℝ, 0 ≤ β → 0 ≤ βo →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv F y) ≤ σ * β * (3 : ℝ) ^ (-l)) →
      (∀ y ∈ cube x l, ∀ z ∈ cube x l, vecNorm (skewFieldDiv F y - skewFieldDiv F z) ≤
        σ * β * (3 : ℝ) ^ (-(2 * l)) * vecNorm (y - z)) →
      (∀ y ∈ cube x l, vecNorm (skewFieldDiv Fo y) ≤ σ * βo * (3 : ℝ) ^ (-l)) →
      ∀ ψ : Fin d → H10Function (cube x l),
      (∀ i, IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x l) (ψ i).toH1Function
        (fun y ↦ σ⁻¹ • matVecMul (Fi y) (basisVec i))) →
      ∀ u : H1Function (cube x (l + 2)),
      IsDivFormWeakSolutionOn (fun y ↦ a y + F y) (cube x (l + 2)) u 0 →
      let ξ := cubeSlope x (l + 2) u.toFun
      ∃ (w : H1Function (cube x l)) (φ ψo ρ : H10Function (cube x l)),
        IsDivFormWeakSolutionOn a (cube x l) w 0 ∧
        (∀ y, u.toFun y = w.toFun y + ∑ i, ξ i * (ψ i).toH1Function.toFun y +
          ψo.toH1Function.toFun y + φ.toH1Function.toFun y + ρ.toH1Function.toFun y) ∧
        cubeOscillation (cube x l) l φ.toH1Function.toFun ≤
          C * (β * cubeExcess x (l + 2) u.toFun) ∧
        (∀ v ≤ l, cubeOscillation (cube x v) v ψo.toH1Function.toFun ≤ C * (βo * vecNorm ξ)) ∧
        cubeOscillation (cube x l) l ρ.toH1Function.toFun ≤
          C * (homogErrorS (1 / 64) 1 x l a σ * β * cubeFit 1 x (l + 2) u.toFun) := by
  obtain ⟨C₁, hC₁, hdrift⟩ := Separation.qigrowA_drift_forcing d
  obtain ⟨C₂, hC₂, hcmp⟩ := exists_dirichlet_comparison d hd
  obtain ⟨C₃, hC₃, hosc⟩ := exists_dirichlet_oscillation d
  obtain ⟨C₄, hC₄, hint⟩ := exists_bounded_rhs_oscillation d
  let D := ((3 : ℝ) ^ (d + 1)) ^ 2
  have hD : 0 ≤ D := by positivity
  refine ⟨C₃ * D + C₄ + C₂ * C₁, by nlinarith only [mul_nonneg hC₃ hD, hC₄, hC₁, hC₂], ?_⟩
  intro x l a F Fi Fo hF hFi hFo hsk hsum ha haF ν hν has hasF σ s s' hσ hs hs' hss H H' hH hH'
    hE hEl hEl' β βo hβ hβo hb hbL hbo ψ hψ u hu ξ
  have hdom := compare_cube_domain x l
  have hWopen := (cube_isDomain x l).1
  have hsub : cube x l ⊆ cube x (l + 2) := compare_cube_mono x (by omega)
  let uW := u.restrict hWopen hsub
  have huW : IsDivFormWeakSolutionOn (fun y ↦ a y + F y) (cube x l) uW 0 :=
    isDivFormWeakSolutionOn_restrict hWopen hsub hu
  let b := skewFieldDiv F
  have hbc : Continuous b := continuous_pi fun j ↦ (contDiff_skewFieldDiv_apply hF j).continuous
  let c := volumeAverage (cube x l) u.toFun
  let G := fun p ↦ (u.toFun p - c) • b p
  -- the forcing of the full drift
  obtain ⟨hG, hGfrac⟩ : MemVectorL2 (cube x l) G ∧
      ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * (l : ℝ))) * fracSeminorm (1 / 8) (cube x l) G ≤
        ENNReal.ofReal (σ * (C₁ * β * cubeOscillation (cube x (l + 2)) (l + 2) u.toFun)) := by
    have hrot := compare_rotCube_one x (l + 2)
    have hopen' : IsOpen (rotCube (1 : Mat d) x (l + 2)) := by
      rw [hrot]; exact (cube_isDomain x (l + 2)).1
    have h := hdrift x l (fun y ↦ a y + F y) (by rw [hrot]; exact haF) ν hν
      (by rw [hrot]; exact hasF) H H' hH hH' s s' hs hs' hss hEl hEl'
      (u.restrict hopen' hrot.subset) (isDivFormWeakSolutionOn_restrict hopen' hrot.subset hu)
      (σ * β) (by positivity) b hbc hb hbL
    refine ⟨h.1, h.2.trans_eq ?_⟩
    change ENNReal.ofReal (C₁ * (σ * β) *
      cubeOscillation (rotCube 1 x (l + 2)) (l + 2) u.toFun) = _
    rw [hrot]
    exact congrArg _ (by ring)
  -- the equation of the field `a`
  have heq : IsDivFormWeakSolutionOn a (cube x l) uW G := by
    have h := (Separation.qigrowA_active_equations hdom.1 a F (fun _ ↦ 0) hF
      (fun _ _ ↦ contDiff_const) hsk (fun _ ↦ by simp [matTranspose]) ha
      (by simpa only [add_zero] using compare_isUniformlyElliptic_mono haF hsub) uW
      (twoRemAffine x l ξ) ξ (twoRemAffine_grad x l ξ) (by simpa only [add_zero] using huW)).1
    simp only [add_zero] at h
    exact h
  obtain ⟨v, z, hv, hz, hvz⟩ := hcmp x l a ha ν hν has σ hσ hE G _
    (mul_nonneg (mul_nonneg hC₁.le hβ) (oscillation_nonneg _ _ _)) hG hGfrac
  -- the affine part
  obtain ⟨κ, hκ⟩ := cubeSlope_minimizer (x := x) (l := l + 2) u.memL2
  let G₂ := fun p ↦ (u.toFun p - affineEval κ ξ p) • b p
  have hR : MemLp (fun p ↦ u.toFun p - affineEval κ ξ p) 2 (volume.restrict (cube x (l + 2))) :=
    u.memL2.sub (memLp_affine x (l + 2) κ ξ)
  have hRW : MemLp (fun p ↦ u.toFun p - affineEval κ ξ p) 2 (volume.restrict (cube x l)) :=
    memLp_child (by omega) hR
  let B := σ * β * (3 : ℝ) ^ (-l)
  have hB : 0 ≤ B := by positivity
  have hG₂le : ∀ y ∈ cube x l, vecNorm (G₂ y) ≤ B * |u.toFun y - affineEval κ ξ y| := by
    intro y hy
    change vecNorm (_ • b y) ≤ _
    rw [chain_vecNorm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb y hy) (abs_nonneg _)
  have hG₂ : MemVectorL2 (cube x l) G₂ := by
    refine MemLp.of_le_mul (c := B) hRW (hRW.aestronglyMeasurable.smul hbc.aestronglyMeasurable) ?_
    refine (ae_restrict_mem hWopen.measurableSet).mono fun y hy ↦ ?_
    refine le_trans ?_ (hG₂le y hy)
    exact (pi_norm_le_iff_of_nonneg (vecNorm_nonneg _)).2 fun i ↦ compare_abs_le_vecNorm _ i
  obtain ⟨φ, hφ⟩ := compare_exists_dirichlet hdom.1 hdom.2.1
    (const_isUniformlyElliptic hσ (cube x l)) hG₂
  obtain ⟨Ψ, hΨ, hΨg⟩ := exists_zeroTrace_combination Finset.univ ξ ψ
  let ψo := z + (-1 : ℝ) • Ψ + (-1 : ℝ) • φ
  have hbox {K : Vec d → Mat d} (hK : ∀ i j, ContDiff ℝ 2 fun y ↦ K y i j) (e : Vec d) :
      MemVectorL2 (cube x l) fun y ↦ matVecMul (K y) e := by
    exact memVectorL2_matVecMul x l (fun i j ↦ (hK i j).continuous) e
  have hψo : ∀ η : H10Function (cube x l),
      ∫ y in cube x l, vecDot (ψo.toH1Function.grad y) (η.toH1Function.grad y) =
        ∫ y in cube x l, (σ⁻¹ * vecDot (skewFieldDiv Fo y) ξ) * η.toH1Function.toFun y := by
    intro η
    have hη := η.toH1Function.grad_memVectorL2
    have hint {P : Vec d → Vec d} (hP : MemVectorL2 (cube x l) P) :
        Integrable (fun y ↦ vecDot (P y) (η.toH1Function.grad y)) (volume.restrict (cube x l)) :=
      LocalStability.locMeas_integrable_vecDot hP hη
    have h₁ := hz η
    have h₂ := hφ η
    rw [laplacian_pairing] at h₁ h₂
    have h₃ : ∫ y in cube x l, vecDot (Ψ.toH1Function.grad y) (η.toH1Function.grad y) =
        -(σ⁻¹ * ∫ y in cube x l, vecDot (matVecMul (Fi y) ξ) (η.toH1Function.grad y)) := by
      have hi (i : Fin d) : ∫ y in cube x l, vecDot ((ψ i).toH1Function.grad y)
          (η.toH1Function.grad y) = -(σ⁻¹ * ∫ y in cube x l,
            vecDot (matVecMul (Fi y) (basisVec i)) (η.toH1Function.grad y)) := by
        have h := hψ i η
        simp only [vecDot_smul_left, integral_const_mul] at h
        rw [← h]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          simp only [show matVecMul (1 : Mat d) ((ψ i).toH1Function.grad y) = _ from
            Matrix.one_mulVec _])
      have hξ (y : Vec d) : vecDot (matVecMul (Fi y) ξ) (η.toH1Function.grad y) =
          ∑ i, ξ i * vecDot (matVecMul (Fi y) (basisVec i)) (η.toH1Function.grad y) := by
        have hcol (k i : Fin d) : matVecMul (Fi y) (basisVec i) k = Fi y k i := by
          simp [matVecMul, basisVec, Pi.single_apply]
        simp only [vecDot, hcol, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change (∑ i, Fi y k i * ξ i) * _ = _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hΨη (y : Vec d) : vecDot (Ψ.toH1Function.grad y) (η.toH1Function.grad y) =
          ∑ i, ξ i * vecDot ((ψ i).toH1Function.grad y) (η.toH1Function.grad y) := by
        rw [hΨg]
        simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      simp only [hξ, hΨη]
      rw [integral_finsetSum _ fun i _ ↦ (hint (ψ i).toH1Function.grad_memVectorL2).const_mul _,
        integral_finsetSum _ fun i _ ↦ (hint (hbox hFi (basisVec i))).const_mul _]
      simp only [integral_const_mul, hi, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h₄ : ∫ y in cube x l, vecDot (matVecMul (F y) ξ) (η.toH1Function.grad y) =
        (∫ y in cube x l, vecDot (G y) (η.toH1Function.grad y)) -
          ∫ y in cube x l, vecDot (G₂ y) (η.toH1Function.grad y) := by
      have h := two_skew hdom.1 hF hsk (twoRemAffine x l ξ) (c - κ) η
      rw [twoRemAffine_grad] at h
      rw [← integral_sub (hint hG) (hint hG₂)]
      refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
      change ((twoRemAffine x l ξ).toFun y - (c - κ)) * vecDot (b y) _ =
        vecDot ((u.toFun y - c) • b y) _ - vecDot ((u.toFun y - (κ + vecDot ξ y)) • b y) _
      rw [twoRemAffine_toFun, vecDot_smul_left, vecDot_smul_left]
      ring
    have h₅ : ∫ y in cube x l, vecDot (matVecMul (F y) ξ) (η.toH1Function.grad y) =
        (∫ y in cube x l, vecDot (matVecMul (Fi y) ξ) (η.toH1Function.grad y)) +
          ∫ y in cube x l, vecDot (matVecMul (Fo y) ξ) (η.toH1Function.grad y) := by
      rw [← integral_add (hint (hbox hFi ξ)) (hint (hbox hFo ξ))]
      simp only [hsum, add_matVecMul, vecDot_add_left]
    have h₆ := integral_vecDot_h10Grad_eq_neg_integral_vecFieldDiv_mul hWopen.measurableSet
      hdom.1.isSobolevRegularDomain.2 (F := fun y ↦ matVecMul (Fo y) ξ) (fun i ↦ by
        change ContDiff ℝ 1 fun y ↦ ∑ j, Fo y i j * ξ j
        exact ContDiff.sum fun j _ ↦ ((hFo i j).of_le one_le_two).mul contDiff_const) η
    simp only [vecFieldDiv_matVecMul fun i j ↦ (hFo i j).of_le one_le_two] at h₆
    have h₇ : ∫ y in cube x l, vecDot (ψo.toH1Function.grad y) (η.toH1Function.grad y) =
        (∫ y in cube x l, vecDot (z.toH1Function.grad y) (η.toH1Function.grad y)) -
          (∫ y in cube x l, vecDot (Ψ.toH1Function.grad y) (η.toH1Function.grad y)) -
            ∫ y in cube x l, vecDot (φ.toH1Function.grad y) (η.toH1Function.grad y) := by
      have hzΨ : Integrable (fun y ↦ vecDot (z.toH1Function.grad y) (η.toH1Function.grad y) -
          vecDot (Ψ.toH1Function.grad y) (η.toH1Function.grad y)) (volume.restrict (cube x l)) :=
        (hint z.toH1Function.grad_memVectorL2).sub (hint Ψ.toH1Function.grad_memVectorL2)
      rw [← integral_sub (hint z.toH1Function.grad_memVectorL2)
        (hint Ψ.toH1Function.grad_memVectorL2),
        ← integral_sub hzΨ (hint φ.toH1Function.grad_memVectorL2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change vecDot (z.toH1Function.grad y + (-1 : ℝ) • Ψ.toH1Function.grad y +
        (-1 : ℝ) • φ.toH1Function.grad y) _ = _
      rw [vecDot_add_left, vecDot_add_left, vecDot_smul_left, vecDot_smul_left]
      ring
    simp only [mul_assoc σ⁻¹]
    rw [integral_const_mul, h₇, h₃]
    refine mul_left_cancel₀ hσ.ne' ?_
    rw [mul_inv_cancel_left₀ hσ.ne', mul_sub, mul_sub, h₁, h₂, mul_neg,
      mul_inv_cancel_left₀ hσ.ne']
    linarith only [h₄, h₅, h₆]
  let ρ := v + (-1 : ℝ) • z
  let w := uW + ((-1 : ℝ) • v).toH1Function
  have hρ₀ := oscillation_nonneg (cube x (l + 2)) (l + 2) u.toFun
  have hξ₀ := vecNorm_nonneg ξ
  have hE₀ := cubeExcess_nonneg x (l + 2) u.toFun
  have hEa : 0 ≤ homogErrorS (1 / 64) 1 x l a σ := homogErrorS_nonneg (by norm_num) ..
  have hC₂₀ := zero_le_one.trans hC₂
  have hC₄₀ := zero_le_one.trans hC₄
  refine ⟨w, φ, ψo, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro η
    have hη := η.toH1Function.grad_memVectorL2
    have h₁ := heq η
    have h₂ := hv η
    have hfu := LocalStability.locMeas_integrable_vecDot
      (compare_memVectorL2_flux ha uW.grad_memVectorL2) hη
    have hfv := LocalStability.locMeas_integrable_vecDot
      (compare_memVectorL2_flux ha v.toH1Function.grad_memVectorL2) hη
    have h₃ : ∫ y in cube x l, vecDot (matVecMul (a y) (w.grad y)) (η.toH1Function.grad y) =
        (∫ y in cube x l, vecDot (matVecMul (a y) (uW.grad y)) (η.toH1Function.grad y)) -
          ∫ y in cube x l, vecDot (matVecMul (a y) (v.toH1Function.grad y))
            (η.toH1Function.grad y) := by
      rw [← integral_sub hfu hfv]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      change vecDot (matVecMul (a y) (uW.grad y + (-1 : ℝ) • v.toH1Function.grad y)) _ = _
      rw [show matVecMul (a y) (uW.grad y + (-1 : ℝ) • v.toH1Function.grad y) =
        matVecMul (a y) (uW.grad y) + (-1 : ℝ) • matVecMul (a y) (v.toH1Function.grad y) from
          (Matrix.mulVec_add _ _ _).trans (congrArg _ (Matrix.mulVec_smul _ _ _)),
        vecDot_add_left, vecDot_smul_left]
      ring
    rw [h₃, h₁, h₂, sub_self]
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero]
  · intro y
    change _ = (u.toFun y + (-1 : ℝ) * v.toH1Function.toFun y) + ∑ i, ξ i * (ψ i).toH1Function.toFun y +
      (z.toH1Function.toFun y + (-1 : ℝ) * Ψ.toH1Function.toFun y +
        (-1 : ℝ) * φ.toH1Function.toFun y) + φ.toH1Function.toFun y +
      (v.toH1Function.toFun y + (-1 : ℝ) * z.toH1Function.toFun y)
    rw [hΨ]
    ring
  · refine (hosc x l σ hσ G₂ hG₂ φ hφ).trans ?_
    have h₁ := normalizedL2On_le_mul hWopen.measurableSet hB hRW
      (f := fun y ↦ vecNorm (G₂ y)) fun y hy ↦ by
        rw [abs_of_nonneg (vecNorm_nonneg _)]
        exact hG₂le y hy
    have h₂ : (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) (fun p ↦ u.toFun p - affineEval κ ξ p) ≤
        D * cubeExcess x (l + 2) u.toFun := by
      have h := normalizedL2On_le_of_subset hsub (isBox_cube x (l + 2)).volume_toReal_pos
        (isBox_cube x l).volume_toReal_pos hR.integrable_sq
      have hE : cubeExcess x (l + 2) u.toFun = (3 : ℝ) ^ (-(l + 2)) *
          normalizedL2On (cube x (l + 2)) (fun p ↦ u.toFun p - affineEval κ ξ p) := by
        rw [cubeExcess, affineExcessScaled, ← hκ]
        rfl
      have hv := mul_le_mul_of_nonneg_right (volumeFactor_le x l 2) hE₀
      refine (mul_le_mul_of_nonneg_left h (zpow_nonneg zero_le_three _)).trans
        (le_trans (le_of_eq ?_) hv)
      have h3 : (3 : ℝ) ^ (-l) = (3 : ℝ) ^ (l + ((2 : ℕ) : ℤ) - l) * (3 : ℝ) ^ (-(l + 2)) := by
        rw [← zpow_add₀ three_ne_zero]
        congr 1
        push_cast
        ring
      rw [hE, h3]
      push_cast
      ring
    have h₃ : σ⁻¹ * normalizedL2On (cube x l) (fun y ↦ vecNorm (G₂ y)) ≤
        D * (β * cubeExcess x (l + 2) u.toFun) := by
      rw [inv_mul_le_iff₀ hσ]
      have h := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hσ.le hβ)
      refine h₁.trans (le_trans (le_of_eq ?_) (h.trans_eq ?_)) <;> ring
    refine (mul_le_mul_of_nonneg_left h₃ hC₃).trans ?_
    have h₄ := mul_nonneg hβ hE₀
    have h₅ := mul_nonneg (add_nonneg hC₄₀ (mul_nonneg hC₂₀ hC₁.le)) h₄
    linarith only [h₅]
  · intro v hv
    have h := hint x l ψo _ (βo * (3 : ℝ) ^ (-l) * vecNorm ξ) (by positivity) (by
        unfold vecDot
        refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          (contDiff_skewFieldDiv_apply hFo j).continuous.mul continuous_const)) (fun y hy ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.2 hσ), inv_mul_le_iff₀ hσ]
        refine (abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans
          ((mul_le_mul_of_nonneg_right (hbo y hy) hξ₀).trans_eq (by ring))) hψo v hv
    refine h.trans ?_
    have h' : (3 : ℝ) ^ l * (βo * (3 : ℝ) ^ (-l) * vecNorm ξ) = βo * vecNorm ξ := by
      rw [show (3 : ℝ) ^ l * (βo * (3 : ℝ) ^ (-l) * vecNorm ξ) =
        ((3 : ℝ) ^ l * (3 : ℝ) ^ (-l)) * (βo * vecNorm ξ) by ring, ← zpow_add₀ three_ne_zero,
        add_neg_cancel, zpow_zero, one_mul]
    rw [h']
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hβo hξ₀)
    nlinarith only [mul_nonneg hC₃ hD, mul_nonneg hC₂₀ hC₁.le]
  · have h₁ := oscillation_le_sub_const (x := x) (l := l) 0 ρ.toH1Function.memL2
    simp only [sub_zero] at h₁
    have h₂ : normalizedL2On (cube x l) ρ.toH1Function.toFun =
        normalizedL2On (cube x l) (fun p ↦ v.toH1Function.toFun p - z.toH1Function.toFun p) := by
      refine congrArg _ (funext fun p ↦ ?_)
      change v.toH1Function.toFun p + (-1 : ℝ) * z.toH1Function.toFun p = _
      ring
    rw [h₂] at h₁
    refine (h₁.trans hvz).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (oscillation_le_cubeFit (x := x) (l := l + 2) u.memL2)
      (show 0 ≤ C₂ * C₁ * (homogErrorS (1 / 64) 1 x l a σ * β) by positivity)
    have h₄ := cubeFit_nonneg zero_le_one x (l + 2) u.toFun
    have h₅ : 0 ≤ (C₃ * D + C₄) * (homogErrorS (1 / 64) 1 x l a σ * β *
      cubeFit 1 x (l + 2) u.toFun) := by positivity
    linarith only [h₃, h₅]

end QuenchedIntermittency.OrderBlock
