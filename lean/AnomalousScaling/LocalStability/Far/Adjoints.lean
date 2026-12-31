module

public import AnomalousScaling.LocalStability.Exact.Adjoint
public import AnomalousScaling.LocalStability.Modified34.Sum
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.LocalStability.Defs.Quantities
import AnomalousScaling.LocalStability.Far.Equations
import AnomalousScaling.LocalStability.Far.Oscillation
import AnomalousScaling.LocalStability.Modified34.Cube
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.Defs.ShellBand
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField

/-!
# Step 1 of the far-adjoint estimate

The errors of the centered coefficients are those of the modified fields.
On a chain cube where each error is at most one, the two adjoints satisfy
the oscillation and fractional estimate at AZ `sections/12-local-stability.tex:373`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_sub_const_of_skew)
open AnomalousScaling.TwoLevel
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
  (vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem far_centred_energy_eq {K a : Mat d} (hK : matTranspose K = -K) (v : Vec d) :
    vecDot v (matVecMul (matTranspose (a - K)) v) = vecDot v (matVecMul a v) := by
  have hh := vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg hK v
  rw [vecDot_matVecMul_transpose, vecDot_comm, sub_matVecMul]
  change dotProduct v (matVecMul a v - matVecMul K v) = _
  rw [dotProduct_sub]
  change vecDot v (matVecMul a v) - vecDot v (matVecMul K v) = _
  rw [hh, sub_zero]

private theorem far_restrict_average_energy [NeZero d] {V U : Set (Vec d)}
    {b a : CoeffField d} (ha : IsUniformlyElliptic U a) (hVU : V ⊆ U)
    (hquad : ∀ x v, vecDot v (matVecMul (b x) v) = vecDot v (matVecMul (a x) v))
    {u : H1Function V} {D : Vec d → Vec d} (hu : u.grad =ᵐ[volume.restrict V] D)
    (hint : IntegrableOn (fun x ↦ vecDot (D x) (matVecMul (a x) (D x))) U)
    {B : ℝ} (hB : (∫ x in U, vecDot (D x) (matVecMul (a x) (D x))) ≤ B) :
    volumeAverage V (fun x ↦ vecDot (u.grad x) (matVecMul (b x) (u.grad x))) ≤
      B * (volume V).toReal⁻¹ := by
  obtain ⟨_, c, hc, hco⟩ := ha
  have hnon : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (D x) (matVecMul (a x) (D x)) :=
    hco.mono fun x hx ↦ (mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx (D x))
  have hres := setIntegral_mono_set hint hnon (ae_of_all _ hVU)
  have he : (∫ x in V, vecDot (u.grad x) (matVecMul (b x) (u.grad x))) =
      ∫ x in V, vecDot (D x) (matVecMul (a x) (D x)) :=
    integral_congr_ae (hu.mono fun x hx ↦ by
      change vecDot (u.grad x) (matVecMul (b x) (u.grad x)) = _
      rw [hx, hquad])
  rw [volumeAverage, he, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hres.trans hB) (inv_nonneg.2 ENNReal.toReal_nonneg)

private theorem far_centred_elliptic {V : Set (Vec d)} (hV : volume V ≠ ∞)
    {a : CoeffField d} (ha : IsUniformlyElliptic V a) {H : Mat d} (hH : matTranspose H = -H) :
    IsUniformlyElliptic V (fun x ↦ a x - H) := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV
  have h : matTranspose (-H) = -(-H) := by
    rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
  simpa only [← sub_eq_add_neg] using ha.add_constant_skew h

/-- Step 1, applied to the two exact adjoints on a chain cube. -/
theorem exists_loc_far_adjoints_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) {L' L m l : ℤ} {z z' x₀ : Vec d}, L' ≤ l → L' ≤ L →
      cube z' L' ⊆ cube z L → cube z L ⊆ cube x₀ m → cube z' l ⊆ cube z L →
      (∃ c > 0, ∀ k, c ≤ sigmaBar M k) → (∃ B, ∀ k ≤ L' + 1, sigmaBar M k ≤ B) →
      sigmaBar M L' ≤ 2 * sigmaBar M l →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      locModifiedError M z' L' L L l ω ≤ 1 → locModifiedError M z' L' L m l ω ≤ 1 →
      ∀ ζ : Vec d, Book.Ch02.vecNorm ζ = 1 →
      ∀ (φ : ZeroTraceSobolev (cube z L)) (φp : ZeroTraceSobolev (cube x₀ m)),
      let W' := cube z' L'
      let V := cube z' l
      let a := patchCoeff M.nu (sigmaBar M) W' L' L ω
      let ap := patchCoeffFine M.nu (sigmaBar M) W' L' L m ω
      (IsWeakSolution (cube z L) (fun x ↦ matTranspose (a x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict (cube z L)).toLp _) φ) →
      (IsWeakSolution (cube x₀ m) (fun x ↦ matTranspose (ap x)) 0
        (((memLp_readoutFlux z' L' ζ).restrict (cube x₀ m)).toLp _) φp) →
      ∀ (u up : H1Function V),
      (u.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ)) →
      (up.grad =ᵐ[volume.restrict V] hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp)) →
      ENNReal.ofReal (cubeOscillation V l u.toFun + cubeOscillation V l up.toFun) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
            fracSeminorm (1 / 8) V (fun x ↦ Pi.single (0 : Fin d) (up.toFun x)) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (((l : ℝ) - L') / 8) *
          (Real.sqrt (sigmaBar M l * (volume V).toReal))⁻¹ *
          (Real.sqrt (sigmaBar M L' * (volume W').toReal))⁻¹) := by
  obtain ⟨K, hK, hbounds⟩ := exists_loc_far_readout_oscillation_le d
  refine ⟨2 * K, by positivity, ?_⟩
  intro M L' L m l z z' x₀ hl hL h₁ h₂ hV hlo hhi hσratio ω hω he hep ζ hζ φ φp
    W' V a ap hφ hφp u up hu hup
  let W := cube z L
  let U := cube x₀ m
  have hW := isOpenBoundedConvexDomain_cube z L
  have hU := isOpenBoundedConvexDomain_cube x₀ m
  have hVo := isOpenBoundedConvexDomain_cube z' l
  let H := volumeAverageMat V (shellBand ω l L)
  let Hp := volumeAverageMat V (shellBand ω l m)
  have hH : matTranspose H = -H := modified_centre_skew ω l L V
  have hHp : matTranspose Hp = -Hp := modified_centre_skew ω l m V
  let b := fun x ↦ matTranspose (a x - H)
  let bp := fun x ↦ matTranspose (ap x - Hp)
  have ha : IsUniformlyElliptic W a :=
    isUniformlyElliptic_patchCoeff M.nu_pos hlo hhi (cube_isDomain z L).2.1
  have hap : IsUniformlyElliptic U ap :=
    isUniformlyElliptic_patchCoeffFine M.nu_pos hlo hhi (cube_isDomain x₀ m).2.1
  have hVfin : volume V ≠ ∞ := (cube_isDomain z' l).2.1.measure_lt_top.ne
  have hb₀ := far_centred_elliptic hVfin (compare_isUniformlyElliptic_mono ha hV) hH
  have hbp₀ := far_centred_elliptic hVfin (compare_isUniformlyElliptic_mono hap (hV.trans h₂)) hHp
  have hb : IsUniformlyElliptic V b := isUniformlyElliptic_matTranspose hb₀
  have hbp : IsUniformlyElliptic V bp := isUniformlyElliptic_matTranspose hbp₀
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hb₁ : IsUniformlyElliptic (rotCube 1 z' l) (fun x ↦ a x - H) := by
    rwa [compare_rotCube_one]
  have hbp₁ : IsUniformlyElliptic (rotCube 1 z' l) (fun x ↦ ap x - Hp) := by
    rwa [compare_rotCube_one]
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hσ' : 0 < sigmaBar M L' := (Annealed.sigmaBar M L').2
  have hbErr : homogErrorS (1 / 32) 1 z' l b (sigmaBar M l) ≤ 1 := by
    change homogErrorS (1 / 32) 1 z' l (fun x ↦ matTranspose (a x - H)) (sigmaBar M l) ≤ 1
    rw [far_homogErrorS_transpose hR hb₁ (by norm_num : (0 : ℝ) < 1 / 32) hσ]
    simpa only [locModifiedError, patchCoeffFine_self] using he
  have hbpErr : homogErrorS (1 / 32) 1 z' l bp (sigmaBar M l) ≤ 1 := by
    change homogErrorS (1 / 32) 1 z' l (fun x ↦ matTranspose (ap x - Hp)) (sigmaBar M l) ≤ 1
    rw [far_homogErrorS_transpose hR hbp₁ (by norm_num : (0 : ℝ) < 1 / 32) hσ]
    exact hep
  have hsol := loc_far_readout_eq hVo.isOpen hW hV _ ζ φ hφ u hu
  have hsolp := loc_far_readout_eq hVo.isOpen hU (hV.trans h₂) _ ζ φp hφp up hup
  have hs₁ := isDivFormWeakSolutionOn_sub_const_of_skew (C := matTranspose H)
    (by rw [show matTranspose (matTranspose H) = H from Matrix.transpose_transpose H, hH, neg_neg])
    hsol
  have hs₂ := isDivFormWeakSolutionOn_sub_const_of_skew (C := matTranspose Hp)
    (by rw [show matTranspose (matTranspose Hp) = Hp from Matrix.transpose_transpose Hp, hHp, neg_neg])
    hsolp
  obtain ⟨hI, hIp, hEt⟩ := loc_exact_energy M.nu_pos hlo hhi hL h₁ h₂ hω hζ φ φp
    ((readoutAdjoint_iff_isWeakSolution hW h₁ _ ζ φ).2 hφ)
    ((readoutAdjoint_iff_isWeakSolution hU (h₁.trans h₂) _ ζ φp).2 hφp)
  let D := fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) x
  let Dp := fun x ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φp) x
  let E := ∫ x in W, vecDot (D x) (matVecMul (a x) (D x))
  let Ep := ∫ x in U, vecDot (Dp x) (matVecMul (ap x) (Dp x))
  have hnon {S : Set (Vec d)} {A : CoeffField d} (hA : IsUniformlyElliptic S A) (v : Vec d → Vec d) :
      0 ≤ ∫ x in S, vecDot (v x) (matVecMul (A x) (v x)) := by
    obtain ⟨_, c, hc, h⟩ := hA
    exact integral_nonneg_of_ae (h.mono fun x hx ↦
      (mul_nonneg hc.le (vecNormSq_nonneg _)).trans (hx (v x)))
  have hE : E ≤ 4 * (sigmaBar M L' * (volume W').toReal)⁻¹ :=
    (le_add_of_nonneg_right (a := E) (hnon hap Dp)).trans hEt
  have hEp : Ep ≤ 4 * (sigmaBar M L' * (volume W').toReal)⁻¹ :=
    (le_add_of_nonneg_left (a := Ep) (hnon ha D)).trans hEt
  have hEN := far_restrict_average_energy ha hV (fun x v ↦ far_centred_energy_eq (a := a x) hH v)
    hu hI hE
  have hENp := far_restrict_average_energy hap (hV.trans h₂)
    (fun x v ↦ far_centred_energy_eq (a := ap x) hHp v) hup hIp hEp
  have hζ₂ : vecNormSq ζ = 1 := by
    rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hζ, one_pow]
  have hA := hbounds z' L' l hl b hb _ _ hσ hσ' hσratio hbErr ζ hζ₂ u hs₁ hEN
  have hB := hbounds z' L' l hl bp hbp _ _ hσ hσ' hσratio hbpErr ζ hζ₂ up hs₂ hENp
  have hu₀ : 0 ≤ cubeOscillation V l u.toFun := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
  have hup₀ : 0 ≤ cubeOscillation V l up.toFun := mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _)
  rw [ENNReal.ofReal_add hu₀ hup₀, add_assoc]
  refine (add_le_add ((le_add_of_nonneg_right zero_le).trans hA) hB).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end AnomalousScaling.LocalStability
