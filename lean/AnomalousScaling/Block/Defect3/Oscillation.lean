module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.TwoLevel.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Block.Defect3.OscillationChain
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy

/-!
# Oscillations of the affine correction

The pathwise comparison for AZ (e.blk.osc) separates the large clipped cubes
from the interior cubes that require the chain of harmonic approximations.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (toEuc)
open InnerProductSpace
open scoped ENNReal

namespace AnomalousScaling.Block

open AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder

/-- The pathwise bound in the proof of AZ (e.blk.osc), with the local energies
left in their normalization at the approximation scale. -/
theorem blk_exists_oscillation_energy_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x y : Vec d) (m l : ℤ),
      y ∈ cube x m → cube y (m - 1) ⊆ cube x m →
      ∀ ω : ℤ → ShellField d,
        let V := cube x m
        ∀ ℓ : H1Function V, (∃ ξ : Vec d, ℓ.grad =ᵐ[volume.restrict V] fun _ ↦ ξ) →
        ∀ f : H10Function V,
          let u := ℓ + f.toH1Function
          IsDivFormWeakSolutionOn (coeffField M.nu m ω) V u 0 →
          cubeOscillation (cube y l ∩ V) (min l m) f.toH1Function.toFun ≤
            C * ((3 : ℝ) ^ (-m) * normalizedL2On V f.toH1Function.toFun +
              ∑ t ∈ Finset.Ioc l (m - 1),
                cubeError M (1 / 64) y t m ω *
                  foEnergy (Annealed.sigmaBar M t) M.nu (cube y t)
                    (fun z ↦ u.grad z)) := by
  obtain ⟨K, hK, hchain⟩ := blk_exists_oscillation_chain_le d
  obtain ⟨D, hD, hsplit⟩ := exists_chain_harmonic_split d hd (s := 1 / 8) (by norm_num) le_rfl
  let B : ℝ := Real.sqrt (2 ^ d)
  let A : ℝ := (3 : ℝ) ^ (((d : ℝ) + 2) / 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  let C := B + K * (A + D)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro M x y m l hy hsub ω V ℓ hℓ f u hu
  let F := f.toH1Function.toFun
  let χ := (3 : ℝ) ^ (-m) * normalizedL2On V F
  have hχ : 0 ≤ χ := by dsimp only [χ, normalizedL2On]; positivity
  have hV := compare_cube_domain x m
  have hVF : MemLp F 2 (volume.restrict V) := f.toH1Function.memL2
  have hosc : cubeOscillation V m F ≤ χ := by
    unfold cubeOscillation
    let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV.2.2.1
    have hvol : 0 < (volume V).toReal := hV.2.2.2 ▸ (by positivity)
    have h := normalizedL2On_sub_volumeAverage_le hV.1.isOpen.measurableSet hvol hV.2.2.1
      (hVF.integrable one_le_two) hVF.integrable_sq 0
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using h) (by positivity)
  rcases le_or_gt m l with hml | hlm
  · have hb := cubeOscillation_le_of_subset_box (isBox_cube x m) (isBox_cube_inter hy l)
      Set.inter_subset_right hVF
    rw [min_eq_right hml] at hb ⊢
    rw [sub_self, zpow_zero, one_mul] at hb
    have hm := chain_volume_cube_inter_ge hy l
    have h₀ : (3 : ℝ) ^ m / 2 ≤ (3 : ℝ) ^ l / 2 :=
      div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hml) zero_le_two
    have h₁ : (3 : ℝ) ^ m / 2 ≤ (3 : ℝ) ^ m := by
      exact div_le_self (by positivity) (by norm_num)
    have hvol : ((3 : ℝ) ^ m / 2) ^ d ≤ (volume (cube y l ∩ V)).toReal :=
      (pow_le_pow_left₀ (by positivity) (le_min h₀ h₁) _).trans hm
    have hdiv : (volume V).toReal / (volume (cube y l ∩ V)).toReal ≤ 2 ^ d := by
      have hpos : 0 < (volume (cube y l ∩ V)).toReal := (by positivity : 0 < ((3 : ℝ) ^ m / 2) ^ d).trans_le hvol
      rw [div_le_iff₀ hpos, hV.2.2.2]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hvol (by positivity))
      rw [div_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0)]
    rw [Finset.Ioc_eq_empty (by omega : ¬ l < m - 1), Finset.sum_empty, add_zero]
    exact (hb.trans (mul_le_mul (Real.sqrt_le_sqrt hdiv) hosc (mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _))
      hB.le)).trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; exact le_add_of_nonneg_right (by positivity)) hχ)
  have hlt : l ≤ m - 1 := by omega
  have hnest (t : ℤ) (ht : t ≤ m - 1) : cube y t ⊆ V :=
    (chainA_cube_subset y ht).trans hsub
  have hsw (t : ℤ) (ht : t ≤ m - 1) : MemLp F 2 (volume.restrict (cube y t)) :=
    hVF.mono_measure (Measure.restrict_mono (hnest t ht) le_rfl)
  let R (t : ℤ) := cubeError M (1 / 64) y t m ω *
    foEnergy (Annealed.sigmaBar M t) M.nu (cube y t) u.grad
  have hR0 t : 0 ≤ R t := mul_nonneg (homogErrorS_nonneg (by norm_num) ..) (foEnergy_nonneg ..)
  have hharm : ∀ t : ℤ, ∃ v : Vec d → ℝ, t ∈ Finset.Ioc l (m - 1) →
      HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube y t) ∧
        MemLp (fun z ↦ F z - v z) 2 (volume.restrict (cube y t)) ∧
          (3 : ℝ) ^ (-t) * normalizedL2On (cube y t) (fun z ↦ F z - v z) ≤ D * R t := by
    intro t
    by_cases ht : t ∈ Finset.Ioc l (m - 1)
    swap
    · exact ⟨0, fun h ↦ (ht h).elim⟩
    have htm := (Finset.mem_Ioc.1 ht).2
    let W := cube y t
    have hW := compare_cube_domain y t
    have hWV : W ⊆ V := hnest t htm
    let a := fun z ↦ coeffField M.nu m ω z
    let H := volumeAverageMat W (shellBand ω t m)
    have hH : matTranspose H = -H := by
      ext i j
      have hsk z : shellBand ω t m z j i = -shellBand ω t m z i j :=
        congrFun (congrFun (matTranspose_shellBand ω t m z) i) j
      change volumeAverage W (fun z ↦ shellBand ω t m z j i) =
        -volumeAverage W (fun z ↦ shellBand ω t m z i j)
      simp only [volumeAverage, hsk, integral_neg, mul_neg]
    have hnH : matTranspose (-H) = -(-H) := by
      rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
    let a' : CoeffField d := fun z ↦ a z - H
    have ha' : IsUniformlyElliptic W a' := by
      have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hW.2.2.1
      simpa only [a', sub_eq_add_neg] using
        (coeffField_isUniformlyElliptic M.nu_pos m ω hW.1.isBoundedDomain.isBounded).add_constant_skew hnH
    have hsymm : ∀ᵐ z ∂volume.restrict W, symmPart (a' z) = M.nu • (1 : Mat d) := by
      refine .of_forall fun z ↦ (symmPart_sub_const_of_skew hH (a z)).trans ?_
      ext i j
      simp only [a, symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul]
      ring
    let σ : ℝ := Annealed.sigmaBar M t
    have hσ : 0 < σ := (Annealed.sigmaBar M t).2
    let u' := u.restrict hW.1.isOpen hWV
    let ℓ' := ℓ.restrict hW.1.isOpen hWV
    have hu' : IsDivFormWeakSolutionOn a' W u' 0 :=
      isDivFormWeakSolutionOn_sub_const_of_skew hH
        (isDivFormWeakSolutionOn_restrict hW.1.isOpen hWV hu)
    obtain ⟨ξ, hξ⟩ := hℓ
    have hℓ' : ℓ'.grad =ᵐ[volume.restrict W] fun _ ↦ ξ :=
      ae_restrict_of_ae_restrict_of_subset hWV hξ
    have h0 : fracSeminorm (1 / 8) (cube y t) (0 : Vec d → Vec d) = 0 := by
      simp [fracSeminorm, vecNormSq, vecDot]
    have hψ0 : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) W (0 : H1Function W)
        ((0 : Vec d → Vec d) - 0) := by
      intro w
      simp [vecDot, matVecMul, H1Function.zero_grad]
    obtain ⟨J, hJ, -, hJdist⟩ := hsplit y t a' ha' M.nu M.nu_pos hsymm σ hσ ℓ' ⟨ξ, hℓ'⟩
      0 0 MemLp.zero (h0 ▸ ENNReal.zero_ne_top) MemLp.zero u' 0 hu' hψ0
    obtain ⟨v, hvm, hvae⟩ := Schauder.exists_harmonicRepresentative_full hW.1.isOpen hJ
    have hEq : (fun z ↦ F z - J.toFun z) =ᵐ[volume.restrict W] fun z ↦ F z - v z := by
      filter_upwards [ae_restrict_of_ae hvae, ae_restrict_mem hW.1.isOpen.measurableSet] with z hz hzW
      rw [hz, Set.indicator_of_mem hzW]
    have hfun (z : Vec d) : u'.toFun z - ℓ'.toFun z - (0 : H1Function W).toFun z - J.toFun z =
        F z - J.toFun z := by
      change (ℓ + f.toH1Function).toFun z - ℓ.toFun z -
        (0 : H1Function W).toFun z - J.toFun z = _
      simp only [H1Function.add_toFun, H1Function.zero_toFun, Pi.zero_apply, sub_zero,
        F, add_sub_cancel_left]
    have henergy : foEnergy σ M.nu W u.grad =
        (Real.sqrt σ)⁻¹ * (Real.sqrt M.nu * Real.sqrt (volumeAverage W
          (fun z ↦ vecNormSq (u'.grad z)))) := by
      simp only [foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq]
      rfl
    have hErr : homogErrorS (1 / 16) 1 y t a' σ ≤ cubeError M (1 / 64) y t m ω := by
      have hh := homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 64)
        (by norm_num : (1 / 64 : ℝ) ≤ 1 / 16) 1 y t a' σ
      simpa only [cubeError, sigmaBar, ite_eq_left (show t ≤ m by omega), min_eq_left (show t ≤ m by omega)]
        using hh
    have hn0 : vecNorm (0 : Vec d) = 0 := by simp [vecNorm]
    have hN0 : normalizedL2On (cube y t) (fun z ↦ vecNorm ((0 : Vec d → Vec d) z)) = 0 := by
      simp [normalizedL2On, volumeAverage, hn0]
    simp only [hfun, h0, ENNReal.toReal_zero, mul_zero, hN0, add_zero] at hJdist
    rw [Schauder.normalizedL2On_congr_ae hEq,
      mul_assoc (homogErrorS (1 / 16) 1 y t a' σ), ← henergy] at hJdist
    refine ⟨v, fun _ ↦ ⟨hvm, ((hsw t htm).sub J.memL2).ae_eq hEq, hJdist.trans ?_⟩⟩
    change _ ≤ D * (cubeError M (1 / 64) y t m ω * foEnergy σ M.nu W u.grad)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hErr (foEnergy_nonneg ..)) hD.le
  choose v hv using hharm
  have hb := hchain y l (m - 1) hlt F (hsw _ le_rfl) v
    (fun t ht ↦ (hv t ht).1) (fun t ht ↦ (hv t ht).2.1)
  have htop : cubeOscillation (cube y (m - 1)) (m - 1) F ≤ A * χ := by
    have hsub' : rotCube (1 : Mat d) y (m - 1) ⊆ rotCube (1 : Mat d) x m := by
      simpa only [compare_rotCube_one] using hsub
    have h := cubeOscillation_le_of_subset (one_mem _) (one_mem _) hsub'
      (by simpa only [compare_rotCube_one] using hVF)
    rw [compare_rotCube_one, compare_rotCube_one,
      show (m : ℝ) - ((m - 1 : ℤ) : ℝ) = 1 by push_cast; ring, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hosc hA.le)
  rw [min_eq_left hlm.le, Set.inter_eq_left.2 (hnest l hlt)]
  have hsum : (∑ t ∈ Finset.Ioc l (m - 1),
       (3 : ℝ) ^ (-t) * normalizedL2On (cube y t) (fun z ↦ F z - v t z)) ≤
       D * ∑ t ∈ Finset.Ioc l (m - 1), R t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ (hv t ht).2.2
  let T := ∑ t ∈ Finset.Ioc l (m - 1), R t
  have hT : 0 ≤ T := Finset.sum_nonneg fun t _ ↦ hR0 t
  change cubeOscillation (cube y l) l F ≤ C * (χ + T)
  refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add htop hsum)
    (zero_le_one.trans hK)).trans ?_)
  dsimp only [C]
  nlinarith only [mul_nonneg hB.le hχ, mul_nonneg hB.le hT,
    mul_nonneg (mul_nonneg (zero_le_one.trans hK) hA.le) hT,
    mul_nonneg (mul_nonneg (zero_le_one.trans hK) hD.le) hχ]

end AnomalousScaling.Block
