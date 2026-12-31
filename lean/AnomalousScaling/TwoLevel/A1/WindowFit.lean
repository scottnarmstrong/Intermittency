module

public import AnomalousScaling.TwoLevel.A1.ParentChain
public import AnomalousScaling.TwoLevel.A1.ChainMajorant
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-!
# Reading the window estimates on the chain cubes

AZ 09:420–428. Use the (m+1)-intersection for the top cube. The
change of reference diffusivity costs at most a factor of two.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem parentChain_energy_le (M : ABKModel d) {c L : ℤ}
    (hσ : sigmaBar M c ≤ 2 * sigmaBar M L) (Q : Set (Vec d)) (G : Vec d → Vec d) :
    ENNReal.ofReal (foEnergy (sigmaBar M L) M.nu Q G) ≤
      2 * ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
        normalizedL2On Q (fun z ↦ vecNorm (G z))) := by
  have hc : 0 < sigmaBar M c := (Annealed.sigmaBar M c).2
  have hL : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have hroot : Real.sqrt (sigmaBar M c) ≤ 2 * Real.sqrt (sigmaBar M L) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hL.le]
    linarith
  have hInv : (Real.sqrt (sigmaBar M L))⁻¹ ≤ 2 * (Real.sqrt (sigmaBar M c))⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one]
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hL) (Real.sqrt_pos.2 hc), one_mul]
    exact hroot
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [foEnergy, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ (2 * (Real.sqrt (sigmaBar M c))⁻¹) * Real.sqrt M.nu *
        normalizedL2On Q (fun z ↦ vecNorm (G z)) :=
      (mul_le_mul_of_nonneg_right hInv (mul_nonneg (Real.sqrt_nonneg _)
        (normalizedL2On_nonneg _ _))).trans_eq (by ring)
    _ = _ := by ring

/-- The slope of the nonlinear difference from the three window readouts
at a child grid point. -/
theorem exists_parentChain_window_fit (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ}
    (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x y : Vec d) (c c' L m : ℤ),
      c' ≤ L → L < m - 1 → cube y (m - 1) ⊆ cube x m → cube x m ⊆ cube y (m + 1) →
      sigmaBar M c ≤ 2 * sigmaBar M L →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ ξ : Vec d,
      ∀ u ψ : H1Function (cube x m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x m) u 0 →
      IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) (cube x m) ψ
        (fun p ↦ matVecMul (shellBand ω L m p) ξ) →
      let f := fun p ↦ u.toFun p - vecDot ξ p
      let F := fun p ↦ f p - ψ.toFun p
      (∃ w : H10Function (cube x m), w.toH1Function.toFun =ᵐ[volume.restrict (cube x m)] F) →
      ∀ b B : ℝ, 0 ≤ b → 0 ≤ B →
      (∀ k ∈ Finset.Ioc L m, (sigmaBar M L)⁻¹ * (3 : ℝ) ^ (M.gamma * (k : ℝ)) ≤ b) →
      (∀ j ∈ Finset.Ioc L m, ∀ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ B) →
      ∀ Y0 Yn : (ℤ → ShellField d) → ℝ≥0∞, 1 + Yn ω ≤ Y0 ω →
      (∀ (U : Set (Vec d)) (i : ℤ), IsBox U i → U ⊆ cube x m → ∀ l, c' - 1 ≤ l →
        ENNReal.ofReal (averagedOscillation x m l f U) ≤ Yn ω ∧
        ENNReal.ofReal (averagedOscillation x m l u.toFun U) ≤ 1 + Yn ω) →
      (∀ l, c' < l → l ≤ m + 1 →
        ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube y l ∩ cube x m) (fun p ↦ vecNorm (u.grad p))) ≤ Y0 ω) →
      (∀ i k : ℤ, c' < i → i ≤ k → k ≤ m + 1 →
        ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation x m l u.toFun (cube y k ∩ cube x m) ^ 2) ≤ Y0 ω ^ 2) →
      ∀ hF : MemLp F 2 (volume.restrict (cube y L)),
      ENNReal.ofReal (vecNorm (affineSlope (cube y L) (cube_isDomain y L) (hF.toLp F))) ≤
        ENNReal.ofReal C * parentChainWindowSum M s b B x y L m Y0 Yn ω := by
  obtain ⟨C, hC, HC⟩ := exists_parentChain_fit_bound d hd hs hs8
  refine ⟨C * 2, by positivity, ?_⟩
  intro M x y c c' L m hc' hLm hy hy' hsigma ω hω ξ u ψ hu hψ f F htr b B hb hB hR hA Y0 Yn hY hbox he hlo hF
  let Q (j : ℤ) := cube (parentChainCentre x y m j) j
  let scale (j : ℤ) := if j = m then m + 1 else j
  have hscale (j : ℤ) (hj : j ∈ Finset.Ioc L m) : j ≤ scale j ∧ scale j ≤ m + 1 := by
    have := (Finset.mem_Ioc.1 hj).2
    dsimp [scale]
    split <;> omega
  have hQ (j : ℤ) (hj : j ∈ Finset.Ioc L m) : Q j = cube y (scale j) ∩ cube x m := by
    by_cases hjm : j = m
    · subst j
      simp only [Q, scale, parentChainCentre, ite_true, Set.inter_eq_right.mpr hy']
    · simp only [Q, scale, parentChainCentre, ite_eq_right hjm]
      exact (Set.inter_eq_left.mpr ((chainA_cube_subset y (by
        have := (Finset.mem_Ioc.1 hj).2
        omega)).trans hy)).symm
  have hY' : Y0 ω ≤ 2 * Y0 ω := le_mul_of_one_le_left' (by norm_num)
  have he' (j : ℤ) (hj : j ∈ Finset.Ioc L m) :
      ENNReal.ofReal (foEnergy (sigmaBar M L) M.nu (Q j) u.grad) ≤ 2 * Y0 ω := by
    have := (Finset.mem_Ioc.1 hj).1
    rw [hQ j hj]
    exact (parentChain_energy_le M hsigma _ _).trans
      (mul_le_mul' le_rfl (he (scale j) (by have := (hscale j hj).1; omega) (hscale j hj).2))
  have hlo' (j : ℤ) (hj : j ∈ Finset.Ioc L m) (k : ℤ) (hk : k ∈ Finset.Ioc L m) :
      (∑' l : {l : ℤ // l ≤ min k j}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k j - l : ℤ) : ℝ)) *
        averagedOscillation x m l u.toFun (Q j) ^ 2)) ≤ (2 * Y0 ω) ^ 2 := by
    have := (Finset.mem_Ioc.1 hj).1
    have := (Finset.mem_Ioc.1 hk).1
    rw [hQ j hj]
    exact (hlo _ _ (by omega) ((min_le_right _ _).trans (hscale j hj).1)
      (hscale j hj).2).trans (pow_le_pow_left' hY' _)
  have hhi (j : ℤ) (hj : j ∈ Finset.Ioc L m) (k : ℤ) (hk : k ∈ Finset.Ioc L m)
      (l : ℤ) (hl : min k j < l) (_ : l ≤ k + 2) :
      ENNReal.ofReal (averagedOscillation x m l u.toFun (Q j)) ≤ 2 * Y0 ω ∧
      ENNReal.ofReal (averagedOscillation x m l f (Q j)) ≤ Yn ω := by
    have := (Finset.mem_Ioc.1 hj).1
    have := (Finset.mem_Ioc.1 hk).1
    have hsub : Q j ⊆ cube x m := (hQ j hj).symm ▸ Set.inter_subset_right
    have h := hbox (Q j) j (isBox_cube _ _) hsub l (by omega)
    exact ⟨h.2.trans (hY.trans hY'), h.1⟩
  refine (HC M x y L m hLm hy ω hω ξ u ψ hu hψ htr b B hb hB hR hA
    (2 * Y0 ω) (Yn ω) he' hlo' hhi hF).trans ?_
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [parentChainWindowSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let E (r : ℝ) := ENNReal.ofReal (cubeError M r (parentChainCentre x y m j) j L ω)
  let X := parentChainShellSum M.gamma x y L m j ω
  change E (1 / 16) * (2 * Y0 ω) + (ENNReal.ofReal (b * B) * E (s / 8) *
    (1 + E (s / 8)) * (2 * Y0 ω) + ENNReal.ofReal b * Yn ω) * X ≤ _
  calc
    _ ≤ E (1 / 16) * (2 * Y0 ω) + (ENNReal.ofReal (b * B) * E (s / 8) *
        (1 + E (s / 8)) * (2 * Y0 ω) + 2 * (ENNReal.ofReal b * Yn ω)) * X :=
      add_le_add le_rfl (mul_le_mul' (add_le_add le_rfl (le_mul_of_one_le_left'
        (by norm_num : (1 : ℝ≥0∞) ≤ 2))) le_rfl)
    _ = _ := by ring

end AnomalousScaling.TwoLevel
