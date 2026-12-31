module

public import QuenchedIntermittency.Frozen.window_descent_bounds
import AnomalousScaling.Common.Range.Arithmetic
import QuenchedIntermittency.Bridge.B2B.Descent

/-! # Descent in one window at subquadratic orders -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 6.2(a,b). For orders between one and two, the depth agrees with the order-two descent
once the block length is at least C₆. -/
theorem window_descent_bounds_subquadratic (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ tstar C' : ℝ, 0 < tstar ∧ tstar ≤ 1 / 4 ∧ 0 < C' ∧
    ∀ (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
      (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1) (C₆ εstar : ℝ),
      10 ≤ C₆ → 0 < εstar → εstar ≤ 1 / 4 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∀ γflat : ℝ, 0 < γflat →
        ∃ γdes : ℝ, 0 < γdes ∧ γdes ≤ γflat ∧
        ∀ cflat : ℝ, 0 < cflat → cflat ≤ 1 →
        ∀ γ : ℝ, 0 < γ → γ ≤ γdes →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        let h := blockLength κ γ
        32 ≤ h →
        ∀ p : ℝ, 1 ≤ p → p ≤ 2 → p ≤ cflat * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
        let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
        ∀ l : ℤ, n + 2 + kin ≤ l → ∀ x ∈ cube (0 : Vec d) (l - 2),
          let l' := l - kin
          let W := cube (0 : Vec d) l
          let V := cube x
          let err := fun ω r ↦ pathError M.nu (sigmaBar M) ∅ 1 ω x r l
          let errSum := fun ω ↦ ∑ r ∈ Finset.Icc (l' + 2) (l - 1), err ω r
          (M.P.toMeasure {ω | εstar < errSum ω} ≤
            ENNReal.ofReal (C * Real.exp (-(c * (h : ℝ) * p)))) ∧
          (εstar ≤ tstar → ∀ ω,
            let a := coeffField M.nu l ω
            homogErrorS (1 / 16) 1 0 l a (sigmaBar M l) ≤ εstar →
            errSum ω ≤ εstar →
            let u := fun e ↦ solutionFun W (cube_isDomain 0 l) a
              (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain 0 l).2.1) e 0
            let f := fun e y ↦ u e y - vecDot e y
            (∀ e : Vec d, vecNorm e = 1 →
              (∀ r ∈ Finset.Icc (l' + 2) (l - 1),
                ∃ hf : MemLp (f e) 2 (volume.restrict (V r)),
                  cubeOscillation (V r) r (f e) +
                    vecNorm (affineSlope (V r) (cube_isDomain x r) (hf.toLp (f e))) ≤ C' * εstar) ∧
              affineExcessScaled (l' + 2) (V (l' + 2)) (u e) ≤ C' * εstar ∧
              (C' * εstar ≤ 1 / 2 → cubeOscillation (V (l' + 4)) (l' + 4) (u e) ≤ 1)) ∧
            ∃ (hu : ∀ e : Vec d, MemLp (u e) 2 (volume.restrict (V (l' + 2)))) (G : Mat d),
              (∀ e : Vec d, matVecMul G e =
                affineSlope (V (l' + 2)) (cube_isDomain x (l' + 2)) ((hu e).toLp (u e))) ∧
              matrixOperatorNorm (G - 1) ≤ C' * εstar) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨tstar, C', ht, ht₄, hC', hdet⟩ := Bridge.B2B.window_descent_solution_bounds d hd
  obtain ⟨_, _, _, _, _, H⟩ := window_descent_bounds d hd
  refine ⟨tstar, C', ht, ht₄, hC', ?_⟩
  intro cstar hcstar κ hκ C₆ εstar hC₆ hε hε₄
  obtain ⟨c, C, hc, hC, H⟩ := H cstar hcstar κ hκ C₆ εstar hC₆ hε hε₄
  obtain ⟨δ, hδ, _, Hδ⟩ :=
    Range.exists_block_length_threshold hκ.1 C₆ (a := 1) one_pos 1 (c' := 1 / 4) (by norm_num)
  refine ⟨c, C, hc, hC, fun Cmol hCmol γflat hγflat ↦ ?_⟩
  obtain ⟨γdes, hγdes, hγdes', H⟩ := H Cmol hCmol γflat hγflat
  refine ⟨min γdes δ, lt_min hγdes hδ, (min_le_left ..).trans hγdes', ?_⟩
  intro _cflat _hcf _hcf' γ hγ hγle M hM hrot h hh p _hp hp₂ _hpmax n hmol kin l hl x hx
  have hh₀ : 0 ≤ h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  obtain ⟨hbig, hsmall⟩ := Hδ γ hγ (hγle.trans (min_le_right ..)) h.toNat
    (Int.toNat_of_nonneg hh₀)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hh₀] at hbig hsmall
  simp only [Real.rpow_one] at hsmall
  have hroom : 2 ≤ 1 * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have H := Real.rpow_le_rpow_of_nonpos (mul_pos hγ hhR) hsmall
      (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
    rw [show -(1 / 2 : ℝ) = -(1 / 2) by rfl, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ← Real.sqrt_eq_rpow, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [← Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
        norm_num] at H
    norm_num at H ⊢
    exact H
  have hdepth (q : ℝ) (hq : q ≤ 2) :
      max 2 ⌈C₆ * q / (h : ℝ)⌉ * h + 2 = 2 * h + 2 := by
    have hceil : ⌈C₆ * q / (h : ℝ)⌉ ≤ (2 : ℤ) := Int.ceil_le.mpr (by
      push_cast
      apply (div_le_iff₀ hhR).2
      have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ C₆ by linarith)
      linarith only [hmul, hbig])
    rw [max_eq_left hceil]
  have hk : kin = max 2 ⌈C₆ * (2 : ℝ) / (h : ℝ)⌉ * h + 2 :=
    (hdepth p hp₂).trans (hdepth 2 le_rfl).symm
  have H := H 1 one_pos le_rfl γ hγ (hγle.trans (min_le_left ..)) M hM hrot hh
    2 le_rfl hroom n hmol l (by rw [← hk]; exact hl) x hx
  intro l' W V err errSum
  have htail := H.1
  change M.P.toMeasure {ω | εstar < ∑ r ∈ Finset.Icc
    (l - (max 2 ⌈C₆ * (2 : ℝ) / ↑h⌉ * h + 2) + 2) (l - 1), err ω r} ≤
      ENNReal.ofReal (C * Real.exp (-(c * (h : ℝ) * 2))) at htail
  rw [← hk] at htail
  refine ⟨htail.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp₂
      (mul_nonneg hc.le hhR.le)))) hC.le)), ?_⟩
  intro hεt ω a htop hpath
  have hs : (l' + 2) + 3 ≤ l := by
    have := hdepth p hp₂
    change kin = 2 * h + 2 at this
    dsimp only [l']
    omega
  simpa only [show (l' + 2) + 2 = l' + 4 by omega] using
    hdet εstar hε hεt M ω 0 x l (l' + 2) hx hs htop hpath

end QuenchedIntermittency
