module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Step.BlockReadout
import AnomalousScaling.Ext.Step.ResidueMoments
import AnomalousScaling.Ext.Step.BlockTail
import AnomalousScaling.Ext.Defect.Main
import AnomalousScaling.Ext.Fresh.Block
import AnomalousScaling.Ext.Decor.Centered
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.SecondOrder.Chain1.Average
import AnomalousScaling.FirstOrder.OneShellA.Sign

/-! # The pressure recurrence for orders one through two

*The multifractal structure*, §6.1, equation (6.2), on the original AZ residue blocks.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Step

private theorem step_pressure_rectangle {κ c : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < c) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₁ → 1 ≤ p → p ≤ 2 →
        (γ, p) ∈ pressureRange κ c γ₁ := by
  obtain ⟨γ₁, hγ₁, hγ₁', H⟩ :=
    Range.exists_block_length_threshold hκ 1 (a := 1) one_pos 1 (show 0 < c ^ 2 / 4 by positivity)
  refine ⟨γ₁, hγ₁, hγ₁', fun γ p hγ hγle hp hp₂ ↦ ⟨hγ, hγle, hp, ?_⟩⟩
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ]) (abs_nonneg _)))
  obtain ⟨hh₁, hsmall⟩ := H γ hγ hγle h hh
  have hhR : (blockLength κ γ : ℝ) = h := by exact_mod_cast hh.symm
  have hpos : 0 < γ * (h : ℝ) := mul_pos hγ (zero_lt_one.trans_le hh₁)
  change p ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ))
  rw [hhR, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  refine (le_of_sq_le_sq ?_ hc.le)
  rw [Real.rpow_one, Real.rpow_one] at hsmall
  rw [mul_pow, Real.sq_sqrt hpos.le]
  calc
    _ ≤ 4 * (γ * (h : ℝ)) := mul_le_mul_of_nonneg_right
      (by have := pow_le_pow_left₀ (zero_le_one.trans hp) hp₂ 2; norm_num at this; exact this) hpos.le
    _ ≤ _ := by linarith only [hsmall]

private theorem step_cellAvg_mul_rpow {d : ℕ} {n L' : ℤ}
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (f : pairCells d n L' i → ℝ)
    {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) :
    ENNReal.ofReal (cellAvg _ (fun y ↦ f y * t ^ k)) =
      ENNReal.ofReal (cellAvg _ f) * ENNReal.ofReal t ^ k := by
  simp_rw [mul_comm (f _), so_cellAvg_mul i, ENNReal.ofReal_mul (Real.rpow_nonneg ht _),
    ← ENNReal.ofReal_rpow_of_nonneg ht hk, mul_comm]

private theorem step_pressure_add_errors {u v w E M A B D : ℝ}
    (hT : |u - v - w| ≤ A) (hF : |v - E| ≤ B) (hD : |w - M| ≤ D) :
    |u - E - M| ≤ A + B + D := by
  rw [show u - E - M = ((u - v - w) + (v - E)) + (w - M) by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hT hF)) hD)

/-- *The multifractal structure* (6.2) with the pressure clock and lagged mean slope on the AZ
residue. -/
theorem pressure_recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₁ : ℝ, 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ γ p : ℝ, 0 < γ → γ ≤ γ₁ → 1 ≤ p → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      let x := structureFunction M n e e' p
      x m < ⊤ ∧
      |(x m).toReal - Real.exp (growthExponent d p *
        tau M.nu γ cstar L (blockLength κ γ).toNat) * (x L).toReal -
        p * meanSlope M hs * (x L').toReal| ≤ C * γ * ((x L).toReal + (x L').toReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Jr, HR⟩ := step_residue_relative_moments d hd cstar κ hcstar hκ
  obtain ⟨Ju, HU⟩ := so_upsilon_moments_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨Jw, HW⟩ := Second.second_order_pressure d hd cstar hcstar κ hκ
  obtain ⟨Jt, HT⟩ := step_lagged_exceptional_measure d hd cstar hcstar κ hκ
  obtain ⟨Jd, HD⟩ := Decor.cutoff_slope_decoupling_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨Jf, HF⟩ := recurrence_fresh_block_pressure d hd cstar hcstar κ hκ
  refine ⟨max Jr (max Ju (max Jw (max Jt (max Jd Jf)))), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJr, hJu, hJw, hJt, hJd, hJf⟩ := hJ
  obtain ⟨Cr, cr, hCr, hcr, HR⟩ := HR J j J₀ hJr hj hJ₀
  obtain ⟨Cu, cu, hCu, hcu, HU⟩ := HU J j J₀ hJu hj hJ₀ 0
  obtain ⟨Cw, cw, hCw, hcw, _, HW⟩ := HW J j J₀ hJw hj hJ₀
  obtain ⟨ct, hct, _, HT⟩ := HT J j J₀ hJt hj hJ₀
  obtain ⟨Cd, cd, hCd, hcd, _, HD⟩ := HD J j J₀ hJd hj hJ₀
  obtain ⟨Cf, cf, hCf, hcf, _, HF⟩ := HF J j J₀ hJf hj hJ₀
  let c := min cr (min cu (min cw (min ct (min cd cf))))
  have hc : 0 < c := lt_min hcr.1 (lt_min hcu.1 (lt_min hcw (lt_min hct (lt_min hcd hcf))))
  have hcl : c ≤ cr ∧ c ≤ cu ∧ c ≤ cw ∧ c ≤ ct ∧ c ≤ cd ∧ c ≤ cf := by
    dsimp [c]
    constructor <;> first | exact min_le_left _ _ | exact ⟨
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
  obtain ⟨γr, hgR, HR⟩ := HR c ⟨hc, hcl.1⟩
  obtain ⟨γu, hgU, HU⟩ := HU c ⟨hc, hcl.2.1⟩
  obtain ⟨γw, hgW, _, HW⟩ := HW c hc hcl.2.2.1
  obtain ⟨γt, hgT, _, HT⟩ := HT c hc hcl.2.2.2.1
  obtain ⟨γd, hgD, _, HD⟩ := HD c hc hcl.2.2.2.2.1
  obtain ⟨γf, hgF, _, HF⟩ := HF c hc hcl.2.2.2.2.2
  obtain ⟨γb, hgB, hgB', HB⟩ := step_pressure_rectangle hκ.1 hc
  let γ₁ := min γb (min γr (min γu (min γw (min γt (min γd γf)))))
  let B : ℝ := max 4 (max Cr (max Cu ((2 * Cw) ^ 2)))
  have hB : 4 ≤ B := le_max_left _ _
  have hBr : Cr ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBu : Cu ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBw : (2 * Cw) ^ 2 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C := 248 * B + Cd + 4 * Cf
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hB, hCd, hCf]
  refine ⟨C, γ₁, hC, lt_min hgB (lt_min hgR.1 (lt_min hgU.1 (lt_min hgW (lt_min hgT (lt_min hgD hgF))))),
    (min_le_left _ _).trans hgB', ?_⟩
  intro γ p hγ hγ₁ hp hp₂ M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs x
  have hγle : γ ≤ 1 / 256 := hγ₁.trans ((min_le_left _ _).trans hgB')
  simp only [γ₁, le_min_iff] at hγ₁
  obtain ⟨hγb, hγr, hγu, hγw, hγt, hγd, hγf⟩ := hγ₁
  have hr := HB γ p hγ hγb hp hp₂
  let a := b - 1 - j
  have hna : (a : ℤ) = (b : ℤ) - 1 - j := by dsimp [a]; omega
  have ha : a ≤ b - 1 := Nat.sub_le _ _
  have hS : x L' < ⊤ := by
    change structureFunction M n e e' p L' < ⊤
    have H := (hmono a a le_rfl ha).2.1
    rw [hL', ← hna, residueScale]
    exact H
  let S := (x L').toReal
  have hSto : ENNReal.ofReal S = x L' := ENNReal.ofReal_toReal hS.ne
  have hBn : 0 ≤ B := by linarith only [hB]
  have hh : blockLength κ M.gamma = blockLength κ γ := congrArg (blockLength κ) hM.1
  have hmL : m - L = blockLength κ γ := by rw [← hh, hm, hL, residueScale, residueScale]; ring
  have hLL' : L - L' = (j : ℤ) * blockLength κ γ := by
    rw [← hh, hL, hL', residueScale, residueScale]
    ring
  have hK (i : pairIndex d n L' L m) : AEMeasurable (coarseSlope M hs i) M.P.toMeasure :=
    (FirstOrder.measurable_osaG M hs i m).aemeasurable.congr (FirstOrder.osaG_top_ae M hs i)
  have hR := HR γ p ⟨hγ, hγr, hr.2.2⟩ hp₂ M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs
  have hU := HU γ p ⟨hγ, hγu, hr.2.2⟩ M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs
  have hW := (HW γ p ⟨hγ, hγw, hr.2.2⟩ M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs).2
  have hTail := HT γ p ⟨hγ, hγt, hr.2.2⟩ hp₂ M hM hrot n L' L m hmL hLL' hs
  have hD := HD γ p ⟨hγ, hγd, hr.2.2⟩ hp₂ M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs
  have hF := HF γ p ⟨hγ, hγf, hr.2.2⟩ M hM hrot n e e' he he' r b hb hmono m L L' hm hL hL' hs
  have hW' : _ ≤ ENNReal.ofReal (B * γ ^ p * S) := hW.trans (by
    rw [ENNReal.ofReal_mul (mul_nonneg hBn (Real.rpow_nonneg hγ.le _)), hSto]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [Real.mul_rpow (mul_nonneg (zero_le_one.trans hCw) (zero_le_one.trans hp)) hγ.le]
    refine mul_le_mul_of_nonneg_right (?_ : (Cw * p) ^ p ≤ B) (Real.rpow_nonneg hγ.le _)
    have h : 1 ≤ 2 * Cw := by linarith only [hCw]
    have hprod : Cw * p ≤ 2 * Cw := by
      rw [mul_comm Cw p]
      exact mul_le_mul_of_nonneg_right hp₂ (zero_le_one.trans hCw)
    exact (Real.rpow_le_rpow (by positivity) hprod
      (zero_le_one.trans hp)).trans ((Real.rpow_le_rpow_of_exponent_le h hp₂).trans
        ((Real.rpow_two _).le.trans hBw)))
  have hbound {C₀ t : ℝ} (hCB : C₀ ≤ B) :
      ENNReal.ofReal (C₀ * γ ^ t) * x L' ≤ ENNReal.ofReal (B * γ ^ t * S) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hBn (Real.rpow_nonneg hγ.le _)), hSto]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hγ.le _))) _
  have hTay := step_block_readout M hd ⟨hγ, hγle⟩ hcstar hM hrot hs he he' hp hp₂ hB hK hS
    (fun i ↦ by
      obtain ⟨hm, hmo⟩ := hU i 0 0
      have hh := step_lagged_base_moment M hd ⟨hγ, hγle⟩ hcstar hM hrot hs i he he'
        (zero_lt_one.trans_le hp) hm (hmo p ⟨hp, by norm_num; linarith only [hp]⟩)
      refine hh.trans ?_
      rw [ENNReal.ofReal_mul hBn, hSto]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hBu) _)
    (fun k hk i ↦ by
      have hk₁ : 0 ≤ k ∧ k ≤ p := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        rcases hk with rfl | rfl | rfl <;> constructor <;> linarith only [hp]
      have h := (hR i).1 k hk₁.1 hk₁.2
      simp_rw [step_cellAvg_mul_rpow i.1 _ (matrixOperatorNorm_nonneg _) hk₁.1]
      exact h.trans (hbound hBr))
    (fun v hv hv₂ i ↦ by
      have h := (hR i).2 v hv hv₂
      simp_rw [step_cellAvg_mul_rpow i.1 _ (matrixOperatorNorm_nonneg _) hv.le,
        step_grand_cellAvg]
      exact h.trans (hbound hBr))
    hW' hTail hF.1 hD.2.2.1.aestronglyMeasurable
  refine ⟨hTay.1, ?_⟩
  have hF' : _ ≤ 4 * Cf * γ * (x L).toReal := hF.2.trans (by
    have hp4 : p ^ 2 ≤ 4 := by nlinarith only [hp, hp₂, mul_nonneg (sub_nonneg.mpr hp₂) (by linarith : 0 ≤ 2 + p)]
    have hh : Cf * p ^ 2 ≤ 4 * Cf := by
      rw [mul_comm 4 Cf]
      exact mul_le_mul_of_nonneg_left hp4 (zero_le_one.trans hCf)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hγ.le) ENNReal.toReal_nonneg)
  have H := step_pressure_add_errors hTay.2 hF' hD.2.2.2
  rw [← mul_assoc p] at H
  refine H.trans ?_
  dsimp [C, S]
  have hL₀ : 0 ≤ (x L).toReal := ENNReal.toReal_nonneg
  have hS₀ : 0 ≤ (x L').toReal := ENNReal.toReal_nonneg
  nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 248 * B + Cd) hγ.le) hL₀,
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ 4 * Cf) hγ.le) hS₀]

end AnomalousScaling.Step
