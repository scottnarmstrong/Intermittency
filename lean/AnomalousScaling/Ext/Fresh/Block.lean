module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.obsChild
public import AnomalousScaling.Frozen.Defs.pairCellAvg
import AnomalousScaling.Ext.Fresh.Field
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Proof.Recurrence.FreshBlock
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Common.Range.Arithmetic

/-! # The fresh term in the pressure range

AZ (4.2), extended to the range of *The multifractal structure*, §6.1.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

open AnomalousScaling.Proof

/-- The expected fresh moment on a residue block has the clock multiplier with relative
error bounded by `C * p ^ 2 * γ` throughout the pressure range. -/
theorem recurrence_fresh_block_pressure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
    let _ := neZero_of_model M
    let ζ (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :=
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω)
    (∀ i y, Integrable (fun ω ↦ vecNorm (ζ i y ω) ^ p) M.P.toMeasure) ∧
    |(∫ ω, pairCellAvg (fun i y ↦ vecNorm (ζ i y ω) ^ p) ∂M.P.toMeasure) -
        Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
          (structureFunction M n e e' p L).toReal| ≤ C * p ^ 2 * γ *
            (structureFunction M n e e' p L).toReal := by
  obtain ⟨Jf, HF⟩ := fresh_field_of_one_le d hd cstar hcstar κ hκ
  obtain ⟨Ji, HI⟩ := block_independence d hd cstar hcstar κ hκ
  refine ⟨max Jf Ji, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, cf, hC, hcf, hcf₁, HF⟩ := HF J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀
  have HI := (HI J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀).1
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, min cf (2 * C)⁻¹, hC, lt_min hcf (inv_pos.mpr (by positivity)),
    (min_le_left _ _).trans hcf₁, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀max, HF⟩ := HF c hc (hcc.trans (min_le_left _ _))
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b hb hAM m L L' hm hL hL' hs
  have hr' := hr
  obtain ⟨hγ, hγle, hp, hpmax⟩ := hr'
  have hγmax := hγle.trans hγ₀max
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have h4 : 4 ≤ h := Range.four_le_block_length hγ hγmax hκ.1 hh
  have hh₁ : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hhR : (blockLength κ γ : ℝ) = h := by exact_mod_cast hh.symm
  have hband : p ^ 2 * γ * h ≤ c ^ 2 := by
    have hpos : 0 < γ * (h : ℝ) := mul_pos hγ (zero_lt_one.trans_le hh₁)
    rw [hhR, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr hpos)] at hpmax
    have hsq := pow_le_pow_left₀ (show 0 ≤ p * Real.sqrt (γ * h) by positivity) hpmax 2
    simpa only [mul_pow, Real.sq_sqrt hpos.le, mul_assoc] using hsq
  have hsmall : C * p ^ 2 * γ ≤ 1 / 2 := by
    have hc₁ := (hcc.trans (min_le_left _ _)).trans hcf₁
    have hpc : p ^ 2 * γ ≤ c :=
      ((le_mul_of_one_le_right (mul_nonneg (sq_nonneg p) hγ.le) hh₁).trans hband).trans
        (by simpa only [sq] using mul_le_of_le_one_left hc.le hc₁)
    have hBound : c * (2 * C) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      (by simpa only [one_div] using hcc.trans (min_le_right cf ((2 * C)⁻¹)))
    nlinarith only [mul_le_mul_of_nonneg_left hpc hCpos.le, hBound]
  have hGap : m - L = (h : ℤ) := calc
    m - L = blockLength κ M.gamma := by
      rw [hm, hL, residueScale, residueScale]
      ring
    _ = (h : ℤ) := by rw [hM.1, hh]
  have hgh : (h : ℤ) ≤ J₀ * blockLength κ γ := by
    rw [← hh]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ J₀ by omega))
  let mult := Real.exp (growthExponent d p * tau M.nu γ cstar L h)
  have hmult : 1 ≤ mult := Real.one_le_exp_iff.mpr (mul_nonneg
    (by unfold growthExponent; positivity) (recurrence_tau_nonneg _ _ _ hγ hcstar.1 L h))
  have hFixed (i : pairIndex d n L' L m) (x : Vec d) :
      |(∫ ω, vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) x) ^ p
          ∂M.P.toMeasure) - mult * vecNorm x ^ p| ≤ C * p ^ 2 * γ * vecNorm x ^ p := by
    obtain ⟨hQ, hside, hsub, hmatrix⟩ := recurrence_blockFresh_geometry M hs i h hGap
    have hF := (HF γ p hr M hM hR m (latticePt n 0) h (by omega) hgh).2
      (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)) (by positivity) hside hsub hQ
    have hx := hF.2 x
    rw [hmatrix, show m - (h : ℤ) = L by omega] at hx
    exact hx
  have hS := (recurrence_almostMonotone_bounds M (j := j) r (by omega) hAM hL hL').1
  have hI := HI γ hγ hγmax M hM hR n r b hb m L L' hm hL hL' hs
  exact recurrence_fresh_block_of_pos M ⟨hγ, hγmax⟩ hcstar hM hR he he' (zero_lt_one.trans_le hp)
    hs hS (fun i ↦ (hI i).1) (fun i ↦ (hI i).2.2.1) (fun i ↦ (hI i).2.2.2.2.1)
    (hsmall.trans_lt ((by norm_num : (1 / 2 : ℝ) < 1).trans_le hmult)) hFixed

end AnomalousScaling
