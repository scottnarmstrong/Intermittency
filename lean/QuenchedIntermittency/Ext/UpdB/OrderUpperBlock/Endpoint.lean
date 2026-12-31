module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.CellMoment
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Product
public import IntermittentField.Frozen.Defs.cubeMatrix
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Interior
import QuenchedIntermittency.Ext.Upd.Excess.CellGradient
import QuenchedIntermittency.Ext.Upd.Excess.CellSolution
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2QTail
import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.ExpA.Far

/-! # The upper bound for one cell

Step 5e of Section 11 (`sections/12-order.tex:219–226`): the cell gradient `|B_Q ξ|` is at most
`C^P Z₁ Z₂²` times the product of the active matrices, the rates of the good blocks and the charge
of the bad blocks. The maximum principle starts the iteration at `x_Q + □_{m-1}`, and volume
comparison ends it on `x_Q + □_{n+2}`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- An essential bound on the function bounds its affine fit. -/
theorem cubeFit_le_of_ae_abs_le {x : Vec d} {l : ℤ} {f : Vec d → ℝ} {K R : ℝ} (hK : 1 ≤ K)
    (hR : 0 ≤ R) (hf : MemLp f 2 (volume.restrict (cube x l)))
    (h : ∀ᵐ y ∂volume.restrict (cube x l), |f y| ≤ (3 : ℝ) ^ (l + 1) * R) :
    cubeFit K x l f ≤ 45 * K * R := by
  have h3 : (0 : ℝ) < 3 ^ l := by positivity
  have hB : 0 ≤ (3 : ℝ) ^ (l + 1) * R := by positivity
  have h₁ := oscillation_le_sub_const 0 hf
  simp only [sub_zero] at h₁
  have h₂ := normalizedL2On_le_of_ae_abs_le
    ((cube_isDomain x l).1.measure_pos volume (cube_isDomain x l).2.2)
    (compare_cube_domain x l).2.2.1 hB hf h
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have e : (3 : ℝ) ^ (-l) * (3 ^ (l + 1) * R) = 3 * R := by
    rw [← mul_assoc, ← zpow_add₀ three_ne_zero, neg_add_cancel_left, zpow_one]
  have h₄ := (cubeFit_le_oscillation hf).trans (mul_le_mul_of_nonneg_left (h₃.trans_eq e)
    (by norm_num))
  have hξ := vecNorm_nonneg (cubeSlope x l f)
  have h₅ : cubeFit K x l f ≤ K * cubeFit 1 x l f := by
    unfold cubeFit
    have := le_mul_of_one_le_left hξ hK
    linarith only [this]
  refine h₅.trans ((mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hK)).trans_eq (by ring))

/-- Volume comparison: the oscillation on a smaller concentric cube is at most the fit. -/
theorem oscillation_child_le_cubeFit {x : Vec d} {l v : ℤ} {n : ℕ} {f : Vec d → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hl : l = v + n) (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x v) v f ≤ ((3 : ℝ) ^ (d + 1)) ^ n * cubeFit K x l f := by
  refine (oscillation_child_le hl hf).trans (mul_le_mul_of_nonneg_left
    ((oscillation_le_cubeFit hf).trans ?_) (by positivity))
  unfold cubeFit
  exact add_le_add_right (mul_le_mul_of_nonneg_right hK (cubeExcess_nonneg x l f)) _

/-- The homogenized coefficients of two scales at distance two are comparable. -/
theorem exists_sigmaBar_add_two_le (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ → ∀ n : ℤ,
      sigmaBar M (n + 2) ≤ 6 * sigmaBar M n := by
  obtain ⟨C, γ₀, -, hγ₀, hroot⟩ := sigmaBar_root_bounds d hcstar
  refine ⟨γ₀, hγ₀, fun γ M hM hγ n ↦ ?_⟩
  obtain ⟨-, -, hup, -⟩ := hroot M hM.2.1 (hM.1.trans_le hγ) n (n + 2) (Int.le_add_of_nonneg_right
    zero_le_two)
  have hpow : (3 : ℝ) ^ (M.gamma * (((n + 2 : ℤ) : ℝ) - n)) ≤ 3 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by
      rw [Int.cast_add, add_sub_cancel_left, Int.cast_ofNat]
      linarith only [M.shellPrefix.gamma_le_quarter])
  have hmul := mul_le_mul_of_nonneg_right hpow (Annealed.sigmaBar M n).2.le
  unfold sigmaBar
  linarith only [hup, hmul]

/-- `(e.ord5.prod)` read on the cell `Q = z + □_n`: Step 5e before the moments. The blocks have the
length `P = L + g + 7`, the top block ends at `m - 3`, and `l₀` lies less than `P` above `n + 2`. -/
theorem upperBlock_cell (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {Cd : ℝ} (hCd : 100 ≤ Cd) :
    ∃ (g : ℕ) (C₇ C₈ C₉ : ℝ), 1 ≤ g ∧ 1 ≤ C₇ ∧ 1 ≤ C₈ ∧ 1 ≤ C₉ ∧
      ∀ L : ℕ, ∃ t₀ C₅ γ₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ 1 ≤ C₅ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (z ξ : Vec d) (n m l₀ : ℤ) (S : ℕ), vecNorm ξ ≤ 1 → cube z (m - 1) ⊆ cube 0 m →
      l₀ + S * (L + g + 7 : ℕ) = m - 3 → n + 2 ≤ l₀ → l₀ < n + 2 + (L + g + 7 : ℕ) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ Lh : ℤ, 2 ≤ Lh → ∀ t ≤ t₀,
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube z n) ω) ξ) ≤
        C₉ ^ (L + g + 7) * cellFactor M z n m ω *
        (∏ j ∈ Finset.Icc 1 S,
          matrixOperatorNorm (1 + activeMatrix M L z (l₀ + (j : ℕ) * (L + g + 7 : ℕ)) ω)) *
        Real.exp (C₇ * goodBlockRate M Cd m Lh L g t C₅ z l₀ S ω +
          (L + g + 7 : ℕ) * Real.log C₈ * badBlockCount M Cd Lh L g t z l₀ S ω) := by
  obtain ⟨g, K, C₇, C₈, hg, hK, hC₇, hC₈, hprod⟩ := upperBlock_prod d hd hcstar hCd
  obtain ⟨C, hC, hgrad⟩ := qAnnB_cellGradient_le_oscillation d
  obtain ⟨γσ, hγσ, hσ⟩ := exists_sigmaBar_add_two_le d hcstar
  obtain ⟨_, γZ, _, hγZ, hcell⟩ := exists_cellFactor_moment_le d hd hcstar
  let R : ℝ := (1 / 2) * Real.sqrt (d : ℝ)
  have hR : 0 ≤ R := by positivity
  let A : ℝ := 1 + C * (45 * K * R)
  let D : ℝ := ((3 : ℝ) ^ (d + 1)) ^ 2
  have hK₀ := zero_le_one.trans hK
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hD : 1 ≤ D := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨g, C₇, C₈, A * D, hg, hC₇, hC₈, one_le_mul_of_one_le_of_one_le hA hD, fun L ↦ ?_⟩
  obtain ⟨t₀, C₅, γ₀, ht₀, ht₀', hC₅, hγ₀, hprod⟩ := hprod L
  refine ⟨t₀, C₅, min γ₀ (min γσ γZ), ht₀, ht₀', hC₅, lt_min hγ₀ (lt_min hγσ hγZ), ?_⟩
  intro γ M hM hrot hγ z ξ n m l₀ S hξ hwin htop hl₀ hl₀'
  obtain ⟨hγ₁, hγ₂⟩ := le_min_iff.1 hγ
  obtain ⟨hγ₂, hγ₃⟩ := le_min_iff.1 hγ₂
  have hS : (0 : ℤ) ≤ S * (L + g + 7 : ℕ) := by positivity
  have hZ := (hcell γ M hM hrot hγ₃ z n m (by omega)).2.1
  filter_upwards [hprod γ M hM hγ₁ z, ae_bounded_affineCellSolution M m ξ] with ω hω hu Lh hLh t ht
  obtain ⟨u, hweak, hgradU, hsup⟩ := hu
  have hopen := (cube_isDomain z (m - 1)).1
  let w : H1Function (cube z (m - 1)) := u.restrict hopen hwin
  have hw : MemLp u.toFun 2 (volume.restrict (cube z (m - 1))) := w.memL2
  have hstep := hω Lh hLh t ht l₀ m (m - 1) S (by omega) (by omega) w
    (isDivFormWeakSolutionOn_restrict hopen hwin hweak)
  change cubeFit K z (l₀ + 2) u.toFun ≤ cubeFit K z _ u.toFun * _ * _ at hstep
  rw [show l₀ + S * (L + g + 7 : ℕ) + 2 = m - 1 by omega] at hstep
  have hsup' : ∀ᵐ y ∂volume.restrict (cube z (m - 1)),
      |u.toFun y| ≤ (3 : ℝ) ^ (m - 1 + 1) * R := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hwin hsup] with y hy
    rw [sub_add_cancel]
    exact hy.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR hξ) (by positivity))
  have hfit := cubeFit_le_of_ae_abs_le hK hR hw hsup'
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ l₀ - n by omega)
  have hosc := oscillation_child_le_cubeFit hK (show l₀ + 2 = n + 2 + (N : ℤ) by omega)
    (hw.mono_measure (Measure.restrict_mono (compare_cube_mono z (by omega)) le_rfl))
  have hcellb := hgrad M ω ξ z n m ((compare_cube_mono z (by omega)).trans hwin)
    (hσ γ M hM hγ₂ n) _ _ (rootCutoffShift_isSkew M.nu 1 z n m ω)
    (rootCutoffShift_isSkew M.nu 1 z (n + 2) m ω) u hweak hgradU
  change _ ≤ C * cellFactor M z n m ω * _ at hcellb
  have hDN : ((3 : ℝ) ^ (d + 1)) ^ N ≤ D ^ (L + g + 7) := by
    rw [show D ^ (L + g + 7) = ((3 : ℝ) ^ (d + 1)) ^ (2 * (L + g + 7)) from (pow_mul _ _ _).symm]
    exact pow_le_pow_right₀ (one_le_pow₀ (show (1 : ℝ) ≤ 3 by norm_num)) (by omega)
  have hAP : C * (45 * K * R) ≤ A ^ (L + g + 7) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hA (by omega))
  have hZ₀ := zero_le_one.trans (hZ ω)
  set Pr := ∏ j ∈ Finset.Icc 1 S,
    matrixOperatorNorm (1 + activeMatrix M L z (l₀ + (j : ℕ) * (L + g + 7 : ℕ)) ω)
  have hPr : 0 ≤ Pr := Finset.prod_nonneg fun j _ ↦ matrixOperatorNorm_nonneg _
  set X := Real.exp (C₇ * goodBlockRate M Cd m Lh L g t C₅ z l₀ S ω +
    (L + g + 7 : ℕ) * Real.log C₈ * badBlockCount M Cd Lh L g t z l₀ S ω)
  have hX : 0 ≤ X := Real.exp_nonneg _
  have h₁ : cubeFit K z (l₀ + 2) u.toFun ≤ 45 * K * R * Pr * X :=
    hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfit hPr) hX)
  calc
    _ ≤ C * cellFactor M z n m ω * (D ^ (L + g + 7) * (45 * K * R * Pr * X)) := by
      refine hcellb.trans (mul_le_mul_of_nonneg_left (hosc.trans ?_) (mul_nonneg hC.le hZ₀))
      exact mul_le_mul hDN h₁ (cubeFit_nonneg hK₀ _ _ _) (by positivity)
    _ = C * (45 * K * R) * (D ^ (L + g + 7) * (cellFactor M z n m ω * Pr * X)) := by ring
    _ ≤ A ^ (L + g + 7) * (D ^ (L + g + 7) * (cellFactor M z n m ω * Pr * X)) :=
      mul_le_mul_of_nonneg_right hAP (by positivity)
    _ = _ := by rw [mul_pow]; ring

end QuenchedIntermittency.OrderBlock
