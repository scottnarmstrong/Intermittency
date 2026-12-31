module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.coeffField
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Prelim.Fractional.Holder
import AZCondensed.Frozen.coeffField_isUniformlyElliptic
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # Forced interior gradient energy after subtracting the constant skew. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

/-- A coarse shell average is a constant skew matrix. -/
theorem local_coarseShellAverage_skew (x : Vec d) (i L : ℤ) (ω : ℤ → ShellField d) :
    matTranspose (coarseShellAverage x i L ω) = -coarseShellAverage x i L ω := by
  ext j k
  change volumeAverage (cube x i) (fun y ↦ Cutoff.finiteShellIncrement ω (min i L) L y k j) =
    -volumeAverage (cube x i) (fun y ↦ Cutoff.finiteShellIncrement ω (min i L) L y j k)
  have he (y : Vec d) :
      Cutoff.finiteShellIncrement ω (min i L) L y k j =
        -Cutoff.finiteShellIncrement ω (min i L) L y j k :=
    congrFun (congrFun (Cutoff.finiteShellIncrement_skew ω (min i L) L y) j) k
  simp only [he, volumeAverage, integral_neg, mul_neg]

private theorem fractional_holder_seminorm_eq (Q : Set (Vec d)) (f : Vec d → Vec d) :
    Prelim.holderHalfSeminorm Q f = holderHalfSeminorm Q f := by
  have hn (v : Vec d) : euclideanNorm v = Book.Ch02.vecNorm v := by
    refine (sq_eq_sq₀ (euclideanNorm_nonneg _) (Book.Ch02.vecNorm_nonneg _)).mp ?_
    rw [euclideanNorm_sq, Book.Ch02.vecNorm_sq_eq_vecNormSq]
  have hz : Book.Ch02.vecNorm (0 : Vec d) = 0 := (hn _).symm.trans euclideanNorm_zero
  simp only [Prelim.holderHalfSeminorm, Prelim.holderHalfSup, holderHalfSeminorm, euclideanDist, hn]
  congr 1 with f'
  congr 1 with hf'
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ ?_
    by_cases hxy : x = y
    · subst y
      simp only [sub_self, hz, zero_div, ENNReal.ofReal_zero, zero_le]
    · exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  · exact iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦
      iSup_le fun _ ↦ le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))

/-- Subtracting the coarse shell average preserves the scalar symmetric part. -/
theorem local_shifted_coeff_add_transpose (M : ABKModel d) (x : Vec d) (i L : ℤ)
    (ω : ℤ → ShellField d) (y : Vec d) :
    let a := coeffField M.nu L ω y - coarseShellAverage x i L ω
    a + matTranspose a = (2 * M.nu) • (1 : Mat d) := by
  intro a
  have h := (Model.shell_series_ae M).2 ω L |>.2 y
  have hsym : symmPart a = M.nu • (1 : Mat d) := by
    change symmPart (coeffField M.nu L ω y - coarseShellAverage x i L ω) = _
    rw [symmPart_sub_const_of_skew (local_coarseShellAverage_skew x i L ω), h]
  rw [symmPart_eq_smul_add_transpose] at hsym
  have h₂ := congrArg (fun A : Mat d ↦ (2 : ℝ) • A) hsym
  norm_num [smul_smul] at h₂
  exact h₂

/-- The first inequality of the forced pointwise estimate
(Section 7). The forcing budget on the larger concentric cube pays for its fractional seminorm. -/
theorem local_forced_gradient_le_size_of_inputs (d : ℕ) [NeZero d]
    (e_local_caccioppoli_forced :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) w g →
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
          C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
            (oscillationScaled n (cube y n) w.toFun +
              (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal))
    (e_diffusivity :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ l l' : ℤ, l ≤ l' →
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
          2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ ∧
        (1 / 2 : ℝ) * sigmaBar M l ≤ sigmaBar M l' ∧
        sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' - l : ℤ) : ℝ)) * sigmaBar M l) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (x : Vec d) (j L : ℤ) (ω : ℤ → ShellField d),
    let Q := cube x (j + 2)
    ∀ (u : H1Function Q) (g : VectorL2 Q),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) Q u g →
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x j) u.grad) ≤
        ENNReal.ofReal (C * (1 + homogenizationError x (j + 2) (1 / 16)
          (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x (j + 2) L ω)
          (sigmaBar M (j + 2))) ^ 4) * normalizedSize M (j + 2) Q u g := by
  obtain ⟨A, hA, hcacc⟩ := e_local_caccioppoli_forced
  obtain ⟨B, hB, hfrac⟩ := Prelim.fracFullNorm_center_le_holderHalf d
  obtain ⟨_, _, hdiff⟩ := e_diffusivity
  intro cstar hcstar hstar
  obtain ⟨_, γ₀, _, hγ₀, hγ₄, hdiff⟩ := hdiff cstar hcstar hstar
  refine ⟨2 * A * max 1 B, γ₀, by positivity, hγ₀, hγ₄, ?_⟩
  intro γ hγ hsmall M hM hR x j L ω Q u g hu
  let i := j + 2
  let σ := sigmaBar M i
  let δ := sizeDelta M i Q g
  let a := fun y ↦ coeffField M.nu L ω y - coarseShellAverage x i L ω
  let E := homogenizationError x i (1 / 16) a σ
  have hσ : 0 < σ := (Annealed.sigmaBar M i).2
  have hσj : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hfac : 0 < 2 * A * max 1 B * (1 + E) ^ 4 := by positivity
  by_cases hδ : δ = ⊤
  · change _ ≤ ENNReal.ofReal (2 * A * max 1 B * (1 + E) ^ 4) *
      (ENNReal.ofReal (oscillationScaled i Q u.toFun) + δ)
    simp only [hδ, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hfac).ne', le_top]
  have hH : Prelim.holderHalfSeminorm Q g ≠ ⊤ := by
    intro ht
    rw [fractional_holder_seminorm_eq] at ht
    apply hδ
    unfold δ sizeDelta
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
  have hbudget : Prelim.forcingBudget σ i Q g = δ := by
    change Prelim.forcingBudget σ i Q g = sizeDelta M i Q g
    rw [Prelim.forcingBudget, sizeDelta, fractional_holder_seminorm_eq]
  obtain ⟨_, hfrac₁, hfrac₂⟩ := hfrac x i g σ hσ hH
  rw [hfrac₂, hbudget, ← ENNReal.ofReal_toReal hδ, ← ENNReal.ofReal_mul (by positivity)] at hfrac₁
  rw [Prelim.fracFullNorm, Prelim.fracSeminorm_sub_const] at hfrac₁
  have hsemi : ENNReal.ofReal ((3 : ℝ) ^ ((i : ℝ) / 4)) *
      Prelim.fracSeminorm (1 / 4) Q g ≤ ENNReal.ofReal (B * σ * δ.toReal) :=
    (le_add_left le_rfl).trans hfrac₁
  have hsemiFin : Prelim.fracSeminorm (1 / 4) Q g < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hsemi
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hsemi)
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsemi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hs
  have hs' : (3 : ℝ) ^ ((i : ℝ) / 4) / σ *
      (Prelim.fracSeminorm (1 / 4) Q g).toReal ≤ B * δ.toReal := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
    convert hs using 1
    ring
  have hcoeff := coeffField_isUniformlyElliptic M.nu_pos L ω (Model.cube_isDomain x i).2.1
  have hsym : ∀ᵐ y ∂volume.restrict Q, a y + matTranspose (a y) = (2 * M.nu) • (1 : Mat d) :=
    ae_of_all _ (local_shifted_coeff_add_transpose M x i L ω)
  have heq : IsDivFormWeakSolutionOn a Q u g :=
    isDivFormWeakSolutionOn_sub_const_of_skew (local_coarseShellAverage_skew x i L ω) hu
  have hgrad := hcacc x i M.nu σ M.nu_pos hσ a (fun k l ↦
    (hcoeff.1 k l).sub (memLp_top_const _)) hsym u g hsemiFin heq
  have hσcomp : σ ≤ 4 * sigmaBar M j := by
    have h := (hdiff γ hγ hsmall M hM hR j i (by dsimp [i]; omega)).2.2
    have hpow : (3 : ℝ) ^ (γ * ((i - j : ℤ) : ℝ)) ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (z := 1 / 2) ?_).trans ?_
      · rw [show i - j = 2 by dsimp [i]; omega, Int.cast_ofNat]
        linarith only [hsmall.trans hγ₄]
      · rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    exact h.trans (by
      have hh := mul_le_mul_of_nonneg_right hpow hσj.le
      linarith only [hh])
  have hsqrt : Real.sqrt (M.nu / sigmaBar M j) ≤ 2 * Real.sqrt (M.nu / σ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [← mul_div_assoc, div_le_div_iff₀ hσj hσ]
    have h := mul_le_mul_of_nonneg_left hσcomp M.nu_pos.le
    linarith only [h]
  have hM := oscillationScaled_nonneg i Q u.toFun
  have hsum : oscillationScaled i Q u.toFun + B * δ.toReal ≤
      max 1 B * (oscillationScaled i Q u.toFun + δ.toReal) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left hM (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)
  have hj : i - 2 = j := by dsimp [i]; omega
  rw [hj] at hgrad
  have hmain : Real.sqrt (M.nu / sigmaBar M j) * vectorNormalizedL2On (cube x j) u.grad ≤
      2 * A * max 1 B * (1 + E) ^ 4 * (oscillationScaled i Q u.toFun + δ.toReal) := by
    calc
      _ ≤ (2 * Real.sqrt (M.nu / σ)) * vectorNormalizedL2On (cube x j) u.grad :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ ≤ 2 * (A * (1 + E) ^ 4 * (oscillationScaled i Q u.toFun +
          (3 : ℝ) ^ ((i : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) Q g).toReal)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hgrad (by norm_num)
      _ ≤ 2 * (A * (1 + E) ^ 4 * (max 1 B * (oscillationScaled i Q u.toFun + δ.toReal))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((add_le_add_right hs' _).trans hsum) (by positivity)) (by norm_num)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal hmain).trans_eq ?_
  rw [ENNReal.ofReal_mul hfac.le, ENNReal.ofReal_add hM ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hδ]
  rfl

end AZCondensed.Maximal
