module

public import AZCondensed.Maximal.Recursion.ErrorSum
public import AZCondensed.Frozen.Defs.IsNormalizedPair
import AZCondensed.Maximal.Recursion.DriftProduct
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.LocalCube2.Pythagoras
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The affine excess on the restricted cube -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem restriction_parent_cube_subset {y z : Vec d} {j : ℤ}
    (hz : z ∈ cube y (j - 2)) : cube z (j - 1) ⊆ cube y j := by
  intro w hw
  rw [Prelim.mem_cube_iff_coord] at hz hw ⊢
  intro l
  have he : (3 : ℝ) ^ j = 3 * (3 : ℝ) ^ (j - 1) := by
    calc
      _ = (3 : ℝ) ^ (1 + (j - 1)) := congrArg (fun l : ℤ ↦ (3 : ℝ) ^ l) (by omega)
      _ = _ := by rw [zpow_add₀ (by norm_num), zpow_one]
  have hscale : (3 : ℝ) ^ (j - 2) ≤ (3 : ℝ) ^ (j - 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  calc
    |w l - y l| = |(w l - z l) + (z l - y l)| := by congr 1; ring
    _ ≤ |w l - z l| + |z l - y l| := abs_add_le _ _
    _ < _ := by
      rw [he]
      linarith [hw l, hz l, show 0 < (3 : ℝ) ^ (j - 1) by positivity]

private theorem restriction_affineExcess_le_oscillation {z : Vec d} {i : ℤ}
    {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (cube z i))) :
    affineExcessScaled i (cube z i) u ≤ oscillationScaled i (cube z i) u := by
  obtain ⟨h, _⟩ := Prelim.oscillationScaled_sq_eq_excess_add_affine z i u hu
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (oscillationScaled_nonneg ..)
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Equation (6.16). Restrict the equation and its forcing to the concentric parent at scale
`j - 1`, then apply weighted affine-excess decay with the full errors. -/
theorem restriction_affine_excess_le_of_inputs (d : ℕ) [NeZero d]
    (sigmaBar_approximation :
        ∃ J : ℕ, 64 ≤ J ∧
        ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
        ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ m : ℤ,
          |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
            sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
          C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
          (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
            (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (sizeDelta_le_of_cube_subset :
        ∃ J : ℕ, 64 ≤ J ∧
        ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
        ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (z y : Vec d) (k j : ℤ) (g : Vec d → Vec d),
          cube z k ⊆ cube y j →
          sizeDelta M k (cube z k) g ≤
            ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
              (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ∧
          ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
              (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ≤
            ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - k : ℤ) : ℝ))) *
              sizeDelta M j (cube y j) g)
    (weighted_affine_excess_le :
        ∃ C : ℝ, 0 < C ∧
        ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
        (∀ j : ℤ,
          |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
            sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
          Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
          (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
            (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
        ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
        ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
        normalizedSize M b (cube x b) u g < ⊤ →
        ∀ i : ℤ, i ≤ b →
        let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
          (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
        affineExcessScaled i (cube x i) u.toFun ≤
          C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
          C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
          C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
            oscillationScaled j (cube x j) u.toFun)
    (cstar : ℝ) (hcstar : 0 < cstar) (hcstar' : cstar ≤ 3 / 2)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (y z : Vec d) (j i : ℤ), z ∈ cube y (j - 2) → blockLength γ ≤ j - i →
    ∀ (ω : ℤ → ShellField d) (D : ℝ), 1 ≤ D →
    ∀ (u : H1Function (cube y j)) (g : VectorL2 (cube y j)),
      IsNormalizedPair M j (cube y j) (coeffField M.nu j ω) u g →
      (∀ x ∈ cube y (j - 1), ∀ l : ℤ, l ≤ j - 1 →
        oscillationScaled l (cube x l) u.toFun ≤
          C₀ * (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D) →
      ENNReal.ofReal (affineExcessScaled i (cube z i) u.toFun) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D) *
          (ENNReal.ofReal ((3 : ℝ) ^ (-((j : ℝ) - i) / 4)) + restrictionErrorSum M z i j ω) := by
  obtain ⟨_, _, hσ⟩ := sigmaBar_approximation
  obtain ⟨Cσ, γσ, hCσ, hγσ, _, hσ⟩ := hσ cstar hcstar hcstar'
  obtain ⟨_, _, hdesc⟩ := sizeDelta_le_of_cube_subset
  obtain ⟨_, γδ, _, hγδ, hγδ', hdesc⟩ := hdesc cstar hcstar hcstar'
  obtain ⟨C₁, hC₁, hfit⟩ := weighted_affine_excess_le
  let C := C₀ + 3 * C₁ * C₀ + 6 * C₁
  have hC : C₀ ≤ C := by dsimp [C]; linarith only [mul_nonneg hC₁.le hC₀.le, hC₁]
  refine ⟨C, min γσ γδ, hC₀.trans_le hC, lt_min hγσ hγδ, ?_⟩
  intro γ hγ hγmax M hM hR y z j i hz hi ω D hD u g hu hosc
  have hγquarter := (hγmax.trans (min_le_right _ _)).trans hγδ'
  have hh : 0 < blockLength γ := Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  let b := j - 1
  have hib : i ≤ b := by dsimp [b]; omega
  have hbj : b ≤ j := by dsimp [b]; omega
  let Q := cube z b
  let W := cube y j
  have hQ := (Model.cube_isDomain z b).1
  have hsub : Q ⊆ W := restriction_parent_cube_subset hz
  let ur := u.restrict hQ hsub
  have hg : MemVectorL2 Q (g : Vec d → Vec d) :=
    (Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)
  let gr := hg.toLp g
  have hgEq : (gr : Vec d → Vec d) =ᵐ[volume.restrict Q] g := hg.coeFn_toLp
  have hweak : IsDivFormWeakSolutionOn (coeffField M.nu j ω) Q ur gr := by
    have hr := isDivFormWeakSolutionOn_restrict hQ hsub hu.1
    intro φ
    refine (hr φ).trans ?_
    congr 1
    exact integral_congr_ae (hgEq.symm.mono fun x hx ↦ congrArg (fun t ↦ vecDot t _) hx)
  have hδ : sizeDelta M b Q gr ≤ 2 := by
    rw [sizeDelta, restriction_holderHalfSeminorm_congr hgEq, ← sizeDelta]
    obtain ⟨h₁, h₂⟩ := hdesc γ hγ (hγmax.trans (min_le_right _ _))
      M hM hR z y b j g hsub
    have hbase : sizeDelta M j W g ≤ 1 := (le_add_self).trans hu.2
    refine h₁.trans (h₂.trans ?_)
    have hdecay : (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - b : ℤ) : ℝ)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
      exact_mod_cast sub_nonneg.mpr hbj
    have hcoef : ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - b : ℤ) : ℝ))) ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      apply ENNReal.ofReal_le_ofReal
      linarith
    simpa only [mul_one] using (mul_le_mul_right hbase _).trans (mul_le_mul_left hcoef 1)
  have hfin : normalizedSize M b Q ur gr < ⊤ := by
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hδ.trans_lt (by norm_num)⟩
  have happ := hσ γ hγ (hγmax.trans (min_le_left _ _)) M hM hR
  rw [← hM.1] at happ
  have hfit' := hfit M cstar Cσ hcstar (by linarith) happ z b j hbj ω ur gr hweak hfin i hib
  have hz' : z ∈ cube y (j - 1) := by
    rw [Prelim.mem_cube_iff_coord] at hz ⊢
    intro k
    exact (hz k).trans_le (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) (by omega : j - 2 ≤ j - 1)) (by norm_num))
  let P := (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i)) * D
  have hP : 1 ≤ P := by
    have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hib.trans hbj)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity)) hD
  have hmon (l : ℤ) (hil : i ≤ l) (hlb : l ≤ b) :
      oscillationScaled l (cube z l) u.toFun ≤ C₀ * P := by
    refine (hosc z hz' l hlb).trans ?_
    dsimp only [P]
    rw [← mul_assoc]
    have hgap : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hib.trans hbj)
    have hgap' : (((j - 1 : ℤ) : ℝ) - l) ≤ (j : ℝ) - i := by
      push_cast
      exact sub_le_sub (by linarith) (by exact_mod_cast hil)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      ((mul_le_mul_of_nonneg_left hgap' (by positivity : 0 ≤ C₀ * Real.sqrt γ)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg γ)) hgap))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀.le) (by linarith)
  have hE := (restriction_affineExcess_le_oscillation ur.memL2).trans (hmon b hib le_rfl)
  let A := (3 : ℝ) ^ (-((j : ℝ) - i) / 4)
  have hdec : (3 : ℝ) ^ (-((b : ℝ) - i) / 4) ≤ 3 * A := by
    dsimp only [b, A]
    calc
      _ ≤ (3 : ℝ) ^ (1 + (-((j : ℝ) - i) / 4)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hdec' : (3 : ℝ) ^ (-(b - i)) ≤ 3 * A := by
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_sub]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hdec
    have : (i : ℝ) ≤ b := by exact_mod_cast hib
    linarith
  have hδ' : (sizeDelta M b Q gr).toReal ≤ 2 := by
    exact (ENNReal.toReal_mono (by norm_num) hδ).trans_eq (by norm_num)
  let E := fun l ↦ homogenizationError z l (1 / 16)
    (fun x ↦ coeffField M.nu j ω x - coarseShellAverage z l j ω) (sigmaBar M l)
  let S := Finset.Ioc i b
  let w := fun l : ℤ ↦ (3 : ℝ) ^ (-(l - i))
  let R := ∑ l ∈ S, w l * E l
  have hR₀ : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hw (l : ℤ) : 0 ≤ w l := by dsimp [w]; positivity
  have he (l : ℤ) : 0 ≤ E l := Real.sqrt_nonneg _
  have hR₁ : ENNReal.ofReal R ≤ restrictionErrorSum M z i j ω := by
    change ENNReal.ofReal (∑ l ∈ S, w l * E l) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg (hw l) (he l))]
    simp_rw [fun l ↦ ENNReal.ofReal_mul (q := E l) (hw l)]
    exact le_add_self
  have hterm : C₁ * ∑ l ∈ S, w l * min 1 (E l) * oscillationScaled l (cube z l) u.toFun ≤
      C₁ * (R * (C₀ * P)) := by
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    have hh := Finset.mem_Ioc.mp hl
    exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity))
      (hmon l hh.1.le hh.2) (oscillationScaled_nonneg ..) (mul_nonneg (hw l) (he l))
  have hc' : C₁ * C₀ ≤ C := by
    dsimp [C]
    nlinarith only [hC₀, hC₁, mul_nonneg hC₁.le hC₀.le]
  have hbound : affineExcessScaled i (cube z i) u.toFun ≤ C * P * (A + R) := by
    change affineExcessScaled i (cube z i) u.toFun ≤
      C₁ * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b Q ur.toFun +
      C₁ * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b Q gr).toReal +
      C₁ * ∑ l ∈ S, w l * min 1 (E l) * oscillationScaled l (cube z l) u.toFun at hfit'
    refine hfit'.trans ?_
    have hEn : 0 ≤ affineExcessScaled b Q ur.toFun :=
      mul_nonneg (by positivity) (affineExcessRaw_nonneg ..)
    calc
      _ ≤ C₁ * (3 * A) * (C₀ * P) + C₁ * (3 * A) * 2 + C₁ * (R * (C₀ * P)) :=
        add_le_add (add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hdec' hC₁.le) hE hEn (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hdec hC₁.le) hδ' ENNReal.toReal_nonneg (by positivity))) hterm
      _ ≤ C * P * (A + R) := by
        have h₁ : 6 * C₁ * A ≤ 6 * C₁ * A * P :=
          le_mul_of_one_le_right (by positivity) hP
        have h₂ : (C₁ * C₀) * (P * R) ≤ C * (P * R) :=
          mul_le_mul_of_nonneg_right hc' (mul_nonneg (by linarith) hR₀)
        have h₃ : 0 ≤ C₀ * P * A := by positivity
        dsimp only [C] at h₂ ⊢
        nlinarith only [h₁, h₂, h₃]
  refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hC₀.trans_le hC).le (by linarith)),
    ENNReal.ofReal_add (by positivity) hR₀]
  have hcP : C * P = (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - i))) * D := by
    dsimp only [P]
    exact (mul_assoc C _ _).symm
  rw [hcP]
  exact mul_le_mul_right (add_le_add le_rfl hR₁) _

end AZCondensed.Maximal
