module

public import AZCondensed.Local.Localized.Witness
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.coeffField
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
import AZCondensed.Local.Localized.ErrorIdentity
import AZCondensed.Local.Localized.Point
import AZCondensed.Local.Localized.Representative
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Prelim.Cubes.Volume
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.SolutionScaling
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # Uniform oscillation from the localized grid witness. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem holderHalf_congr {U : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict U] g) : holderHalfSeminorm U f = holderHalfSeminorm U g := by
  unfold holderHalfSeminorm
  apply iInf_congr
  intro v
  apply iInf_congr_Prop ⟨fun hv ↦ hv.trans h, fun hv ↦ hv.trans h.symm⟩
  intro _
  rfl

private theorem local_oscillation_le_one (M : ABKModel d) (k : ℤ) (U : Set (Vec d))
    (u : H1Function U) (g : VectorL2 U) (h : normalizedSize M k U u g ≤ 1) :
    oscillationScaled k U u.toFun ≤ 1 ∧ sizeDelta M k U g ≤ 1 := by
  unfold normalizedSize at h
  exact ⟨by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
    rw [ENNReal.ofReal_one]
    exact (le_self_add).trans h,
    le_add_self.trans h⟩

private theorem local_volume_factor_le (d : ℕ) {i j : ℤ} (h : i - j ≤ 2) :
    (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((i : ℝ) - j)) ≤ (3 : ℝ) ^ ((d : ℝ) + 2) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h' : (i : ℝ) - j ≤ 2 := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ 1 + (d : ℝ) / 2 by positivity)]

private theorem grid_sum_controls_error [NeZero d] (M : ABKModel d) (z : Vec d)
    (i K L : ℤ) (hKL : K ≤ L) (ω : Cutoff.CutoffSample d)
    (w : Fin d → ℤ) (hw : w ∈ cellIndex d i K) :
    let x := z + triadicLatticePoint i w
    (∑ j ∈ Finset.Ioc (i + 1) K, min 1 (homogenizationError x j (1 / 16)
      (fun y ↦ coeffField M.nu L ω.1 y - coarseShellAverage x j L ω.1) (sigmaBar M j))) ≤
      (Maximal.truncatedGridSum M z i K ω).toReal := by
  classical
  intro x
  let T := Cutoff.translateCutoffSample (triadicLatticePoint i w) (Cutoff.translateCutoffSample z ω)
  have ht : Cutoff.translateCutoffSample x ω = T := by
    apply Subtype.ext
    funext j
    apply ShellField.ext
    intro y
    simp only [x, T, Cutoff.translateCutoffSample, ShellField.translateSequence_apply,
      ShellField.translate_apply, add_assoc, add_comm z (triadicLatticePoint i w)]
  have he (j : ℤ) (hj : j ≤ L) :
      homogenizationError x j (1 / 16)
        (fun y ↦ coeffField M.nu L ω.1 y - coarseShellAverage x j L ω.1) (sigmaBar M j) =
        fluxCorrectedError M L j (1 / 16) T := by
    rw [← ht]
    exact homogenizationError_eq_fluxCorrectedError M x j L hj (1 / 16) (by norm_num) ω
  let B (j : ℤ) := min 1 (⨆ L' : {L' : ℤ // j ≤ L'},
    ENNReal.ofReal (fluxCorrectedError M L'.1 j (1 / 16) T))
  have hB (j : ℤ) : B j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hfinite := truncatedGridSum_ne_top M z i K ω
  calc
    _ ≤ ∑ j ∈ Finset.Ioc (i + 1) K, (B j).toReal := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_Ioc.1 hj).2.trans hKL
      rw [he j hj']
      have h := fluxCorrectedError_nonneg M L j (by norm_num : (0 : ℝ) < 1 / 16) T
      rw [← ENNReal.toReal_ofReal (le_min zero_le_one h),
        ENNReal.ofReal_min, ENNReal.ofReal_one]
      exact ENNReal.toReal_mono (hB j)
        (min_le_min_left _ (le_iSup (fun L' : {L' : ℤ // j ≤ L'} ↦
          ENNReal.ofReal (fluxCorrectedError M L'.1 j (1 / 16) T)) ⟨L, hj'⟩))
    _ ≤ ∑ j ∈ Finset.Icc (i + 1) K, (B j).toReal := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact Finset.mem_Icc.2 ⟨(Finset.mem_Ioc.1 hj).1.le, (Finset.mem_Ioc.1 hj).2⟩
      · exact fun _ _ _ ↦ ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [← ENNReal.toReal_sum (fun j _ ↦ hB j)]
      apply ENNReal.toReal_mono hfinite
      unfold Maximal.truncatedGridSum
      exact le_iSup (fun v : ↥(latticeCubeSet d i K) ↦ ∑ j ∈ Finset.Icc (i + 1) K,
        min 1 (⨆ L' : {L' : ℤ // j ≤ L'}, ENNReal.ofReal (fluxCorrectedError M L'.1 j (1 / 16)
          (Cutoff.translateCutoffSample (triadicLatticePoint i v.1)
            (Cutoff.translateCutoffSample z ω))))) ⟨w, hw⟩

private theorem exp_gridSum_le_witness (M : ABKModel d) (z : Vec d)
    {i K : ℤ} (hi : i ≤ K - 2) {a γ : ℝ} (ha : 0 ≤ a)
    (ω : Cutoff.CutoffSample d) (hD : localizedWitness M z K a γ ω ≠ ⊤) :
    Real.exp (a * (Maximal.truncatedGridSum M z i K ω).toReal) ≤
      Real.exp (a ^ 2 * Real.sqrt γ * ((K : ℝ) - i)) * (localizedWitness M z K a γ ω).toReal := by
  let n := (K - 2 - i).toNat
  have hn : (n : ℤ) = K - 2 - i := Int.toNat_of_nonneg (by omega)
  have hi' : K - 2 - (n : ℤ) = i := by omega
  have he : (n : ℝ) + 2 = (K : ℝ) - i := by exact_mod_cast (show (n : ℤ) + 2 = K - i by omega)
  have h := ENNReal.toReal_mono hD (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (a * max 0
    ((Maximal.truncatedGridSum M z (K - 2 - (n : ℤ)) K ω).toReal -
      a * ((n : ℝ) + 2) * Real.sqrt γ)))) n)
  change _ ≤ (localizedWitness M z K a γ ω).toReal at h
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), hi', he] at h
  calc
    _ ≤ Real.exp (a ^ 2 * Real.sqrt γ * ((K : ℝ) - i) + a * max 0
        ((Maximal.truncatedGridSum M z i K ω).toReal -
          a * ((K : ℝ) - i) * Real.sqrt γ)) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left (le_max_right 0
        ((Maximal.truncatedGridSum M z i K ω).toReal - a * ((K : ℝ) - i) * Real.sqrt γ)) ha
      nlinarith only [hm]
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

section

variable
    (sigmaBar_approximation : ∀ (d : ℕ) (_hd : 2 ≤ d),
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
    (sizeDelta_le_of_cube_subset : ∀ (d : ℕ) (_hd : 2 ≤ d),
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
    (oscillation_iteration_le : ∀ (d : ℕ) [NeZero d],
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
    oscillationScaled i (cube x i) u.toFun ≤
      C * (normalizedSize M b (cube x b) u g).toReal *
        Real.exp (C * ∑ j ∈ Finset.Ioc i b, eps j))

include sigmaBar_approximation sizeDelta_le_of_cube_subset oscillation_iteration_le

/-- Proposition 5.1 (oscillation). The same grid witness bounds the oscillations of all normalized
pairs and all subcubes centered in the interior. -/
theorem exists_localizedWitness_oscillation_of_inputs
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ a₀ γ₀ : ℝ, 0 < a₀ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ a : ℝ, a₀ ≤ a → ∃ C : ℝ, 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (K : ℤ) (ω : Cutoff.CutoffSample d),
      let D := localizedWitness M z K a γ ω
      ∀ L : ℤ, K ≤ L →
      ∀ (u : H1Function (cube z (K + 1))) (g : VectorL2 (cube z (K + 1))),
        IsNormalizedPair M (K + 1) (cube z (K + 1)) (coeffField M.nu L ω.1) u g →
        ∀ x ∈ cube z K, ∀ i : ℤ, i ≤ K →
          ENNReal.ofReal (oscillationScaled i (cube x i) u.toFun) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i))) * D := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨_, _, hscalar⟩ := sigmaBar_approximation d hd
  obtain ⟨S, δs, hS, hδs, hδs', hscalar⟩ := hscalar cstar hcstar.1 hcstar.2
  obtain ⟨_, _, hbudget⟩ := sizeDelta_le_of_cube_subset d hd
  obtain ⟨_, δb, _, hδb, _, hbudget⟩ := hbudget cstar hcstar.1 hcstar.2
  obtain ⟨B, hB, hiter⟩ := oscillation_iteration_le d
  refine ⟨B, min δs δb, hB, lt_min hδs hδb, (min_le_left _ _).trans hδs', ?_⟩
  intro a ha
  let P := (3 : ℝ) ^ ((d : ℝ) + 2)
  let C := max (max P (P * (B * (P + 2)))) (a ^ 2 / Real.log 3)
  have hP : 0 < P := by dsimp [P]; positivity
  have hPC : P ≤ C := (le_max_left P (P * (B * (P + 2)))).trans
    (le_max_left _ (a ^ 2 / Real.log 3))
  have hC : 0 < C := hP.trans_le hPC
  have ha0 := hB.trans_le ha
  refine ⟨C, hC, ?_⟩
  intro γ hγ hsmall M hM hR z K ω D L hKL u g hpair x hx i hi
  by_cases hD : D = ⊤
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsmall' := hsmall.trans (min_le_left δs δb)
  have hγ' := hsmall'.trans hδs'
  have hnorm := local_oscillation_le_one M (K + 1) _ u g hpair.2
  have hD1 : 1 ≤ D.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hD (one_le_localizedWitness M z K ha0.le ω)
  have hpow : 1 ≤ (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity)
      (sub_nonneg.2 (by exact_mod_cast hi)))
  by_cases hlo : i ≤ K - 2
  · obtain ⟨w, hw, _, hxi, hnest, hparent⟩ := Prelim.exists_grid_centre_cube_cover z x hlo hx
    let y := z + triadicLatticePoint i w
    have hopen := (Model.cube_isDomain y K).1
    let U := cube y K
    let u' : H1Function U := u.restrict hopen hparent
    let hg : MemVectorL2 U g := (Lp.memLp g).mono_measure (Measure.restrict_mono hparent le_rfl)
    let g' : VectorL2 U := hg.toLp g
    have hg' : (g' : Vec d → Vec d) =ᵐ[volume.restrict U] g := hg.coeFn_toLp
    have hweak : IsDivFormWeakSolutionOn (coeffField M.nu L ω.1) U u' g' := by
      exact (isDivFormWeakSolutionOn_congr_ae hg'.symm).1
        (isDivFormWeakSolutionOn_restrict hopen hparent hpair.1)
    have hosc : oscillationScaled K U u'.toFun ≤ P := by
      refine (Prelim.cube_local_volume_comparison z y (K + 1) K hparent _ u.memL2).2.1.trans ?_
      exact (mul_le_mul (local_volume_factor_le d (by omega)) hnorm.1
        (oscillationScaled_nonneg _ _ _) hP.le).trans_eq (mul_one _)
    have hδ : sizeDelta M K U g' ≤ 2 := by
      have h := hbudget γ hγ (hsmall.trans (min_le_right δs δb)) M hM hR y z K (K + 1) g hparent
      have hpow' : (3 : ℝ) ^ (-(1 / 2 - γ) * ((((K + 1) - K : ℤ) : ℝ))) ≤ 1 := by
        rw [← Real.rpow_zero (3 : ℝ)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simp only [add_sub_cancel_left, Int.cast_one, mul_one]
        linarith only [hγ']
      unfold sizeDelta at ⊢
      rw [holderHalf_congr hg']
      change sizeDelta M K U g ≤ 2
      refine h.1.trans (h.2.trans ?_)
      have hc₀ : ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((((K + 1) - K : ℤ) : ℝ)))) ≤ 2 :=
        (ENNReal.ofReal_le_ofReal (by linarith only [hpow'] : _ ≤ (2 : ℝ))).trans_eq (ENNReal.ofReal_ofNat 2)
      exact (mul_le_mul' hc₀ hnorm.2).trans_eq (mul_one _)
    have hsize : normalizedSize M K U u' g' ≤ ENNReal.ofReal (P + 2) := by
      rw [normalizedSize, ENNReal.ofReal_add hP.le (by norm_num), ENNReal.ofReal_ofNat]
      exact add_le_add (ENNReal.ofReal_le_ofReal hosc) hδ
    have hfinite := hsize.trans_lt ENNReal.ofReal_lt_top
    have hiter' := hiter M cstar S hcstar.1 (zero_lt_one.trans_le hS)
      (by rw [hM.1]; exact hscalar γ hγ hsmall' M hM hR)
      y K L hKL ω.1 u' g' hweak hfinite (i + 1) (by omega)
    dsimp only at hiter'
    let A := (Maximal.truncatedGridSum M z i K ω).toReal
    have he : Real.exp (B * ∑ j ∈ Finset.Ioc (i + 1) K, min 1
        (homogenizationError y j (1 / 16)
          (fun q ↦ coeffField M.nu L ω.1 q - coarseShellAverage y j L ω.1) (sigmaBar M j))) ≤
        Real.exp (a * A) := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (grid_sum_controls_error M z i K L hKL ω w hw) hB.le).trans
        (mul_le_mul_of_nonneg_right ha ENNReal.toReal_nonneg))
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsize
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    have hbase := (Prelim.cube_local_volume_comparison y x (i + 1) i hxi u.toFun
      (u.memL2.mono_measure (Measure.restrict_mono (hnest.trans hparent) le_rfl))).2.1
    calc
      _ ≤ P * oscillationScaled (i + 1) (cube y (i + 1)) u.toFun := hbase.trans
        (mul_le_mul_of_nonneg_right (local_volume_factor_le d (by omega)) (oscillationScaled_nonneg ..))
      _ ≤ P * (B * (P + 2) * Real.exp (a * A)) := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        exact hiter'.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht hB.le) he
          (Real.exp_nonneg _) (by positivity))
      _ ≤ P * (B * (P + 2)) * (Real.exp (a ^ 2 * Real.sqrt γ * ((K : ℝ) - i)) * D.toReal) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_gridSum_le_witness M z hlo ha0.le ω hD) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc C]
        apply mul_le_mul ((le_max_right P _).trans (le_max_left _ _)) _
          (by positivity) hC.le
        apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
        rw [Real.rpow_def_of_pos three_pos, Real.exp_le_exp]
        have hlog := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
        have h := (div_le_iff₀ hlog).1 (le_max_right (max P (P * (B * (P + 2)))) (a ^ 2 / Real.log 3))
        have hn : 0 ≤ (K : ℝ) - i := sub_nonneg.2 (by exact_mod_cast hi)
        calc
          _ ≤ (C * Real.log 3) * Real.sqrt γ * ((K : ℝ) - i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) hn
          _ = _ := by ring
  · have hbase := (Prelim.cube_local_volume_comparison z x (K + 1) i
        (local_cube_subset_of_centre hx hi) _ u.memL2).2.1
    have h := (mul_le_mul (local_volume_factor_le d (show K + 1 - i ≤ 2 by omega)) hnorm.1
      (oscillationScaled_nonneg ..) hP.le).trans_eq (mul_one P)
    refine hbase.trans (h.trans (hPC.trans ?_))
    exact (le_mul_of_one_le_right hC.le hpow).trans
      (le_mul_of_one_le_right (by positivity) hD1)

/-- Proposition 5.1 (point). The same grid witness controls the point differences of any normalized
pair, simultaneously on the interior cube and at every admissible distance scale. -/
theorem exists_localizedWitness_point_of_inputs
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, a₀ ≤ a →
      ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (K : ℤ) (ω : Cutoff.CutoffSample d),
        let D := localizedWitness M z K a γ ω
        ∀ L : ℤ, K ≤ L →
        ∀ (u : H1Function (cube z (K + 1))) (g : VectorL2 (cube z (K + 1))),
          IsNormalizedPair M (K + 1) (cube z (K + 1)) (coeffField M.nu L ω.1) u g →
          let uCont := shrinkingAverageLimit u.toFun
          ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K → ‖x - y‖ ≤ (3 : ℝ) ^ i →
            ENNReal.ofReal ((3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y|) ≤
              ENNReal.ofReal (C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i))) * D := by
  obtain ⟨a₀, δ₀, ha₀, hδ₀, hδ₀', hosc⟩ := exists_localizedWitness_oscillation_of_inputs
    sigmaBar_approximation sizeDelta_le_of_cube_subset oscillation_iteration_le d hd cstar hcstar
  obtain ⟨Q, hQ, hpoint⟩ := localized_point_bound_from_oscillation d
  refine ⟨a₀, ha₀, ?_⟩
  intro a ha
  obtain ⟨B, hB, hosc⟩ := hosc a ha
  let C := max B (Q * B)
  let δ := (1 / (2 * B)) ^ 2
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨C, min δ₀ δ, hC, lt_min hδ₀ hδ, (min_le_left _ _).trans hδ₀', ?_⟩
  intro γ hγ hsmall M hM hR z K ω D L hKL u g hnorm uCont x hx y hy i hi hxy
  by_cases hD : D = ⊤
  · by_cases hxy' : x = y
    · subst y
      simp
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy')
      rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
  rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hβ : B * Real.sqrt γ ≤ 1 / 2 := by
    have hh := Real.sqrt_le_sqrt (hsmall.trans (min_le_right δ₀ δ))
    change Real.sqrt γ ≤ Real.sqrt ((1 / (2 * B)) ^ 2) at hh
    rw [Real.sqrt_sq (by positivity)] at hh
    have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).1 hh
    nlinarith only [h]
  obtain ⟨hc, hae⟩ := localized_normalizedPair_representative hd M z (K + 1) L ω u g hnorm
  have hosc' (v : Vec d) (hv : v ∈ cube z K) (j : ℤ) (hj : j ≤ K) :
      oscillationScaled j (cube v j) u.toFun ≤
        (B * D.toReal) * (3 : ℝ) ^ (B * Real.sqrt γ * ((K : ℝ) - j)) := by
    have h := hosc γ hγ (hsmall.trans (min_le_left δ₀ δ)) M hM hR z K ω L hKL u g hnorm v hv j hj
    change ENNReal.ofReal _ ≤ ENNReal.ofReal _ * D at h
    rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity)] at h
    rw [mul_right_comm B]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  refine (hpoint z K u.toFun uCont (B * D.toReal) (B * Real.sqrt γ)
    (by positivity) hβ u.memL2 hc hae hosc' x hx y hy i hi hxy).trans ?_
  have hpow : (3 : ℝ) ^ (B * Real.sqrt γ * ((K : ℝ) - i)) ≤
      (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B _) (Real.sqrt_nonneg _))
      (sub_nonneg.2 (by exact_mod_cast hi))
  rw [show Q * (B * D.toReal) * ‖x - y‖ ^ (1 / 2 : ℝ) =
    (Q * B) * ‖x - y‖ ^ (1 / 2 : ℝ) * D.toReal by ring, mul_right_comm (_ * _) D.toReal]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_right B (Q * B)) (by positivity)) hpow
    (by positivity) (by positivity)) ENNReal.toReal_nonneg

end

end AZCondensed.Local
