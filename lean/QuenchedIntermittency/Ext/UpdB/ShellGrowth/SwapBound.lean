module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
public import QuenchedIntermittency.Frozen.Defs.Separation_qigrowA_count
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.BackgroundEvent
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.SwapProb
import QuenchedIntermittency.Separation.Background.Prob.Event
import QuenchedIntermittency.Separation.General.Perturbation
import QuenchedIntermittency.Separation.Growth.Induction.Event
import QuenchedIntermittency.Separation.Growth.Main.Moment
import QuenchedIntermittency.Separation.Growth.Main.ShiftedField

/-! # The probability of a large central cell (e.bsB.swap)

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`), in the form with removed noise.
On the background event of the removed sample the swap at all active scales gives the growth of Proposition
10.3 along the central cell. The probability of the swap is a constant for each active scale. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Separation
open scoped NNReal ENNReal

namespace QuenchedIntermittency.ShellGrowth

/-- **The swap lower bound (e.bsB.swap).** The constants `B, c, L, Ds, Kmin` depend only on `d` and
`c*`, and the probability `q` of one swap on `d, c*, A, amp, lam₂`. For small `γ`, every depth
`m - n ≥ L + 2 + Ds` and every model made of the shot noise, the central cell matrix at depth `m - n` has
size at least `exp (c K √γ S) / 4` with probability at least `exp (-B (m - n + 1)) q^S`, where
`K = A amp` and `S` is the number of active scales. -/
theorem swap_lower_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (B c : ℝ) (L Ds : ℤ) (Kmin : ℝ), 1 ≤ B ∧ 0 < c ∧ 0 < L ∧ 0 < Ds ∧ 1 ≤ Kmin ∧
      ∀ (A amp : ℝ) (lam₂ : ℝ≥0), Kmin ≤ A * amp → 0 < lam₂ → lam₂ ≤ 1 →
      ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ Cmol ≥ 0, ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γK →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ShellField.zeroShellLaw M.P = bumpLaw d A amp lam₂ →
      ∀ n m : ℤ, L + 2 + Ds ≤ m - n →
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1)) * q ^ (qigrowA_count n m L Ds).toNat) ≤
        M.P.toMeasure {ω : ℤ → ShellField d |
          1 / 4 * Real.exp (c * (A * amp) * Real.sqrt γ * (qigrowA_count n m L Ds : ℝ)) ≤
            vecNorm (matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n) ω)
              (basisVec 0))} := by
  classical
  obtain ⟨B, γ₁, T, hB, hγ₁, hT, hback⟩ := removed_background d cstar hc.1
  obtain ⟨z₀, E, cG, Cf, f, hcG, hCf, hE0, hE, hEsum, hz₀, hf, -, hfs, hfw, hfsol⟩ :=
    exists_bump_direction d hd contDiff_smoothProfile (fun _ ↦ smoothProfile_eq_zero)
      ⟨0, smoothProfile_zero_pos.ne'⟩ fun _ _ ↦ smoothProfile_radial
  let z (p : Fin d) : Vec d := if p = 0 then 0 else z₀ p
  have hz1 (p : Fin d) : ‖z p‖ ≤ 1 / 5 := by
    by_cases hp : p = 0
    · simp [z, hp]
    · simpa only [z, ite_eq_right hp] using (hz₀ p hp).1
  have hzpos (p a : Fin d) : 0 ≤ z p a := by
    by_cases hp : p = 0
    · simp [z, hp]
    · simpa only [z, ite_eq_right hp] using (hz₀ p hp).2 a
  have hpot : bumpPotential smoothProfile z₀ E = bumpPotential smoothProfile z E := by
    funext x a b
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p = 0
    · rw [hp, hE0, Matrix.zero_apply, mul_zero, mul_zero]
    · simp only [z, ite_eq_right hp]
  rw [hpot] at hf
  have hEsum' : ∑ p, matrixFrobeniusNorm (E p) ≤ 1 / 2 := hEsum
  have hE1 (p : Fin d) : matrixFrobeniusNorm (E p) < 1 :=
    ((Finset.single_le_sum (f := fun p ↦ matrixFrobeniusNorm (E p))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ p)).trans hEsum').trans_lt (by norm_num)
  obtain ⟨c, r₀, L, J, Ds, Kmin, hr₀, hL, hJ, hc₀, -, hDs, hKmin, hcell⟩ :=
    qigrowB_shifted_cell_of_background d hd hc hcG (T := 2 * T + 2) (by linarith only [hT]) hCf 0
  refine ⟨B, c, L, Ds, Kmin, hB, hc₀, by omega, hDs, hKmin, ?_⟩
  intro A amp lam₂ hK hlam0 hlam
  let O (p : Fin d) : Set (Vec d × Mat d) := swapNear (swapTol d (A * amp)) (z p) (E p)
  have hO (p : Fin d) : IsOpen (O p) := isOpen_swapNear _ _ _
  let Q : ℝ≥0∞ := shotNoise d lam₂ (swapSet O)
  have hQ0 : 0 < Q := shotNoise_swapSet_pos hlam0 hO
    (fun p ↦ mem_swapNear (swapTol_pos d _) (hz1 p) (hE p)) hzpos hz1 hE hE1
  have hQ1 : Q ≤ 1 := prob_le_one
  have hQt : Q ≠ ∞ := (hQ1.trans_lt ENNReal.one_lt_top).ne
  refine ⟨Q.toReal, ENNReal.toReal_pos hQ0.ne' hQt,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hQ1), ?_⟩
  intro Cmol hmol κ hκ
  obtain ⟨γK, hγK, hγK', hcell⟩ := hcell (A * amp) hK Cmol hmol κ hκ
  refine ⟨min γK γ₁, lt_min hγK hγ₁, (min_le_left _ _).trans hγK', ?_⟩
  intro γ hγ hγle M hM hR hρ n m hdepth hratio
  obtain rfl := hM.1
  set S := qigrowA_count n m L Ds
  set I := qigrowA_prefix n m L Ds S
  have hS : (I.card : ℤ) = S := (qigrowC_active_indices (by omega) hDs hdepth).1
  let s : Set (ℤ → ShellField d) :=
    {ω | Cutoff.LowerTailGood ω ∧ ∀ i ≤ m + qibDs d, QibYBound M ω T n i}
  have hs : MeasurableSet s := qibackB_measurableSet_event M T n _
  have hprob := hback A amp lam₂ hlam M.gamma M hM hR hρ (hγle.trans (min_le_right _ _)) n m
    (by omega) I
  have hA := qigrowC_measurableSet_centralCell M (show n + 2 ≤ m by omega)
    (1 / 4 * Real.exp (c * (A * amp) * Real.sqrt M.gamma * (S : ℝ))) (basisVec 0)
  rw [modelLaw_eq_map_noise M hρ, Measure.map_apply (measurable_noiseSample _ _ _) hA,
    show S.toNat = I.card by omega, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hQt]
  refine (mul_le_mul_left hprob _).trans ((noiseSeq_swap M.gamma A amp lam₂ I hO hs).symm.trans_le
    (measure_mono fun η hη ↦ ?_))
  obtain ⟨⟨hgood, hY⟩, hswap⟩ := hη
  obtain ⟨g, hg0, hgs, hg1, heq⟩ := noiseSample_swap M.gamma A amp hz1 hE hEsum' hf I hswap
  obtain ⟨hgood', hY'⟩ := qibYBound_add_small M hgood I hg0 hgs hg1
  obtain ⟨⟨u, hu, hbdy, hmat⟩, hlow⟩ := hcell M.gamma hγ (hγle.trans (min_le_left _ _)) M hM hR f
    (hfs r₀ hr₀.le) hfw (hfsol r₀ L J hr₀.le hL hJ) n m hdepth hratio _ hgood'
    fun i hi ↦ hY' T n i (zero_le_one.trans hT) (hY i hi)
  change _ ≤ vecNorm (matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n)
    (noiseSample M.gamma A amp η)) (basisVec 0))
  rw [heq, hmat]
  exact hlow u hu hbdy

end QuenchedIntermittency.ShellGrowth
