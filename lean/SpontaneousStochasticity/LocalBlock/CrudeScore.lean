module

public import SpontaneousStochasticity.LocalBlock.ScoreAverage
public import SpontaneousStochasticity.LocalBlock.CellNeighbors
public import SpontaneousStochasticity.Blocks.Fields
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization
import SpontaneousStochasticity.LocalBlock.FinePartition
import SpontaneousStochasticity.LocalBlock.GaugeComparison
import SpontaneousStochasticity.LocalBlock.NeighborCounts
import all SpontaneousStochasticity.Blocks.DerivativeMoments
import Algsuperdiff.Assumptions.ShellField.Basic
import Algsuperdiff.Section3.Cutoff.Limit

/-! # The common crude bound for the top pairing score -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Interfaces.Blocksetup Pairing
open scoped ENNReal Matrix.Norms.Elementwise

/-- The arithmetic average of all fine pairing scores participating in
the centered top cube. This choice is independent of the witness. -/
noncomputable def localBlock_crudeCenters (d : ℕ) (m h : ℤ) : Finset (Vec d) :=
  (localBlock_fineNeighbors m h (0 : Vec d)).image
    (fun l => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ))

private theorem localBlock_crudeFineWindow_subset {d : ℕ} (m h : ℤ) (hh : 1 ≤ h)
    {y : Vec d} (hy : y ∈ localBlock_crudeCenters d m h) :
    openCube y ((3 : ℝ) ^ (m + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (m + h + 1)) := by
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
  have ha : 0 < (3 : ℝ) ^ m := by positivity
  have hsize : (3 : ℝ) ^ m * 2 ≤ (3 : ℝ) ^ (m + h) := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (2 : ℝ) ≤ 3).trans
      (by simpa only [zpow_one] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hh)) ha.le
  have hs := localBlock_fineParent_subset ha hsize ((localBlock_mem_fineNeighbors m h 0 l).mp hl)
  simpa only [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm (3 : ℝ)] using hs

private theorem localBlock_upperIncrement_contDiff {d : ℕ} (m h : ℤ) (ω : ShellSequence d) :
    ContDiff ℝ 2 (finiteShellIncrement ω m (m + h)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j

/-- The crude localization of lines 458–462 using a single upper maximum.
The deterministic factor (A) depends only on dimension and the fine
average retains its full-carrier lower-shell version. -/
theorem localBlock_crudeScore_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m h : ℤ) (_hh : 1 ≤ h)
      (ω : OmegaReg d γ),
      let β := Creg * Real.sqrt γ
      let s := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      3 / 5 * s ≤ st → st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s →
      ∀ X : ℝ,
      (∀ y, openCube y ((3 : ℝ) ^ (m + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (m + h + 1)) →
        Blocks.blockDerivativeSize (m + 1) y (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ 2 * X) →
      localPairingRandomScore hP Creg (m + h) ν 0 ω.1 ≤
        ENNReal.ofReal (A * (3 + C * X) ^ 2 *
          localBlock_scoreAverage hP Creg m ν (localBlock_crudeCenters d m h) ω.1) := by
  obtain ⟨C, hC, hcrude⟩ := localBlock_crudeLocalization d
  obtain ⟨Cψ, hCψ, hbump⟩ := localBlock_finePartition d hd
  let A := (7 : ℝ) ^ d * Cψ * (5 / 3)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨2 * C, A, by positivity, hA, ?_⟩
  intro γ cstar P hP hγ ν Creg m h hh ω β s st hβ₀ hβ₁ hβγ hscale hst hupper X hX
  let a := (3 : ℝ) ^ m
  let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
  let U (y : Vec d) := openCube y ((3 : ℝ) ^ (m + 1))
  let H : CoeffField d := finiteShellIncrement ω.1 m (m + h)
  let B := 3 + 2 * C * X
  have hH : ContDiff ℝ 2 H := localBlock_upperIncrement_contDiff m h ω.1
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hst' : 0 < st := (effectiveDiffusivity P hP (m + h) ν).2
  have hzero : U 0 ⊆ V := by
    intro x hx
    apply Set.mem_pi.2
    intro i hi
    have hc := Set.mem_pi.1 hx i hi
    have hside := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show m + 1 ≤ m + h + 1 by omega)
    change 0 - (3 : ℝ) ^ (m + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + 1) / 2 at hc
    change 0 - (3 : ℝ) ^ (m + h + 1) / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ (m + h + 1) / 2
    exact ⟨by linarith only [hc.1, hside], by linarith only [hc.2, hside]⟩
  have hX₀ : 0 ≤ X := by
    have hh := (Blocks.blockDerivativeSize_nonneg (m + 1) 0 _).trans (hX 0 hzero)
    linarith only [hh]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨ψ, hψ, _⟩ := hbump m
  obtain ⟨S, hS, hloc⟩ := hcrude hP hγ ν Creg m h hh 0 ω Cψ ψ hψ hβ₀ hβ₁ hβγ hscale hupper B hB
  have hidx : S = localBlock_fineNeighbors m h (0 : Vec d) := by
    ext l
    exact (hS l).trans (localBlock_mem_fineNeighbors m h 0 l).symm
  let y (l : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
  let T := localBlock_crudeCenters d m h
  have hT : T = S.image y := by unfold T localBlock_crudeCenters; rw [hidx]
  have hy : Function.Injective y := by
    intro l l' hll
    funext i
    have he := congrFun hll i
    change (3 : ℝ) ^ (m - 1) * (l i : ℝ) = (3 : ℝ) ^ (m - 1) * (l' i : ℝ) at he
    exact_mod_cast mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)) he
  have hloc' := hloc fun l hl => by
    have hlt : y l ∈ T := hT.symm ▸ Finset.mem_image_of_mem y hl
    have hG := localBlock_forcingGauge_le_derivativeSize H hH m (m + 1) (by omega) (y l) hs
    have hN : s⁻¹ • H = Blocks.normalizedUpperBlock P hP ν m h 0 ω.1 := by
      unfold Blocks.normalizedUpperBlock H s
      rw [add_zero]
      rfl
    rw [hN] at hG
    have hG' := hG.trans (ENNReal.ofReal_le_ofReal (hX (y l) (localBlock_crudeFineWindow_subset m h hh hlt)))
    have hh' : (3 + ENNReal.ofReal C * forcingHolderGauge m s (U (y l)) H).toReal ≤ B := by
      have hL : (3 : ℝ≥0∞) + ENNReal.ofReal C * forcingHolderGauge m s (U (y l)) H ≤
          ENNReal.ofReal B := by
        calc
          _ ≤ (3 : ℝ≥0∞) + ENNReal.ofReal C * ENNReal.ofReal (2 * X) :=
            add_le_add le_rfl (mul_le_mul_right hG' _)
          _ = ENNReal.ofReal (3 + C * (2 * X)) := by
            rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul hC.le]
            norm_num
          _ = _ := congrArg ENNReal.ofReal (by dsimp only [B]; ring)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hB)
    change _ ∧ (3 + ENNReal.ofReal C * forcingHolderGauge m s (U (y l)) (-H)).toReal ≤ B
    exact ⟨hh', by rw [localBlock_forcingGauge_neg]; exact hh'⟩
  refine hloc'.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [max_eq_left hCψ.le]
  let R := (volume (openCube (0 : Vec d) a)).toReal /
    (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (m + h)))).toReal
  let f (z : Vec d) := (localPairingRandomScore hP Creg m ν z ω.1).toReal
  let Y := localBlock_scoreAverage hP Creg m ν T ω.1
  have hsum : ∑ l ∈ S, f (y l) = (T.card : ℝ) * Y := by
    dsimp only [Y, localBlock_scoreAverage]
    rw [hT]
    change ∑ l ∈ S, f (y l) = ((S.image y).card : ℝ) *
      (((S.image y).card : ℝ)⁻¹ * ∑ z ∈ S.image y, f z)
    rw [Finset.sum_image (fun _ _ _ _ he => hy he), Finset.card_image_of_injective _ hy]
    by_cases h₀ : S.card = 0
    · simp [Finset.card_eq_zero.mp h₀]
    · have h₀' : (S.card : ℝ) ≠ 0 := by exact_mod_cast h₀
      rw [← mul_assoc, mul_inv_cancel₀ h₀', one_mul]
  have hcard : R * (T.card : ℝ) ≤ (7 : ℝ) ^ d := by
    rw [hT, Finset.card_image_of_injective _ hy, hidx]
    exact localBlock_volume_card_fineNeighbors m h (by omega)
  have hrat : s / st ≤ 5 / 3 := by
    rw [div_le_iff₀ hst']
    linarith only [hst]
  have hY₀ : 0 ≤ Y := by
    change 0 ≤ (T.card : ℝ)⁻¹ * ∑ z ∈ T, f z
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  change R * Cψ * (s / st) * B ^ 2 * (∑ l ∈ S, f (y l)) ≤ A * B ^ 2 * Y
  rw [hsum]
  calc
    _ = (R * (T.card : ℝ) * Cψ * (s / st)) * (B ^ 2 * Y) := by ring
    _ ≤ A * (B ^ 2 * Y) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcard hCψ.le) hrat (by positivity) (by positivity)
    _ = _ := by ring

end SpontaneousStochasticity.LocalBlock
