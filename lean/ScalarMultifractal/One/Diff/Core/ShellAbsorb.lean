module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.One.Blocks.Tests
public import ScalarMultifractal.One.Diff.Core.ClaimB
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Projections.ShellWeights
import ScalarMultifractal.One.Blocks.Pattern
import ScalarMultifractal.One.Diff.Core.ShellSizes
import ScalarMultifractal.One.Diff.Core.StepConstants

/-! # Test 2 and the derivatives of Claim B

Source: `sections/14b-one.tex:481`, `:485`, `:487`. The shells above the scale of the windows of a block are
bounded by the variables `Ψ^loc` and `Ψ^coarse` of the scale `r_j + 2`. So a block which fails Test 2 is counted by
the events of (B3) and (B4), and the events `Y^{(2),loc}` and `Y^{(2),far}` of the source are not needed. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField ScalarMultifractal.One.Blocks
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- One shell of a sum `Ψ`. -/
private theorem countZeta_le_of_psiPart_le {γ v : ℝ} (hγ : 0 < γ) (hv : 0 ≤ v) {T : Finset ℤ} {w : Vec d} {S : Set ℤ}
    {k m : ℤ} (hm : m ∈ S) {ω : ℤ → ShellField d} (h : psiPart γ T w S k ω ≤ ENNReal.ofReal v) :
    countZeta γ T ω w k m ≤ ENNReal.ofReal (Real.sqrt (v / γ) * (3 : ℝ) ^ (1 / 256 * |(k : ℝ) - m|)) := by
  set e : ℝ := 1 / 256 * |(k : ℝ) - m| with he
  have h1 : ENNReal.ofReal (γ * (3 : ℝ) ^ (-(2 * e))) * countZeta γ T ω w k m ^ 2 ≤ ENNReal.ofReal v := by
    refine le_trans ?_ h
    rw [psiPart, ENNReal.ofReal_mul hγ.le, mul_assoc]
    refine mul_le_mul_right ((le_of_eq ?_).trans (ENNReal.le_tsum m)) _
    rw [Set.indicator_of_mem hm, he, mul_assoc]
  by_contra! hlt
  have h2 : ENNReal.ofReal v < ENNReal.ofReal (γ * (3 : ℝ) ^ (-(2 * e))) * countZeta γ T ω w k m ^ 2 := by
    refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_mul_right (by simpa using by positivity) ENNReal.ofReal_ne_top
      (ENNReal.pow_lt_pow_left two_ne_zero hlt))
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((3 : ℝ) ^ e), ← Real.rpow_mul three_pos.le,
      mul_mul_mul_comm, mul_div_cancel₀ _ hγ.ne', ← Real.rpow_add three_pos]
    congr 1; push_cast; ring_nf; rw [Real.rpow_zero, mul_one]
  exact absurd h1 (not_le.2 h2)

/-- The discounted sum of the bounds of the shells. -/
private theorem sum_discount_le {γ : ℝ} (hγ : γ ≤ 1 / 8) (s₀ : ℕ) {w : ℤ} (hw : w ≤ 0) :
    ∑ m ∈ Finset.Ioc w 0, (3 : ℝ) ^ (-(1 - γ) * ((m - w : ℤ) : ℝ)) *
      (3 : ℝ) ^ (1 / 256 * |((w + s₀ + 2 : ℤ) : ℝ) - m|) ≤ (3 : ℝ) ^ (s₀ + 2) := by
  set q : ℝ := (3 : ℝ) ^ (-(3 / 4) : ℝ) with hq
  have hq2 : q ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
    norm_num
  have hterm (m : ℤ) (hm : m ∈ Finset.Ioc w 0) : (3 : ℝ) ^ (-(1 - γ) * ((m - w : ℤ) : ℝ)) *
      (3 : ℝ) ^ (1 / 256 * |((w + s₀ + 2 : ℤ) : ℝ) - m|) ≤ (3 : ℝ) ^ (s₀ + 2) * q ^ (m - w).toNat := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - w by have := (Finset.mem_Ioc.1 hm).1; lia)
    have hmr : (m : ℝ) = w + n := by have := congrArg (Int.cast (R := ℝ)) hn; push_cast at this; linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
    have habs : |((w + s₀ + 2 : ℤ) : ℝ) - m| ≤ n + (s₀ + 2) := by
      rw [hmr]; push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [hn, Int.toNat_natCast, hq, ← Real.rpow_natCast ((3 : ℝ) ^ (-(3 / 4) : ℝ)), ← Real.rpow_mul three_pos.le,
      ← Real.rpow_natCast 3, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hγn := mul_le_mul_of_nonneg_right hγ hn0
    push_cast at habs ⊢
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (by positivity) ?_
  have h1 : ∑ m ∈ Finset.Ioc w 0, q ^ (m - w).toNat = ∑ j ∈ Finset.Ico 1 ((0 - w).toNat + 1), q ^ j := by
    refine Finset.sum_nbij' (fun m ↦ (m - w).toNat) (fun j ↦ w + j) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    all_goals intro a ha; simp only [Finset.mem_Ioc, Finset.mem_Ico] at ha ⊢; lia
  rw [h1]
  exact (sum_geometric_le (by positivity) hq2 _).trans (by linarith)

/-- **Test 2 from the derivatives of Claim B.** -/
theorem exists_shellTest_of_psi_le (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) (J s₀ : ℕ)
    (hs : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) {η : ℝ} (hη : 0 < η) :
    ∃ v₀ γ₀ : ℝ, 0 < v₀ ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (G : BlockGrid), s₀ ≤ G.s₁ → ∀ (t : ℕ), ∀ j ∈ G.blocks t, ∀ (x ρ : Vec d) (ω : ℤ → ShellField d),
      psiLoc γ G t (G.test j + 2) x ω ≤ ENNReal.ofReal v₀ →
      psiCoarse γ G t (G.test j + 2) x ω ≤ ENNReal.ofReal v₀ →
      ShellTest M η J s₀ (G.test j) (cellCentre (G.test j) x) ρ ω := by
  obtain ⟨_, γ₁, -, hγ₁, H⟩ := Root.sigmaBar_root_bounds d hcstar
  have hc0 : 0 < Real.sqrt cstar := Real.sqrt_pos.2 hcstar
  set K : ℝ := 4 * (Real.sqrt cstar)⁻¹ * (3 : ℝ) ^ (s₀ + 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨(η / K) ^ 2, min γ₁ (1 / 8), by positivity, lt_min hγ₁ (by norm_num),
    fun γ M hM hγ G hsG t j hj x ρ ω h1 h2 i hi ↦ ?_⟩
  obtain rfl : M.gamma = γ := hM.1
  have hγ0 := M.shellPrefix.gamma_pos
  set w := G.test j - s₀ with hw
  set W := cube (windowCentre s₀ (G.test j) (cellCentre (G.test j) x) ρ i) w
  have hjt := G.test_le_top hj
  have hjb := G.buf_le_test hj
  have htop : G.top t ≤ 0 := by
    have : (0 : ℤ) ≤ t * G.M * G.H := by positivity
    rw [BlockGrid.top]; lia
  have hs1 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
  have hsH : (s₀ : ℤ) ≤ G.s₁ * G.H := by
    exact_mod_cast hsG.trans (Nat.le_mul_of_pos_right _ (by simp [BlockGrid.H]))
  have hk : G.test j + 2 ∈ G.scales j := Set.mem_Icc.2 ⟨le_rfl, by lia⟩
  have hW : W ⊆ cube (pathCentre (G.marks t) (G.test j + 2) (cellCentre (G.buf t) x)) (G.test j + 2) := by
    rw [pathCentre_marks G hj hk]
    exact (subset_closure.trans (closure_window_subset hs (G.test j) _ ρ hi)).trans
      (TwoLevel.chainA_cube_subset _ (by lia))
  -- every shell above the window
  have hshell (m : ℤ) (hm : m ∈ Finset.Ioc w 0) : exprojShellSize M.gamma W m ω ≤
      2 * (Real.sqrt ((η / K) ^ 2 / M.gamma) * (3 : ℝ) ^ (1 / 256 * |((w + s₀ + 2 : ℤ) : ℝ) - m|)) := by
    refine exprojShellSize_le_of_countShellSup_le (by positivity) ((countShellSup_mono hW _).trans ?_)
    rw [show w + s₀ + 2 = G.test j + 2 by rw [hw]; ring]
    have hm1 := (Finset.mem_Ioc.1 hm).1
    rcases le_or_gt m (G.top t) with hmt | hmt
    · exact countZeta_le_of_psiPart_le hγ0 (by positivity) (Set.mem_Icc.2 ⟨by lia, hmt⟩) h1
    · exact countZeta_le_of_psiPart_le hγ0 (by positivity) (Set.mem_Ioi.2 hmt) h2
  have hdom := cube_isDomain (windowCentre s₀ (G.test j) (cellCentre (G.test j) x) ρ i) w
  refine (exproj_skewSize_discount_le (Annealed.sigmaBar M w).2 M.gamma (by lia) hdom.1.measurableSet hdom.2.1
    (compare_cube_domain _ w).1.convex ω).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA := (H M hM.2.1 (hγ.trans (min_le_left _ _)) w w le_rfl).1
  have hsum : ∑ m ∈ Finset.Ioc w 0, (3 : ℝ) ^ (-(1 - M.gamma) * ((m - w : ℤ) : ℝ)) * exprojShellSize M.gamma W m ω ≤
      2 * Real.sqrt ((η / K) ^ 2 / M.gamma) * (3 : ℝ) ^ (s₀ + 2) := by
    refine (Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hshell m hm) (by positivity)).trans ?_
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (sum_discount_le (hγ.trans (min_le_right _ _)) s₀ (show w ≤ 0 by lia)) (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  refine (mul_le_mul hA hsum (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity)
    (exproj_shellSize_nonneg _ _ _ _)) (by positivity)).trans (le_of_eq ?_)
  have hγs : Real.sqrt M.gamma ≠ 0 := (Real.sqrt_pos.2 hγ0).ne'
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  calc _ = K * (η / K) * (Real.sqrt M.gamma / Real.sqrt M.gamma) := by rw [hK]; ring
    _ = η := by rw [div_self hγs, mul_one, mul_div_cancel₀ _ hK0.ne']

end ScalarMultifractal.One.Diff.Core
