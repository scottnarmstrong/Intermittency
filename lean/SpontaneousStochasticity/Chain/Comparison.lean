module

public import SpontaneousStochasticity.Chain.Levels
import SpontaneousStochasticity.Chain.ShellContainment
import SpontaneousStochasticity.Localexit.ComparisonTail
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The joint comparison event has probability at least (exp(-N)) -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MeasureTheory
open Algsuperdiff.Section3
open SpontaneousStochasticity.CoarseObservables SpontaneousStochasticity.Localexit
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem chain_geometric_summable :
    Summable (fun l : ℕ => (3 : ℝ) ^ (-(l : ℝ) / 8)) := by
  let q := (3 : ℝ) ^ (-(1 / 8 : ℝ))
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have he (l : ℕ) : (3 : ℝ) ^ (-(l : ℝ) / 8) = q ^ l := by
    rw [show -(l : ℝ) / 8 = -(1 / 8 : ℝ) * l by ring, Real.rpow_mul_natCast (by norm_num)]
  simp_rw [he]
  exact summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hq

private theorem chain_comparison_of_all_levels (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (Creg a a₀ eps : ℝ) (ha : 0 < a) (he : 0 < eps)
    (hbudget : a * (∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8)) ≤ a₀)
    (e : Vec d) (heunit : euclideanNorm e = 1) {N : ℕ} (hN : 0 < N) :
    chainLevelZeroGood hP nu Creg a eps e N ∩
      (⋂ l : ℕ, chainLargeShellGood gamma a eps e N (l + 1)) ⊆
        ⋂ j ∈ Finset.range N, localexitComparisonEvent hP nu Creg a₀ (chainCenter e j) eps := by
  intro w hw
  refine Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ?_
  have hzero := hw.1 j hj
  have hj' := Finset.mem_range.mp hj
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact hzero (Or.inl hc)
  let θ := a * eps * (Real.sqrt gamma)⁻¹
  have hlevel (l : ℕ) : localexitShellSize (chainCenter e j) (w (l : ℤ)) ≤
      θ * (3 : ℝ) ^ (-(l : ℝ) / 8) := by
    cases l with
    | zero =>
      rw [Nat.cast_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
      exact not_lt.mp fun h => hzero (Or.inr h)
    | succ k =>
      obtain ⟨i, hi, hsub⟩ := (chainCover d e heunit N (k + 1) hN (by omega)).2 j hj'
      have hi' : i ∈ Finset.range (⌈(N : ℝ) / (4 * (3 : ℝ) ^ (k + 1))⌉₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hh := (Set.mem_iInter.mp hw.2 k) i hi'
      have hbad : chainShellSize ((k + 1 : ℕ) : ℤ)
          (chainCoverCenter e ((3 : ℝ) ^ (k + 1)) i) (w ((k + 1 : ℕ) : ℤ)) ≤
          θ * (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 8) := not_lt.mp hh
      have hsub' : openCube (chainCenter e j) ((3 : ℝ) ^ (0 : ℤ)) ⊆
          openCube (chainCoverCenter e ((3 : ℝ) ^ (k + 1)) i) ((3 : ℝ) ^ ((k + 1 : ℕ) : ℤ)) := by
        simpa only [zpow_zero, zpow_natCast] using hsub
      exact ((chainShellSize_le_of_cube_subset hsub' _).trans_eq
        (rfl : chainShellSize ((k + 1 : ℕ) : ℤ) _ _ = _)).trans hbad
  change localexitShellSum (chainCenter e j) w ≤ _
  rw [localexitShellSum]
  refine (ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal (hlevel l)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp only [θ]; positivity)
      (chain_geometric_summable.mul_left θ), tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (a * (∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8))) * (eps * (Real.sqrt gamma)⁻¹) := by
      dsimp only [θ]
      ring
    _ ≤ _ := by
      rw [mul_assoc a₀]
      exact mul_le_mul_of_nonneg_right hbudget (by positivity)

private theorem chain_product_exponential {ω₀ : ℝ} {ω : ℕ → ℝ} (hω : Summable ω)
    (hωp : ∀ l, 0 ≤ ω l) (hbudget : 4 * ω₀ + 16 * (∑' l, ω l) ≤ 1) (N n : ℕ) :
    ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤ ENNReal.ofReal (Real.exp (-4 * ω₀ * N)) *
      ∏ l ∈ Finset.range n, ENNReal.ofReal (Real.exp (-16 * ω l * N)) := by
  have hprod (s : Finset ℕ) :
      (∏ l ∈ s, ENNReal.ofReal (Real.exp (-16 * ω l * N))) =
        ENNReal.ofReal (Real.exp (∑ l ∈ s, -16 * ω l * N)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, Real.exp_zero, ENNReal.ofReal_one]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hprod, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hsum := hω.sum_le_tsum (Finset.range n) (fun l _ => hωp l)
  have hle : 4 * ω₀ + 16 * ∑ l ∈ Finset.range n, ω l ≤ 1 :=
    (by linarith only [hsum] : 4 * ω₀ + 16 * ∑ l ∈ Finset.range n, ω l ≤
      4 * ω₀ + 16 * (∑' l, ω l)).trans hbudget
  simp_rw [mul_assoc (-16 : ℝ), mul_comm (ω _) (N : ℝ), ← mul_assoc (-16 : ℝ),
    ← Finset.mul_sum]
  nlinarith only [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) N)]

/-- A common chain of comparison events costs at most (exp(-N)). The
regularity constant is fixed before the accuracy and the smallness threshold,
and the smallness threshold precedes viscosity, direction, and chain length. -/
theorem chainComparison (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg : ℝ, 0 < Creg ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ eps ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 32 ∧
          ∀ {gamma : ℝ}, 0 < gamma → gamma ≤ g →
            ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
              (nu : {v : ℝ // 0 < v}) (e : Vec d), euclideanNorm e = 1 →
                ∀ N : ℕ, ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤
                  P.toMeasure (⋂ j ∈ Finset.range N,
                    localexitComparisonEvent hP nu Creg a₀ (chainCenter e j) eps) := by
  obtain ⟨g₀, c, C, Creg, hg₀, hc, hC, hCreg, htail⟩ :=
    localexitLowShellEvent_tail d cstar hcstar
  refine ⟨Creg, hCreg, fun a₀ ha₀ eps he => ?_⟩
  obtain ⟨a, ha, haSum, g₁, hg₁, hg32, hb⟩ := chainBudget d hd c C a₀ eps hc hC ha₀ he
  refine ⟨min g₀ g₁, lt_min hg₀ hg₁, (min_le_right _ _).trans hg32, ?_⟩
  intro gamma hp hg P hP nu e heunit N
  by_cases hN : N = 0
  · subst N
    simp
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  obtain ⟨hfloor, ht, hzero, hlarge, hsum, hbudget⟩ :=
    hb gamma hp (hg.trans (min_le_right _ _))
  have h32 : gamma ≤ 1 / 32 := (hg.trans (min_le_right _ _)).trans hg32
  have hdR : (1 : ℝ) ≤ Real.sqrt d := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd'
  let ω₀ := chainLevelZeroFailure gamma c a eps
  let E₀ := chainLevelZeroGood hP nu Creg a eps e N
  have h₀ : ENNReal.ofReal (Real.exp (-4 * ω₀ * N)) ≤ P.toMeasure E₀ := by
    refine chain_avoidance_measure P.toMeasure _ ?_ (16 * Real.sqrt d) ω₀
      (by linarith only [hdR]) (by unfold ω₀ chainLevelZeroFailure; positivity)
      (hzero.trans_eq ?_) ?_ (chainLevelZeroBad_indep hP nu Creg a eps e heunit) N
    · intro i
      exact Cutoff.lowerShellLocalSigma_le_borel _ _ _
        (measurableSet_chainLevelZeroBad_local hP nu Creg a eps e i)
    · congr 1
      ring
    · intro i
      exact (chainLevelZeroBad_bound hP nu Creg a eps e i hp ht).trans (add_le_add_left
        (htail hP (hg.trans (min_le_left _ _)) nu (chainCenter e i) eps hfloor he.2) _)
  let ω := fun l : ℕ => chainLargeShellFailure gamma a eps (l + 1)
  let E := fun l : ℕ => chainLargeShellGood gamma a eps e N (l + 1)
  have h₁ (l : ℕ) : ENNReal.ofReal (Real.exp (-16 * ω l * N)) ≤ P.toMeasure (E l) := by
    let j := l + 1
    let n := ⌈(N : ℝ) / (4 * (3 : ℝ) ^ j)⌉₊ + 1
    have hj : 1 ≤ j := by omega
    have hn : n ≤ 4 * N := (chainCover d e heunit N j hN' hj).1
    have hω : 0 ≤ ω l := (Real.exp_pos _).le
    have hsm : ω l ≤ 1 / (4 * (2 * (4 * Real.sqrt d))) :=
      (hlarge j hj).trans (one_div_le_one_div_of_le (by positivity) (by linarith only [hdR]))
    have hbound := chain_avoidance_measure P.toMeasure (chainLargeShellBad gamma a eps e j)
      (fun i => Cutoff.lowerShellLocalSigma_le_borel _ _ _
        (measurableSet_chainLargeShellBad_local a eps e j i)) (4 * Real.sqrt d) (ω l)
      (by linarith only [hdR]) hω hsm (chainLargeShellBad_bound hP nu a eps e hj · ⟨hp, h32⟩ ht)
        (chainLargeShellBad_indep hP nu a eps e heunit j) n
    refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans hbound
    have hn' : (n : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_left hn' hω]
  refine le_trans ?_ (measure_mono
    (chain_comparison_of_all_levels hP nu Creg a a₀ eps ha he.1 haSum e heunit hN'))
  rw [chain_levels_measure]
  apply le_iInf
  intro n
  exact (chain_product_exponential hsum (fun _ => (Real.exp_pos _).le) hbudget N n).trans
    (mul_le_mul' h₀ (Finset.prod_le_prod fun l _ => h₁ l))

end SpontaneousStochasticity.Chain
