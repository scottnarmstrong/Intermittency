module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.UpdB.OrderActive.Concentration
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockIndependence
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockMeasurable
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockTail
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ResponseTail
import AnomalousScaling.Ext.Step.Exceptional
import Mathlib.Probability.Independence.Integration

/-! # Sums over the blocks

Step 5f of Section 11 (`sections/12-order.tex:233`), for the blocks with the top scales `l₀ + j P`,
`P ≥ L + 4`: the exponential moments of the sum of `|ΔT_j| + Eᵃ_j + τ_j + m_j`, the Gaussian bound
for the failure of the third condition of the good event, and the exponential moment of the number
of such failures.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open QuenchedIntermittency.OrderActive
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The exponential moments of the sum of the deviations `|ΔT_j| + Eᵃ_j + τ_j + m_j` over the
blocks of `J`. -/
theorem exists_blockSum_exp_moment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (x : Vec d) (l₀ : ℤ) (P : ℕ), L + 4 ≤ P → ∀ (J : Finset ℕ) (t : ℝ), 0 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j ∈ J, (blockDefect M L x (l₀ + j * P) ω +
        blockInner M L x (l₀ + j * P) ω))) ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (C * (t * √γ + t ^ 2 * γ) * J.card)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_blockDefect_psi2Norm_le d hd hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_blockInner_psi2Norm_le d hd hc
  let B := C₁ + C₂
  have hB : 0 < B := add_pos hC₁ hC₂
  refine ⟨6 * (B + B ^ 2), by positivity, fun L ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ L
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ L
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun M γ hM hR hγ x l₀ P hP J t ht ↦ ?_⟩
  have hγ₀ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let X (j : ℕ) (ω : ℤ → ShellField d) :=
    blockDefect M L x (l₀ + j * P) ω + blockInner M L x (l₀ + j * P) ω
  have hX (j : ℕ) : Measurable (X j) :=
    (measurable_blockDefect M L x _).add (measurable_blockInner M L x _)
  have hψ (j : ℕ) : psi2Norm (X j) M.P.toMeasure ≤ ENNReal.ofReal (B * √γ) := by
    refine (psi2Norm_add_le (measurable_blockDefect M L x _).aestronglyMeasurable).trans ?_
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (h₁ M γ hM (hγ.trans (min_le_left _ _)) x _)
      (h₂ M γ hM hR (hγ.trans (min_le_right _ _)) x _)
  have hind : iIndepFun X M.P.toMeasure := (iIndepFun_block M L hP x l₀).comp
    (fun _ (p : Mat d × ℝ × ℝ) ↦ p.2.1 + p.2.2) fun _ ↦ by fun_prop
  refine (lintegral_exp_sum_le_of_psi2Norm hind hX (fun _ ↦ by positivity) hψ J ht).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt hγ₀.le]
  have p₁ : 0 ≤ B * (t ^ 2 * γ) * J.card := by positivity
  have p₂ : 0 ≤ B ^ 2 * (t * √γ) * J.card := by positivity
  linarith only [p₁, p₂]

/-- The third condition of the good event fails with probability at most
`4 exp(-c / (γ (L + 1)))`. -/
theorem exists_blockGood_third_failure_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ → ∀ (x : Vec d) (l : ℤ),
      M.P.toMeasure {ω | ¬(matrixOperatorNorm (activeMatrix M L x l ω) ≤ 1 / 2 ∧
        blockDefect M L x l ω ≤ 1 / 2)} ≤
        ENNReal.ofReal (4 * Real.exp (-c / (γ * (L + 1)))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_blockDefect_psi2Norm_le d hd hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_activeMatrix_psi2Norm_le d
  obtain ⟨K, hK, hs⟩ := exists_sigmaBar_inv_mul_sum_le d hc
  let B := C₁ + C₂ * K
  have hB : 0 < B := by positivity
  refine ⟨(1 / 2) ^ 2 / (4 * B ^ 2), by positivity, fun L ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ L
  obtain ⟨γ₂, hγ₂, hs⟩ := hs L
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun M γ hM hγ x l ↦ ?_⟩
  have hγ₀ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hsq : √γ ≤ √(γ * (L + 1)) := Real.sqrt_le_sqrt
    (le_mul_of_one_le_right hγ₀.le (le_add_of_nonneg_left (Nat.cast_nonneg L)))
  let r : ℤ := l - (L + 4)
  let I := Finset.Ioc r (r + (L : ℤ))
  let a : ℝ := (sigmaBar M r : ℝ)⁻¹
  have ha : 0 < a := inv_pos.2 (Annealed.sigmaBar M r).2
  have hterm (k : ℤ) (hk : k ∈ I) : a * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ K * √γ := by
    have hk' : k ∈ Finset.Ioc r l :=
      Finset.Ioc_subset_Ioc_right (by dsimp only [r]; omega) hk
    have h := hs M γ hM (hγ.trans (min_le_right _ _)) l {k} (fun _ ↦ 1)
      (Finset.singleton_subset_iff.2 hk') fun _ _ ↦ zero_le_one
    simpa only [Finset.sum_singleton, mul_one] using h
  have hsum : √(∑ k ∈ I, (a * (3 : ℝ) ^ (γ * (k : ℝ))) ^ 2) ≤ K * √(γ * (L + 1)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine (Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (by positivity) (hterm k hk) 2).trans ?_
    rw [Finset.sum_const, Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul,
      mul_pow, mul_pow, Real.sq_sqrt hγ₀.le, Real.sq_sqrt (by positivity)]
    have : 0 ≤ K ^ 2 * γ := by positivity
    linarith only [this]
  have hT : psi2Norm (fun ω ↦ matrixOperatorNorm (activeMatrix M L x l ω)) M.P.toMeasure ≤
      ENNReal.ofReal (B * √(γ * (L + 1))) := by
    have e (ω : ℤ → ShellField d) : activeMatrix M L x l ω =
        ∑ k ∈ I, a • oneShellStationary x (ω k) := Finset.smul_sum
    simp only [e]
    refine (h₂ M γ cstar hM I (fun _ ↦ a) x).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul_of_nonneg_left hsum hC₂.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (Real.sqrt_nonneg _)
  have hD : psi2Norm (blockDefect M L x l) M.P.toMeasure ≤
      ENNReal.ofReal (B * √(γ * (L + 1))) := by
    refine (h₁ M γ hM (hγ.trans (min_le_left _ _)) x l).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) hsq (Real.sqrt_nonneg _) hB.le
  have hTm : Measurable fun ω ↦ matrixOperatorNorm (activeMatrix M L x l ω) :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (measurable_activeMatrix M L x l)
  refine (Step.step_exceptional_measure_of_fresh_factors hTm.norm.aemeasurable
    (measurable_blockDefect M L x l).norm.aemeasurable hB hγ₀ hL one_half_pos hT hD
    fun ω hω ↦ ?_).trans_eq (by rw [neg_div])
  rcases not_and_or.1 hω with h | h
  · exact .inl ((not_le.1 h).trans_le (le_abs_self _))
  · exact .inr ((not_le.1 h).trans_le (le_abs_self _))

/-- The number of independent events of probability at most `p` has the exponential moments of a
Poisson variable. -/
theorem lintegral_exp_card_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E] {X : ℕ → Ω → E}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {B : Set E} (hB : MeasurableSet B)
    [DecidablePred (· ∈ B)] {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ j, μ {ω | X j ω ∈ B} ≤ ENNReal.ofReal p) (J : Finset ℕ) (s : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (J.filter fun j ↦ X j ω ∈ B).card)) ∂μ ≤
      ENNReal.ofReal (Real.exp (Real.exp s * p * J.card)) := by
  let g (y : E) : ℝ≥0∞ := if y ∈ B then ENNReal.ofReal (Real.exp s) else 1
  have hg : Measurable g := Measurable.ite hB measurable_const measurable_const
  have hprod (ω : Ω) : ENNReal.ofReal (Real.exp (s * (J.filter fun j ↦ X j ω ∈ B).card)) =
      ∏ j ∈ J, g (X j ω) := by
    rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le, ← Finset.prod_const,
      Finset.prod_filter]
  have hone (j : ℕ) : ∫⁻ ω, g (X j ω) ∂μ ≤ ENNReal.ofReal (Real.exp (Real.exp s * p)) := by
    have hS : MeasurableSet {ω | X j ω ∈ B} := hX j hB
    calc _ ≤ ∫⁻ ω, 1 + {ω | X j ω ∈ B}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp s)) ω ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : X j ω ∈ B
          · simp [g, hω]
          · simp [g, hω]
      _ = 1 + ENNReal.ofReal (Real.exp s) * μ {ω | X j ω ∈ B} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const hS]
      _ ≤ 1 + ENNReal.ofReal (Real.exp s) * ENNReal.ofReal p :=
          add_le_add_right (mul_le_mul_right (h j) _) _
      _ = ENNReal.ofReal (1 + Real.exp s * p) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          rw [add_comm]
          exact Real.add_one_le_exp _)
  simp only [hprod]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun J _ (hind.comp (fun _ ↦ g) fun _ ↦ hg)
    fun j ↦ hg.comp (hX j)).trans_le ?_
  refine (Finset.prod_le_prod fun j _ ↦ hone j).trans_eq ?_
  rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]

open scoped Classical in
/-- The exponential moments of the number of blocks where the third condition of the good event
fails. -/
theorem exists_third_failure_count_moment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ),
      IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (x : Vec d) (l₀ : ℤ) (P : ℕ), L + 4 ≤ P → ∀ (J : Finset ℕ) (s : ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (J.filter fun j : ℕ ↦
        ¬(matrixOperatorNorm (activeMatrix M L x (l₀ + j * P) ω) ≤ 1 / 2 ∧
          blockDefect M L x (l₀ + j * P) ω ≤ 1 / 2)).card)) ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (Real.exp s * (4 * Real.exp (-c / (γ * (L + 1)))) * J.card)) := by
  obtain ⟨c, hc₀, h⟩ := exists_blockGood_third_failure_le d hd hc
  refine ⟨c, hc₀, fun L ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, h⟩ := h L
  refine ⟨γ₀, hγ₀, fun M γ hM hγ x l₀ P hP J s ↦ ?_⟩
  let B : Set (Mat d × ℝ × ℝ) := {p | ¬(matrixOperatorNorm p.1 ≤ 1 / 2 ∧ p.2.1 ≤ 1 / 2)}
  have hB : MeasurableSet B := ((measurableSet_le
    (ShellField.continuous_matrixOperatorNorm.measurable.comp measurable_fst)
    measurable_const).inter (measurableSet_le (measurable_fst.comp measurable_snd)
      measurable_const)).compl
  exact lintegral_exp_card_le (fun j ↦ (measurable_activeMatrix M L x _).prodMk
      ((measurable_blockDefect M L x _).prodMk (measurable_blockInner M L x _)))
    (iIndepFun_block M L hP x l₀) hB (by positivity) (fun j ↦ h M γ hM hγ x _) J s

end QuenchedIntermittency.OrderBlock
