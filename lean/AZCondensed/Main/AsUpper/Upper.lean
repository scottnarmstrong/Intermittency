module

public import AZCondensed.Main.AsUpper.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
import AZCondensed.Main.AsUpper.Rates
import AZCondensed.Prelim.Haar.SphereLaw
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The almost-sure upper rate of the two sample structures

Adapted from `AnomalousScaling/Proof/Main/AlmostSure.lean`. The exceptional events use the
polynomial thresholds in the paper.
-/

public section

open MeasureTheory Filter Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Topology

namespace AZCondensed.AsUpper

variable {d : ℕ}

noncomputable section

variable (observation_vector_dot : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))

variable (cell_observation_moment_eq : ∀ {d : ℕ} (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
    (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
    observationMoment M n e' none p m z =
      ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m)

section FixedConstants

variable {cstar : ℝ}
variable (c C γ₀ lam : ℝ)
variable (cell_growth : ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
      |Real.log ((structureFunction M n e e' p m).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2)))

variable (hd : 2 ≤ d) (γ : ℝ) (hγ : 0 < γ) (hγ₀ : γ ≤ γ₀)
variable (M : ABKModel d) (hM : IsShellModel M γ cstar) (hI : IsRotationInvariant M)
variable (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : e' ≠ 0)
variable (R₀ : Matrix.orthogonalGroup (Fin d) ℝ)

include observation_vector_dot cell_observation_moment_eq cell_growth hd hγ hγ₀ hM hI he he' in
/-- Corollary 9.4 (summable tails). The sum of exceptional probabilities is bounded by the shifted
reciprocal-square series. -/
theorem tsum_measure_maxSampleStructure_gt_le_of_inputs
    (q : ℝ) (hq : 2 ≤ q) (hqP : q ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)))
    (n : ℤ) (hn : molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ) :
    (∑' k : ℕ, M.P.toMeasure {ω |
      ENNReal.ofReal (((k : ℝ) + 2) ^ 2) * structureFunction M n e e' q (n + 2 + k) <
        maxSampleStructure M n e e' q (n + 2 + k) R₀ ω}) ≤
      (1 + ENNReal.ofReal (kappa d q)⁻¹) * ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) ∧
    (1 + ENNReal.ofReal (kappa d q)⁻¹) * ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) < ⊤ := by
  have hq1 : 1 ≤ q := by linarith
  constructor
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    let m : ℤ := n + 2 + k
    let S := structureFunction M n e e' q m
    let B := ENNReal.ofReal (((k : ℝ) + 2) ^ 2)
    let K := 1 + ENNReal.ofReal (kappa d q)⁻¹
    let Z := maxSampleStructure M n e e' q m R₀
    change M.P.toMeasure {ω | B * S < Z ω} ≤ K * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2)
    have hm : n + 2 ≤ m := by dsimp [m]; omega
    obtain ⟨hS, hStop, _⟩ := cell_growth γ hγ hγ₀ q hq hqP M hM hI n hn e e' he he' m hm
    have hB : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
    obtain ⟨hSample, hR, _, _, _⟩ := sample_rotStructure_expectations_of_inputs
      observation_vector_dot cell_observation_moment_eq hd M γ cstar hM hI n m hm e e' he he' hq1 R₀
    have hZ : Measurable Z := hSample.max hR.ennreal_ofReal
    calc
      M.P.toMeasure {ω | B * S < Z ω} ≤ M.P.toMeasure {ω | B * S ≤ Z ω} :=
        measure_mono fun ω hw ↦
          show B * S ≤ Z ω from le_of_lt (show B * S < Z ω from hw)
      _ ≤ (∫⁻ ω, Z ω ∂M.P.toMeasure) / (B * S) :=
        meas_ge_le_lintegral_div hZ.aemeasurable
          (mul_ne_zero (ENNReal.ofReal_pos.mpr hB).ne' hS.ne')
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hStop.ne)
      _ ≤ K * S / (B * S) := ENNReal.div_le_div
        (lintegral_maxSampleStructure_le_of_inputs observation_vector_dot cell_observation_moment_eq
          hd M γ cstar hM hI n m hm e e' he he' hq1 R₀) le_rfl
      _ = K * ENNReal.ofReal (1 / ((k : ℝ) + 2) ^ 2) := by
        rw [ENNReal.mul_div_mul_right _ _ hS.ne' hStop.ne, ENNReal.ofReal_div_of_pos hB,
          ENNReal.ofReal_one, one_div, div_eq_mul_inv]
  · have hs : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 2) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (summable_nat_add_iff 2).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)
      ENNReal.ofReal_lt_top

include observation_vector_dot cell_observation_moment_eq cell_growth hd hγ hγ₀ hM hI he he' in
/-- Corollary 9.4 (eventual bound). On one full-probability event the polynomial bound is eventual
at every rational exponent in range and at the upper endpoint, simultaneously over admissible
scales. -/
theorem ae_eventually_maxSampleStructure_le_of_inputs :
    let P := c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ))
    ∀ᵐ ω ∂M.P.toMeasure,
      ∀ q ∈ (Set.Icc 2 P ∩ Set.range ((↑) : ℚ → ℝ)) ∪ ({P} ∩ Set.Ici 2 : Set ℝ),
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      ∀ᶠ m : ℤ in atTop,
        maxSampleStructure M n e e' q m R₀ ω ≤
          ENNReal.ofReal (((m : ℝ) - n) ^ 2) * structureFunction M n e e' q m := by
  intro P
  have hcount : ((Set.Icc 2 P ∩ Set.range ((↑) : ℚ → ℝ)) ∪ ({P} ∩ Set.Ici 2 : Set ℝ)).Countable :=
    ((Set.countable_range _).mono Set.inter_subset_right).union
      ((Set.countable_singleton P).mono Set.inter_subset_left)
  refine (ae_ball_iff hcount).mpr fun q hq ↦ ae_all_iff.mpr fun n ↦ ?_
  have hqr : q ∈ Set.Icc 2 P := by
    rcases hq with h | ⟨rfl, hp⟩
    · exact h.1
    · exact ⟨hp, le_rfl⟩
  classical
  by_cases hn : molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ
  · obtain ⟨hs, ht⟩ := tsum_measure_maxSampleStructure_gt_le_of_inputs
      observation_vector_dot cell_observation_moment_eq
      (c := c) (C := C) (γ₀ := γ₀) (lam := lam) (cell_growth := cell_growth)
      (hd := hd) (γ := γ) (hγ := hγ) (hγ₀ := hγ₀) (M := M) (hM := hM) (hI := hI)
      (e := e) (e' := e') (he := he) (he' := he') (R₀ := R₀) q hqr.1 hqr.2 n hn
    filter_upwards [ae_eventually_notMem (hs.trans_lt ht).ne] with ω hω _
    obtain ⟨k, hk⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨n + 2 + k, fun m hm ↦ ?_⟩
    let j := (m - (n + 2)).toNat
    have hj : (j : ℤ) = m - (n + 2) := Int.toNat_of_nonneg (by omega)
    have hkj : k ≤ j := by omega
    have hjm : n + 2 + (j : ℤ) = m := by omega
    have hjr : (j : ℝ) + 2 = (m : ℝ) - n := by
      have h : (j : ℝ) = (m : ℝ) - ((n : ℝ) + 2) := by exact_mod_cast hj
      linarith only [h]
    have hgood := le_of_not_gt (hk j hkj)
    simpa only [Set.mem_ofPred_eq, hjr, hjm] using hgood
  · exact ae_of_all _ fun _ h ↦ False.elim (hn h)

private theorem asUpper_blockLength_pos {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4) :
    0 < (blockLength γ : ℝ) := by
  exact_mod_cast (Int.ceil_pos.2 (mul_pos (by norm_num)
    (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne)) : 0 < blockLength γ)

private theorem asUpper_growth_exp_bound (S S₀ C h γ q A m n : ℝ)
    (hS : 0 < S) (hS₀ : 0 < S₀) (hA : 0 ≤ A) (hC : 0 ≤ C) (hh : 0 < h) (hγ : 0 ≤ γ)
    (hG : |Real.log (S / S₀) - Real.log 3 * A * γ * (m - (n + 2))| ≤
      C * q * Real.sqrt γ + C / h * A * γ * (m - (n + 2))) :
    S ≤ (S₀ * Real.exp (C * q * Real.sqrt γ)) *
      Real.exp (Real.log 3 * (γ * A * (1 + C / (h * Real.log 3))) * (m - n)) := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have heq : Real.log 3 * (γ * A * (1 + C / (h * Real.log 3))) =
      Real.log 3 * A * γ + C / h * A * γ := by field_simp
  have hrate : 0 ≤ Real.log 3 * A * γ + C / h * A * γ := by positivity
  have hg := le_abs_self _ |>.trans hG
  rw [Real.log_div hS.ne' hS₀.ne'] at hg
  rw [← Real.exp_log hS₀, ← Real.exp_add, ← Real.exp_add, heq]
  apply (Real.log_le_iff_le_exp hS).mp
  nlinarith only [hg, hrate]

include observation_vector_dot cell_observation_moment_eq cell_growth hd hγ hγ₀ hM hI he he' in
/-- Corollary 9.4 (countable exponents). The eventual polynomial estimate and the mean cell growth
give the upper rate on the same full-probability event for the countable set of exponents. -/
theorem ae_limsup_maxSampleStructure_le_countable_of_inputs (hC : 1 ≤ C) (hγ₀' : γ₀ ≤ 1 / 4) :
    let P := c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ))
    ∀ᵐ ω ∂M.P.toMeasure,
      ∀ q ∈ (Set.Icc 2 P ∩ Set.range ((↑) : ℚ → ℝ)) ∪ ({P} ∩ Set.Ici 2 : Set ℝ),
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
        limsup (fun m : ℤ ↦ ENNReal.log (maxSampleStructure M n e e' q m R₀ ω) /
            (Real.log 3 * (m - n) : ℝ)) atTop ≤
          ((γ * growthExponent d q * (1 + C / (blockLength γ * Real.log 3)) : ℝ) : EReal) := by
  intro P
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hh := asUpper_blockLength_pos hγ (hγ₀.trans hγ₀')
  filter_upwards [ae_eventually_maxSampleStructure_le_of_inputs
    observation_vector_dot cell_observation_moment_eq
    (c := c) (C := C) (γ₀ := γ₀) (lam := lam) (cell_growth := cell_growth)
    (hd := hd) (γ := γ) (hγ := hγ) (hγ₀ := hγ₀) (M := M) (hM := hM) (hI := hI)
    (e := e) (e' := e') (he := he) (he' := he') (R₀ := R₀)]
    with ω hω q hq n hn
  have hqr : q ∈ Set.Icc 2 P := by
    rcases hq with h | ⟨rfl, hp⟩
    · exact h.1
    · exact ⟨hp, le_rfl⟩
  let S := structureFunction M n e e' q
  have hG (m : ℤ) (hm : n + 2 ≤ m) :=
    cell_growth γ hγ hγ₀ q hqr.1 hqr.2 M hM hI n hn e e' he he' m hm
  obtain ⟨hS₀, hS₀top, _⟩ := hG (n + 2) le_rfl
  have hA : 0 ≤ growthExponent d q := by
    unfold growthExponent
    have := hqr.1
    positivity
  apply asUpper_limsup_le_of_poly_bound _ n hL
    (K := (S (n + 2)).toReal * Real.exp (C * q * Real.sqrt γ))
  filter_upwards [hω q hq n hn, eventually_ge_atTop (n + 2)] with m hZm hm
  obtain ⟨hS, hStop, hb⟩ := hG m hm
  have hb' := asUpper_growth_exp_bound (S m).toReal (S (n + 2)).toReal
    C (blockLength γ) γ q (growthExponent d q) m n (ENNReal.toReal_pos hS.ne' hStop.ne)
    (ENNReal.toReal_pos hS₀.ne' hS₀top.ne) hA (zero_le_one.trans hC) hh hγ.le hb
  refine hZm.trans ?_
  rw [← ENNReal.ofReal_toReal hStop.ne]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  convert mul_le_mul_of_nonneg_left hb' (sq_nonneg ((m : ℝ) - n)) using 1
  ring

include observation_vector_dot cell_observation_moment_eq cell_growth hd hγ hγ₀ hM hI he he' in
/-- Equation (9.18). On the common event the rational bounds extend to all real exponents by
interpolation and right approximation. -/
theorem ae_limsup_maxSampleStructure_le_of_inputs (hC : 1 ≤ C) (hγ₀' : γ₀ ≤ 1 / 4) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
        limsup (fun m : ℤ ↦ ENNReal.log (maxSampleStructure M n e e' p m R₀ ω) /
            (Real.log 3 * (m - n) : ℝ)) atTop ≤
          ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) : EReal) := by
  let P := c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ))
  let a (p : ℝ) := γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3))
  have ha : Continuous a := by
    unfold a growthExponent
    fun_prop
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hh := asUpper_blockLength_pos hγ (hγ₀.trans hγ₀')
  have ha₀ (p : ℝ) (hp : 2 ≤ p) : 0 ≤ a p := by
    unfold a growthExponent
    positivity
  filter_upwards [ae_limsup_maxSampleStructure_le_countable_of_inputs observation_vector_dot
    cell_observation_moment_eq (c := c) (C := C) (γ₀ := γ₀) (lam := lam)
    (cell_growth := cell_growth) (hd := hd) (γ := γ) (hγ := hγ) (hγ₀ := hγ₀)
    (M := M) (hM := hM) (hI := hI) (e := e) (e' := e') (he := he) (he' := he') (R₀ := R₀)
    hC hγ₀'] with ω hω p hp hpP n hn
  change p ≤ P at hpP
  rcases hpP.eq_or_lt with rfl | hpP
  · exact hω P (Or.inr ⟨rfl, hp⟩) n hn
  apply (asUpper_limsup_le_iff_exp _ n hL).mpr
  intro t ht
  change a p < t at ht
  obtain ⟨δ, hδ, hloc⟩ := Metric.continuousAt_iff.mp (ha.continuousAt (x := p))
    (t - a p) (sub_pos.mpr ht)
  obtain ⟨q, hpq, hq⟩ := exists_rat_btwn (show p < min P (p + δ) from lt_min hpP (by linarith))
  have hqP := hq.le.trans (min_le_left _ _)
  have hq₂ := hp.trans hpq.le
  have hqa : a (q : ℝ) < t := by
    have hdist : dist (q : ℝ) p < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpq.le)]
      linarith only [hq.trans_le (min_le_right _ _)]
    have hb := hloc hdist
    rw [Real.dist_eq] at hb
    linarith only [(abs_lt.mp hb).2]
  have hlim := hω q (Or.inl ⟨⟨hq₂, hqP⟩, ⟨q, rfl⟩⟩) n hn
  have hκ : 0 < kappa d p := (kappa_pos_le_one hd (by linarith : 1 ≤ p)).1
  have hcompare := asUpper_limsup_le_of_compare
    (fun m ↦ maxSampleStructure M n e e' p m R₀ ω)
    (fun m ↦ maxSampleStructure M n e e' q m R₀ ω) n
    (K := 2 / kappa d p) (by positivity) hL (ha₀ q hq₂) hlim (by
      filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      rw [ENNReal.ofReal_div_of_pos hκ, ENNReal.ofReal_ofNat]
      obtain ⟨h₁, h₂⟩ := maxSampleStructure_le_of_le_exponent M hd n m hm e e' he' hp hpq.le R₀ ω
      exact h₁.trans h₂)
  exact (asUpper_limsup_le_iff_exp _ n hL).mp hcompare t hqa

end FixedConstants

private theorem asUpper_limsup_mono (X Y : ℤ → ℝ≥0∞) (n : ℤ) {a : ℝ}
    (hXY : ∀ m, X m ≤ Y m)
    (hY : limsup (fun m : ℤ ↦ ENNReal.log (Y m) / (Real.log 3 * (m - n) : ℝ)) atTop ≤ (a : EReal)) :
    limsup (fun m : ℤ ↦ ENNReal.log (X m) / (Real.log 3 * (m - n) : ℝ)) atTop ≤ (a : EReal) := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  apply (asUpper_limsup_le_iff_exp _ n hL).mpr
  intro t ht
  exact ((asUpper_limsup_le_iff_exp _ n hL).mp hY t ht).mono fun m hm ↦ (hXY m).trans hm

include observation_vector_dot cell_observation_moment_eq in
/-- Corollary 9.4. The two sample structures have the almost-sure upper rate with the same constants
as in the uniform cell-growth theorem. -/
theorem _root_.AZCondensed.as_upper_of_inputs
    (fixed_p_growth : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
      |Real.log ((structureFunction M n e e' p m).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2)))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
        |Real.log ((structureFunction M n e e' p m).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - (n + 2))) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
          limsup (fun m : ℤ ↦ ENNReal.log (sampleStructure M n e e' p m ω) /
              (Real.log 3 * (m - n) : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) : EReal)) ∧
      ∀ R₀ : Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
          ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
            limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure M n e e' p m R₀ ω)) /
                (Real.log 3 * (m - n) : ℝ)) atTop ≤
              ((γ * growthExponent d p * (1 + C / (blockLength γ * Real.log 3)) : ℝ) :
                EReal) := by
  obtain ⟨c, hc, hc₁, hC⟩ := fixed_p_growth d hd cstar hcstar
  refine ⟨c, hc, hc₁, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC₁, hγ₀pos, hγ₀max, hg⟩ := hC lam hlam
  refine ⟨C, γ₀, hC₁, hγ₀pos, hγ₀max, hg, ?_⟩
  intro γ hγ hγ₀ M hM hI e e' he he'
  have h (R₀ : Matrix.orthogonalGroup (Fin d) ℝ) :=
    ae_limsup_maxSampleStructure_le_of_inputs observation_vector_dot cell_observation_moment_eq
      (c := c) (C := C) (γ₀ := γ₀) (lam := lam) (cell_growth := hg) (hd := hd)
      (γ := γ) (hγ := hγ) (hγ₀ := hγ₀) (M := M) (hM := hM) (hI := hI)
      (e := e) (e' := e') (he := he) (he' := he') (R₀ := R₀) hC₁ hγ₀max
  refine ⟨?_, fun R₀ ↦ ?_⟩
  · filter_upwards [h 1] with ω hω p hp hpP n hn
    exact asUpper_limsup_mono _ _ n (fun _ ↦ le_max_left _ _) (hω p hp hpP n hn)
  · filter_upwards [h R₀] with ω hω p hp hpP n hn
    exact asUpper_limsup_mono _ _ n (fun _ ↦ le_max_right _ _) (hω p hp hpP n hn)

end
end AZCondensed.AsUpper
