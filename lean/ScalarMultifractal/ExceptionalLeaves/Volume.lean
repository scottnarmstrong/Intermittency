module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Zero.Dissipation.ProdClose
import IntermittentField.Frozen.Defs.cubeError
import ScalarMultifractal.BrownianTree.Block
import ScalarMultifractal.ExceptionalLeaves.ErrorCount
import ScalarMultifractal.ExceptionalLeaves.Interior
import ScalarMultifractal.ExceptionalLeaves.Leaf
import ScalarMultifractal.ExceptionalLeaves.Pigeonhole
import ScalarMultifractal.ExceptionalLeaves.Shifts
import ScalarMultifractal.WeightedRecursion.Parameters

/-! # The expected volume of the exceptional leaves (Lemma 5.6)

Source: `sections/05-dimension.tex:228-264`. For `γ ≤ γ₁` the failures of each of the four conditions
are bounded by `(1/2) e^{-2ΛK}`, and `E v ≤ (8 + 1 + 8 + 8) (1/2) e^{-2ΛK} ≤ 16 e^{-2ΛK}`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim IntermittentField
open ScalarMultifractal.Dimension.Local ScalarMultifractal.WeightedRecursion
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ}

/-- Lemma 5.5 for the window `3^l v + □_{l+2}`. -/
private theorem exists_window_block (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) {q Λ p : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hΛ : 1 ≤ Λ) (hp : 0 < p) :
    ∃ γ' : ℝ, 0 < γ' ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ' → ∀ Mdep : ℕ, Mdep = ⌊Λ / (γ * Real.log 3)⌋₊ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ l : ℤ,
      molecularRatio M.nu γ cstar (l + 2 - Mdep) ≤ 1 / blockLength κ γ → ∀ v : Fin d → ℤ,
      M.P.toMeasure {ω | 2 * d * Real.exp (-decayExponent d Λ q) <
        cellAvg (cellIndex d (l - Mdep) l) fun y ↦ Matrix.trace (windowEnergyTensor M
          (latticePt l v) (l + 2) (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) ω) ^ q}
        ≤ ENNReal.ofReal (p / 4) := by
  have : NeZero d := ⟨by lia⟩
  obtain ⟨γ', hγ', H⟩ := BrownianTree.block_trace_moment_general d hd cstar hcstar κ hκ q hq.1 hq.2
    Λ hΛ p hp
  refine ⟨γ', hγ', ?_⟩
  intro γ hγ hle Mdep hMdep M hM hR l hmol v
  have H' := H γ hγ hle M hM hR (l + 2)
  rw [← hMdep] at H'
  have h := (H' hmol (latticePt l v)).2
  have hn : l - Mdep ≤ l := sub_le_self l (Int.natCast_nonneg Mdep)
  have henv (ω : ℤ → ShellField d) :
      ShellField.translateSequence (latticePt l v) ω = envPull 1 (latticePt l v) ω :=
    funext fun k ↦ ShellField.ext fun z ↦ by
      rw [SecondOrder.so_envPull_one_apply, ShellField.translateSequence_apply,
        ShellField.translate_apply]
  have hy (y : cellIndex d (l - Mdep) l) (ω : ℤ → ShellField d) :
      energyTensor M (l + 2) (cube (latticePt (l - Mdep) y.1) (l - Mdep))
        (envPull 1 (latticePt l v) ω) = windowEnergyTensor M (latticePt l v) (l + 2)
          (cube (latticePt l v + latticePt (l - Mdep) y.1) (l - Mdep)) ω := by
    refine (windowEnergyTensor_add M _ _ _ _ ?_ ω).symm
    have h := (cube_cellPartition hn (0 : Vec d)).2.1 y.1 y.2
    rw [zero_add] at h
    exact h.trans (TwoLevel.chainA_cube_subset 0 (by lia))
  rw [add_sub_cancel_right] at h
  simp only [henv, hy] at h
  exact h

/-- `2^{K-2} p^{⌈R⌉} ≤ 2^K p^{R'}` for `R' ≤ R` and `p ≤ 1`. -/
private theorem two_pow_mul_pow_le {p R R' : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (h : R' ≤ R) (K : ℕ) :
    2 ^ (K - 2) * p ^ ⌈R⌉₊ ≤ 2 ^ K * p ^ R' := by
  rw [← Real.rpow_natCast p]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.sub_le K 2))
    (Real.rpow_le_rpow_of_exponent_ge hp hp1 (h.trans (Nat.le_ceil R))) (by positivity) (by positivity)

/-- `(K - 2)/4 ≥ K/5` for `K ≥ 10`. -/
private theorem rate_le {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 10 ≤ K) :
    δ * K / 5 ≤ δ * ((K - 2 : ℕ) : ℝ) / 4 := by
  have hK' : (10 : ℝ) ≤ K := Nat.ofNat_le_cast.2 hK
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  nlinarith only [hδ, hK']

open Classical in
/-- Condition (i): the fraction of the leaves with many failures for many shifts. -/
private theorem interior_many_le [NeZero d] (n0 : ℤ) (z : Fin d → ℤ) {b Mdep K : ℕ} {δ a : ℝ}
    (hK : 10 ≤ K) (hδ : 0 < δ)
    (h1 : 2 ^ 1 * (2 * d * ((3 : ℝ) ^ Mdep)⁻¹) ^ (δ * (1 : ℕ) / 5) ≤ (1 : ℝ) / 2)
    (ha : 2 ^ K * (2 * d * ((3 : ℝ) ^ Mdep)⁻¹) ^ (δ * K / 5) ≤ a) :
    (cellAvg (cellIndex d (-(n0 + K * (Mdep + b + 2 : ℕ))) (-n0)) fun y ↦
      if ((Mdep + b + 2 : ℕ) : ℝ) < 8 * ((Finset.range (Mdep + b + 2)).filter fun ι ↦
        δ * ((K - 2 : ℕ) : ℝ) / 4 < ((Finset.Icc 1 (K - 2)).filter fun j ↦
          ¬ IsInterior n0 z b (Mdep + b + 2) ι j (cellOf (innerScale n0 b (Mdep + b + 2) ι j)
            (latticePt (-n0) z + latticePt (-(n0 + K * (Mdep + b + 2 : ℕ))) y))).card).card
      then (1 : ℝ) else 0) ≤ 8 * a := by
  have hS := finite_cellIndex d (-(n0 + K * (Mdep + b + 2 : ℕ))) (-n0)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hE (ι : ℕ) (hι : ι < Mdep + b + 2) :
      (cellAvg (cellIndex d (-(n0 + K * (Mdep + b + 2 : ℕ))) (-n0)) fun y ↦
        if δ * ((K - 2 : ℕ) : ℝ) / 4 < ((Finset.Icc 1 (K - 2)).filter fun j ↦
          ¬ IsInterior n0 z b (Mdep + b + 2) ι j (cellOf (innerScale n0 b (Mdep + b + 2) ι j)
            (latticePt (-n0) z + latticePt (-(n0 + K * (Mdep + b + 2 : ℕ))) y))).card
        then (1 : ℝ) else 0) ≤ a := ?_
  · exact cellAvg_many_le hS (Nat.succ_pos _) _ hE
  refine (dpair_cellAvg_mono hS fun y ↦ ?_).trans ((interior_failures_le n0 z hι (by omega)
    ⌈δ * ((K - 2 : ℕ) : ℝ) / 4⌉₊).trans ?_)
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (Nat.ceil_le.2 h1.le) h2
    · exact zero_le_one
    · exact le_rfl
  · have hp0 : 0 < 2 * (d : ℝ) * ((3 : ℝ) ^ Mdep)⁻¹ := by positivity
    have hp1 : 2 * (d : ℝ) * ((3 : ℝ) ^ Mdep)⁻¹ ≤ 1 := by
      by_contra! h
      have h2 := Real.one_le_rpow h.le (show 0 ≤ δ * ((1 : ℕ) : ℝ) / 5 by positivity)
      linarith only [h1, h2]
    rw [zpow_neg, zpow_natCast]
    exact (two_pow_mul_pow_le hp0 hp1 (rate_le hδ hK) K).trans ha

open Classical in
/-- Condition (ii): the threshold of the count of the scales with a large error. -/
private theorem errors_many_le (M : ABKModel d) {ε₂ δ C a : ℝ} {b m K : ℕ} (hK : 10 ≤ K)
    (hm : 0 < m) (hδ : 0 < δ) (n0 : ℤ) (x : Vec d)
    (h : M.P.toMeasure {ω | (b + 2) * (δ / (40 * (b + 10)) *
        (((-n0 : ℤ) : ℝ) - ((-(n0 + K * m) + 1 : ℤ) : ℝ) + 1)) <
      ((Finset.Icc (-(n0 + K * m) + 1 - 2) (-n0 - 2 - b)).filter fun l : ℤ ↦
        ∃ r ∈ Finset.Icc (l + 2) (l + 2 + b), ∃ m'' ≥ r,
          ε₂ < cubeError M m'' (latticePt l (cellOf l x)) r (1 / 32) ω).card} ≤
      ENNReal.ofReal ((b + 2) * (2 * Real.exp (-(δ / (40 * (b + 10)) *
        (((-n0 : ℤ) : ℝ) - ((-(n0 + K * m) + 1 : ℤ) : ℝ) + 1)) / C))))
    (ha : 2 * ((b : ℝ) + 10) * Real.exp (-(δ / (40 * (b + 10)) * (K * m) / C)) ≤ a) :
    M.P.toMeasure {ω | (m : ℝ) * (δ * ((K - 2 : ℕ) : ℝ) / 4) / 8 ≤
      ((Finset.Icc (-(n0 + K * m) + 1 - 2) (-n0 - 2 - b)).filter fun l ↦
        ¬ HasSmallErrors M ε₂ b l (cellOf l x) ω).card} ≤ ENNReal.ofReal a := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hK' : (10 : ℝ) ≤ K := Nat.ofNat_le_cast.2 hK
  have hb : (0 : ℝ) < 40 * ((b : ℝ) + 10) := by positivity
  have hlen : (((-n0 : ℤ) : ℝ) - ((-(n0 + K * m) + 1 : ℤ) : ℝ) + 1) = K * m := by
    push_cast
    ring
  rw [hlen] at h
  refine (measure_mono fun ω hω ↦ ?_).trans (h.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ ha)))
  · rw [Set.mem_ofPred_eq] at hω ⊢
    have hiff (l : ℤ) : (∃ r ∈ Finset.Icc (l + 2) (l + 2 + b), ∃ m'' ≥ r,
        ε₂ < cubeError M m'' (latticePt l (cellOf l x)) r (1 / 32) ω) ↔
        ¬ HasSmallErrors M ε₂ b l (cellOf l x) ω := by
      simp only [HasSmallErrors, not_forall, not_le, exists_prop, ge_iff_le]
    simp only [hiff]
    refine lt_of_lt_of_le ?_ hω
    have h1 : ((b : ℝ) + 2) * (δ / (40 * (b + 10)) * (K * m)) < δ / 40 * (K * m) := by
      rw [← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      rw [mul_div_assoc', div_lt_div_iff₀ hb (by norm_num)]
      linarith only [hδ]
    refine h1.trans_le ?_
    have h2 := mul_le_mul_of_nonneg_left (show (K : ℝ) / 40 ≤ ((K : ℝ) - 2) / 32 by
      linarith only [hK']) (mul_nonneg hδ.le hm0.le)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    linarith only [h2]
  · rw [neg_div, mul_left_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only) (Real.exp_pos _).le

/-- `2^k` times a real bound in `ℝ≥0∞`. -/
private theorem two_pow_mul_ofReal (k : ℕ) (t : ℝ) :
    (2 : ℝ≥0∞) ^ k * ENNReal.ofReal t = ENNReal.ofReal (2 ^ k * t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- From a bound for the event `⌈R⌉ ≤ X` to the event `R < X`. -/
private theorem measure_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ} {R : ℝ}
    {B : ℝ≥0∞} (h : μ {ω | ⌈R⌉₊ ≤ X ω} ≤ B) : μ {ω | R < X ω} ≤ B :=
  (measure_mono fun ω hω ↦ Nat.ceil_le.2 (le_of_lt (show R < X ω from hω))).trans h

/-- Condition (iii): the arithmetic. -/
private theorem shell_arith {c g δ : ℝ} (hc : 0 < c) (hg : 0 < g) (hδ : 0 < δ) {K : ℕ}
    (hK : 10 ≤ K) (hd : 0 < d) :
    2 ^ (K - 2) * Real.exp (-(c / d ^ 3 * (⌈δ * ((K - 2 : ℕ) : ℝ) / 4⌉₊ * g))) ≤
      2 ^ K * Real.exp (-(c * δ * K * g / (5 * d ^ 3))) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.sub_le K 2)) (Real.exp_le_exp.2
    (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((rate_le hδ hK).trans
    (Nat.le_ceil _)) hg.le) (show 0 ≤ c / (d : ℝ) ^ 3 by positivity)
  refine le_of_eq_of_le ?_ h
  field_simp

/-- The scales of the windows lie above `-N + M`. -/
private theorem scale_le {n0 : ℤ} {b Mdep ι j K : ℕ} (hι : ι < Mdep + b + 2) (hj : j + 2 ≤ K) :
    2 - (n0 + K * (Mdep + b + 2 : ℕ)) ≤ innerScale n0 b (Mdep + b + 2) ι j + 2 - Mdep := by
  have h := mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hj) (Int.natCast_nonneg (Mdep + b + 2))
  simp only [innerScale, outerScale]
  push_cast at h ⊢
  lia

open Classical in
/-- The expectation of the fraction of the exceptional leaves from the bounds for one leaf. -/
private theorem lintegral_cellAvg_ite_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set (Fin d → ℤ)} (hS : S.Finite) {G : S → Ω → Prop}
    (hG : ∀ y, NullMeasurableSet {ω | G y ω} μ) {f : S → ℝ} {a A : ℝ} (hA : cellAvg S f ≤ A) (hf : ∀ y, 0 ≤ f y)
    (ha : 0 ≤ a) (h : ∀ y, μ {ω | ¬ G y ω} ≤ ENNReal.ofReal (f y + a)) :
    AEMeasurable (fun ω ↦ cellAvg S fun y ↦ if G y ω then (0 : ℝ) else 1) μ ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ if G y ω then (0 : ℝ) else 1) ∂μ ≤
        ENNReal.ofReal (A + a) := by
  have hind (y : S) : (fun ω ↦ if G y ω then (0 : ℝ) else 1) = {ω | G y ω}ᶜ.indicator 1 := by
    funext ω
    by_cases h : G y ω <;> simp [Set.indicator, h]
  have hint (y : S) : Integrable (fun ω ↦ if G y ω then (0 : ℝ) else 1) μ := by
    rw [hind]
    exact (integrable_const 1).indicator₀ (hG y).compl
  refine ⟨gndesc_aemeasurable_cellAvg hS fun y ↦ (hint y).aemeasurable, ?_⟩
  rw [dpair_lintegral_cellAvg hS _ hint fun y ω ↦ ite_nonneg le_rfl zero_le_one]
  refine ENNReal.ofReal_le_ofReal ((dpair_cellAvg_mono hS (g := fun y ↦ f y + a) fun y ↦ ?_).trans
    ((gndesc_cellAvg_add hS f (fun _ ↦ a)).le.trans (add_le_add hA (IntermittentField.zdiss_cellAvg_const_le hS ha))))
  rw [hind, integral_indicator₀ (hG y).compl]
  simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (hf y) ha) (h y)

open Classical in
/-- **Lemma 5.6 (expected volume of the exceptional leaves).** For all parameters `q`, `ε`, `Λ`, `b`,
`ε₂` there is `γ₁ > 0` such that for `γ ≤ γ₁`, every law, every cell `I₀` of scale `-n₀ ≤ 0`, every
`K ≥ 10` and `ϱ_{2-N}(ν) ≤ 1/h`, `N = n₀ + K M_b`, the fraction `v` of the leaves of `I₀` which are not
good is measurable and `E v ≤ 16 e^{-2ΛK}`. -/
theorem exceptional_volume_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ Λ : ℝ, 1 ≤ Λ → ∀ (b : ℕ) (ε₂ : ℝ),
      0 < ε₂ → ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 → ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M →
      let Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      ∀ (n0 : ℤ) (z : Fin d → ℤ), 0 ≤ n0 → ∀ K : ℕ, 10 ≤ K →
      let N : ℤ := n0 + K * (Mdep + b + 2 : ℕ)
      molecularRatio M.nu γ cstar (2 - N) ≤ 1 / blockLength κ γ →
      let v : (ℤ → ShellField d) → ℝ := fun ω ↦ cellAvg (cellIndex d (-N) (-n0)) fun y ↦
        if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep n0 z K (latticePt (-n0) z + latticePt (-N) y) ω
          then 0 else 1
      AEMeasurable v M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (v ω) ∂M.P.toMeasure ≤ ENNReal.ofReal (16 * Real.exp (-(2 * Λ * K))) := by
  intro q hq ε hε Λ hΛ b ε₂ hε₂
  have : NeZero d := ⟨by omega⟩
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hpt : 0 < testProbability ε Λ := Real.exp_pos _
  have hpt1 : testProbability ε Λ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by
    have := hε.1
    positivity))
  obtain ⟨Ccnt, γa, hCcnt, hγa, Herr⟩ := exists_errorCount_tail d hd hcstar.1 hε₂
  obtain ⟨c, hc, Hsh⟩ := exists_shell_failures d
  obtain ⟨γb, Creg, C₄, J, hγb, Hbot⟩ := exists_bottom_failures d hd hcstar.1 hpt
  obtain ⟨γc, hγc, Hblock⟩ := exists_window_block d hd hcstar hκ hq hΛ hpt
  obtain ⟨γ1, hγ1, hle1, -, -, Hγ⟩ := exists_gamma_threshold (d := d) (by omega) hq.1 hε.1 hΛ b
    (lt_min hγa (lt_min hγb hγc)) 0 (zero_lt_one.trans_le hCcnt) hc Creg C₄ J
  refine ⟨γ1, hγ1, ?_⟩
  intro γ hγ hle M hM hR Mdep n0 z hn0 K hK N hmol v
  obtain ⟨hγa, hγb, hγc⟩ : γ ≤ γa ∧ γ ≤ γb ∧ γ ≤ γc := by
    simpa only [le_min_iff] using hle.trans hle1
  obtain ⟨-, -, -, hint, hϑ, hcnt, hshell, hJ, hdepth, harith⟩ := Hγ γ ⟨hγ, hle⟩
  change ∀ K : ℕ, 1 ≤ K → 2 ^ K * (2 * d * ((3 : ℝ) ^ Mdep)⁻¹) ^ (ε / 10 * K / 5) ≤ _ at hint
  have hδ0 : 0 < ε / 10 := by have := hε.1; positivity
  have ha0 : 0 ≤ 1 / 2 * Real.exp (-(2 * Λ * K)) := by positivity
  have hK1 : 1 ≤ K := by omega
  have hexp : 1 / 2 * Real.exp (-(2 * Λ * ((1 : ℕ) : ℝ))) ≤ 1 / 2 :=
    mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hi := interior_many_le n0 z (b := b) hK hδ0 ((hint 1 le_rfl).trans hexp) (hint K hK1)
  have hii (x : Vec d) := errors_many_le M (ε₂ := ε₂) (b := b) (m := Mdep + b + 2) hK (by omega) hδ0
    n0 x (Herr γ M hM hR hγa b x (-(n0 + K * (Mdep + b + 2 : ℕ)) + 1) (-n0) (by
      have : (0 : ℤ) < K * (Mdep + b + 2 : ℕ) := by positivity
      omega) (ε / 10 / (40 * (b + 10))) ⟨hϑ, (div_le_one (by positivity)).2 (by
        linarith only [hε.2, b.cast_nonneg (α := ℝ)])⟩) (hcnt K hK1)
  have hiii (x : Vec d) (ι : ℕ) := measure_lt_le (((Hsh γ cstar M hM n0 b (Mdep + b + 2) ι K hn0
    (by omega) x ⌈ε / 10 * ((K - 2 : ℕ) : ℝ) / 4⌉₊).trans_eq (two_pow_mul_ofReal _ _)).trans
      (ENNReal.ofReal_le_ofReal ((shell_arith hc (Real.rpow_pos_of_pos hγ _) hδ0 hK
        (by omega)).trans (hshell K hK1))))
  have hiv (x : Vec d) (ι : ℕ) (hι : ι < Mdep + b + 2) := measure_lt_le ((Hbot γ M hM hR hγb q hq Λ
    Mdep hJ hdepth harith n0 b ι K (by omega) (fun j hj l hl v ↦ Hblock γ hγ hγc Mdep rfl M hM hR l
      ((Corollaries.LLN.molecularRatio_anti hγ hcstar.1 (hl ▸ scale_le hι
        (Nat.add_le_of_le_sub (by omega) (Finset.mem_Icc.1 hj).2))).trans hmol) v) x
          ⌈ε / 10 * ((K - 2 : ℕ) : ℝ) / 4⌉₊).trans ((by
      rw [← ENNReal.ofReal_pow hpt.le, two_pow_mul_ofReal]
      refine ENNReal.ofReal_le_ofReal ((two_pow_mul_pow_le hpt hpt1 le_rfl K).trans ?_)
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      exact two_pow_mul_testProbability_le hε.1 (by linarith only [hΛ]) hK) :
        _ ≤ ENNReal.ofReal (1 / 2 * Real.exp (-(2 * Λ * K)))))
  have hG (y : cellIndex d (-N) (-n0)) := nullMeasurableSet_isGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep
    hn0 z K (latticePt (-n0) z + latticePt (-N) y)
  have hleaf (y : cellIndex d (-N) (-n0)) := measure_not_isGoodLeaf_le M (z := z) ha0 (by omega)
    hδ0.le (latticePt (-n0) z + latticePt (-N) y) (hii _) (fun ι _ ↦ hiii _ ι) (hiv _)
  obtain ⟨h1, h2⟩ := lintegral_cellAvg_ite_le (finite_cellIndex d (-N) (-n0)) hG hi
    (fun y ↦ ite_nonneg zero_le_one le_rfl) (mul_nonneg (by norm_num) ha0) hleaf
  exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal
    (by linarith only [Real.exp_pos (-(2 * Λ * K))]))⟩

end ScalarMultifractal.ExceptionalLeaves
