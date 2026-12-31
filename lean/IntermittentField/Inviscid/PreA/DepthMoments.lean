module

public import IntermittentField.Inviscid.PreA.Parameters
public import AnomalousScaling.Frozen.Defs.IsShellModel
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # The common-depth tails and exponential moments of Lemma 7.1 -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace IntermittentField

private theorem lintegral_exp_depth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} (hX : Measurable X) {A a b : ℝ} (hA : 0 ≤ A)
    (htail : ∀ n : ℕ, μ {ω | n ≤ X ω} ≤ ENNReal.ofReal (A * Real.exp (-(b * n)))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω)) ∂μ) ≤
      ENNReal.ofReal A * (1 - ENNReal.ofReal (Real.exp (a - b)))⁻¹ := by
  let f (n : ℕ) := ENNReal.ofReal (Real.exp (a * n))
  have hf : Measurable f := Measurable.of_discrete
  show (∫⁻ ω, f (X ω) ∂μ) ≤ _
  rw [← lintegral_map hf hX, lintegral_countable']
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal A * ENNReal.ofReal (Real.exp (a - b)) ^ n := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [Measure.map_apply hX (measurableSet_singleton n)]
      refine (mul_le_mul_right (a := f n) ((measure_mono ?_).trans (htail n))).trans_eq ?_
      · intro ω hω
        have h : X ω = n := hω
        exact h.ge
      · rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
        dsimp only [f]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hA]
        congr 1
        rw [← mul_assoc, mul_comm (Real.exp (a * n)) A, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private theorem exp_depth_bound_lt_top {A a b : ℝ} (hab : a < b) :
    ENNReal.ofReal A * (1 - ENNReal.ofReal (Real.exp (a - b)))⁻¹ < ⊤ := by
  have he : Real.exp (a - b) < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hab)
  have he' : ENNReal.ofReal (Real.exp (a - b)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 he
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt he'))

/-- Exponential moments of `X_ν` and `X'_ν` and the tail of `X_ν`, for the SS literal depth with any
parameters `C1 ≥ 2`, `kC ≥ 11` and any `C_reg` above the SS tail threshold. The moment and tail constants
are uniform over the positive viscosity and the shell model. -/
theorem ivpre_depthMoments (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) (C1 : ℝ) (hC1 : 2 ≤ C1)
    (kC : ℕ) (hk : 11 ≤ kC) :
    ∃ Ctail : ℝ, 1 ≤ Ctail ∧ ∀ Creg : ℝ, Ctail ≤ Creg →
      ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 32 ∧ Creg * Real.sqrt γA ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
        let α := ivpre_alpha Creg γ
        α ∈ Set.Ico (3 / 4 : ℝ) 1 ∧ ∃ (B : ℝ≥0∞) (C : ℝ), B < ⊤ ∧ 0 < C ∧
          ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (ν : {v : ℝ // 0 < v}),
            let hP := ivbridge_shellLaw M hM hc
            let X := ivpre_X M hP ν C1 α kC
            let X' := ivpre_X' M hP ν C1 kC
            (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (1 - α) * (X ω : ℝ))) ∂M.P.toMeasure) +
              (∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (4 * (d : ℝ) * (X' ω : ℝ))) ∂M.P.toMeasure) ≤ B ∧
            ∀ j : ℕ, M.P.toMeasure {ω | j < X ω} ≤ ENNReal.ofReal (C * Real.exp (-(j : ℝ))) := by
  obtain ⟨Ctail, hCt, hdepth⟩ := literalCutoffDepth_properties d cstar hc kC hk C1 hC1
  refine ⟨Ctail, hCt, fun Creg hCreg ↦ ?_⟩
  obtain ⟨γ0, hg0, hgcap, hsqrt, hreg⟩ := hdepth Creg hCreg
  have hCr : 1 ≤ Creg := hCt.trans hCreg
  have hCr0 : 0 < Creg := zero_lt_one.trans_le hCr
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let t := (8 * Real.log 3)⁻¹
  let γA := min γ0 (min (t ^ 2) (32 * (d : ℝ) * Creg * Real.log 3)⁻¹)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hγA : 0 < γA := lt_min hg0 (lt_min (sq_pos_of_pos ht) (by positivity))
  have hγA0 : γA ≤ γ0 := min_le_left _ _
  refine ⟨γA, hγA, hγA0.trans hgcap,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγA0) hCr0.le).trans hsqrt, ?_⟩
  intro γ hγ hsmall α
  have hγ0 : γ ≤ γ0 := hsmall.trans hγA0
  have hcap : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ0) hCr0.le).trans hsqrt
  have hα : α ∈ Set.Ico (3 / 4 : ℝ) 1 := ivpre_alpha_mem_Ico hCr hγ hcap
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 3 / 4).trans_le hα.1
  let a := 4 * (1 - α) * Real.log 3
  let a' := 4 * (d : ℝ) * Real.log 3
  let b' := (1 / 2 : ℝ) ^ 2 / (Creg * γ)
  let A := Creg * Real.exp (Creg * Creg)
  let A' := Creg * Real.exp (b' * Creg)
  have ha : a < Creg := by
    have hr := Real.sqrt_le_sqrt (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.sqrt_sq ht.le] at hr
    have ht' : 4 * Real.log 3 * t = 1 / 2 := by dsimp only [t]; field_simp; norm_num
    calc
      a = Creg * (4 * Real.log 3 * Real.sqrt γ) := by
        dsimp only [a, α, ivpre_alpha]
        ring
      _ ≤ Creg * (4 * Real.log 3 * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) hCr0.le
      _ < Creg := by rw [ht']; linarith only [hCr0]
  have ha' : a' < b' := by
    have hpos : 0 < 32 * (d : ℝ) * Creg * Real.log 3 := by positivity
    have hle : γ ≤ (32 * (d : ℝ) * Creg * Real.log 3)⁻¹ :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : γ * (32 * (d : ℝ) * Creg * Real.log 3) ≤ 1 :=
      (le_div_iff₀ hpos).1 (by simpa only [one_div] using hle)
    apply (lt_div_iff₀ (mul_pos hCr0 hγ)).2
    have hfold : γ * (32 * (d : ℝ) * Creg * Real.log 3) = 8 * (a' * (Creg * γ)) := by
      dsimp only [a']
      ring
    rw [hfold] at hmul
    nlinarith only [hmul]
  refine ⟨hα, _, A, ENNReal.add_lt_top.2
    ⟨exp_depth_bound_lt_top (A := A) ha, exp_depth_bound_lt_top (A := A') ha'⟩,
    mul_pos hCr0 (Real.exp_pos _), ?_⟩
  intro M hM ν hP X X'
  have hregα := hreg hP hγ0 ν α hα0 le_rfl 0 0
  have hh : (1 / 2 : ℝ) ≤ ivpre_alpha Creg γ := (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans hα.1
  have hregHalf := hreg hP hγ0 ν (1 / 2) (by norm_num) hh 0 0
  have hratio : (1 - α) ^ 2 / (Creg * γ) = Creg := by
    have he : 1 - α = Creg * Real.sqrt γ := by dsimp only [α, ivpre_alpha]; ring
    rw [he, mul_pow, Real.sq_sqrt hγ.le]
    field_simp
  have htail (n : ℕ) : M.P.toMeasure {ω | n ≤ X ω} ≤
      ENNReal.ofReal (A * Real.exp (-(Creg * n))) := by
    refine (hregα.2.2.2.2 n).trans_eq ?_
    have he : -((1 - α) ^ 2 * ((n : ℝ) - Creg)) / (Creg * γ) =
        Creg * Creg + -(Creg * n) := by
      rw [← neg_mul, mul_div_right_comm, neg_div, hratio]
      ring
    rw [he, Real.exp_add, mul_assoc]
  have htail' (n : ℕ) : M.P.toMeasure {ω | n ≤ X' ω} ≤
      ENNReal.ofReal (A' * Real.exp (-(b' * n))) := by
    refine (hregHalf.2.2.2.2 n).trans_eq ?_
    have he : -((1 - (1 / 2 : ℝ)) ^ 2 * ((n : ℝ) - Creg)) / (Creg * γ) =
        b' * Creg + -(b' * n) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← neg_mul, mul_div_right_comm, neg_div]
      dsimp only [b']
      ring
    rw [he, Real.exp_add, mul_assoc]
  have exp_cast (k : ℝ) (n : ℕ) : (3 : ℝ) ^ (k * (n : ℝ)) =
      Real.exp ((k * Real.log 3) * n) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  refine ⟨?_, fun j ↦ ?_⟩
  · simp_rw [exp_cast]
    exact add_le_add (lintegral_exp_depth (ivpre_measurable_X M hP ν C1 α kC)
      (by dsimp only [A]; positivity) htail)
      (lintegral_exp_depth (ivpre_measurable_X' M hP ν C1 kC)
        (by dsimp only [A']; positivity) htail')
  · refine (measure_mono (fun _ hx ↦ Nat.le_of_lt hx)).trans ((htail j).trans ?_)
    apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left _ (by dsimp only [A]; positivity))
    exact Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left (Nat.cast_nonneg _) hCr))

end IntermittentField
