module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.blockLength
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.first_scales
import AnomalousScaling.Fresh.Inner.Structure
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Induction.Step
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First scales at orders one through two

*The multifractal structure*, `sections/06-pressure.tex:47`. Jensen gives the lower bound, and the
order-two first-scales estimate bounds the low-order moments above.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Pressure

/-- Lyapunov's inequality for the Haar representation of the structure function. -/
theorem structureFunction_le_rpow_of_order_le {d : ℕ} (M : ABKModel d)
    (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l)
    {e e' : Vec d} (he : vecNorm e = 1) (he' : vecNorm e' = 1)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    structureFunction M n e e' p l ≤ structureFunction M n e e' q l ^ (p / q) := by
  classical
  let : NeZero d := neZero_of_model M
  let ι := cellIndex d n (l - 2)
  let : Fintype ι := (finite_cellIndex d n (l - 2)).fintype
  let : Nonempty ι := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (l - 2)⟩⟩
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let P := PMF.uniformOfFintype ι
  let μ := M.P.toMeasure.prod P.toMeasure
  let f : (ℤ → ShellField d) × ι → ℝ := fun w ↦ vecNorm
    (matVecMul (matTranspose (cellMatrix M.nu_pos hl (z := 0) (z' := w.2)
      (by rw [sub_zero]; exact w.2.2) w.1)) e')
  have hf0 (w) : 0 ≤ f w := vecNorm_nonneg _
  have hf : Measurable f := by
    refine measurable_from_prod_countable_left fun y ↦
      Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm.measurable.comp ?_
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable fun ω ↦ ∑ k, cellMatrix M.nu_pos hl (z := 0) (z' := y)
      (by rw [sub_zero]; exact y.2) ω k i * e' k
    exact Finset.measurable_fun_sum _ fun k _ ↦
      (measurable_cellMatrix M.nu_pos hl _ k i).mul_const _
  have hmoment (t : ℝ) (ht : 0 < t) :
      (∫⁻ w, ‖f w‖ₑ ^ t ∂μ) = structureFunction M n e e' t l := by
    rw [structureFunction_eq_cellAvg_of_pos M hR hl he he' ht]
    dsimp only [μ]
    rw [lintegral_prod _ (hf.enorm.pow_const _).aemeasurable]
    apply lintegral_congr
    intro ω
    rw [lintegral_fintype]
    simp only [P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
      div_eq_mul_inv]
    rw [← Finset.sum_mul, ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _),
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos (α := ι)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    have h : ‖f (ω, y)‖ₑ = ENNReal.ofReal (f (ω, y)) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf0 _)]
    rw [h]
    exact ENNReal.ofReal_rpow_of_nonneg (hf0 (ω, y)) ht.le
  have hLp (t : ℝ) (ht : 0 < t) :
      eLpNorm f (ENNReal.ofReal t) μ = structureFunction M n e e' t l ^ (1 / t) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr ht).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal ht.le, hmoment t ht]
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := μ) (ENNReal.ofReal_le_ofReal hpq)
  rw [hLp p hp, hLp q (hp.trans_le hpq)] at h
  have hr := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / p * p = 1 by field_simp, ENNReal.rpow_one,
    show 1 / q * p = p / q by ring] at hr

/-- The initial logarithm and the comparison of any two scales in the first
`J₀` blocks for orders in `[1,2]`. -/
theorem pressure_first_scales (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ,
    ∀ e e' : Vec d, vecNorm e = 1 → vecNorm e' = 1 →
      let x (g : ℕ) := structureFunction M n e e' p (n + 2 + g)
      (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
        0 < (x g).toReal ∧ |Real.log (x g).toReal| ≤ C * p * Real.sqrt γ) ∧
      ∀ g g' : ℕ, g ≤ g' → (g' : ℤ) ≤ J₀ * blockLength κ γ →
        |Real.log ((x g').toReal / (x g).toReal)| ≤ 2 * C * p * Real.sqrt γ := by
  obtain ⟨J₁, hstart⟩ := first_scales d hd cstar hcstar κ hκ
  let J := max J₀ J₁
  let j := 2 * J + 2
  obtain ⟨K, c, hK, hc, -, htwo⟩ := hstart J j (j + J + 1) (le_max_right _ _) le_rfl rfl
  obtain ⟨γ₂, hγ₂, hγ₂', htwo⟩ := htwo c hc le_rfl
  obtain ⟨hmean, γβ, B, hγβ, -, hB, hinner⟩ := inner_smallest_scale d hd cstar hcstar
  obtain ⟨δ, hδ, hδ', hblock⟩ := Range.exists_block_length_threshold hκ.1 1
    (a := 1) zero_lt_one 2 (c' := min 1 (c ^ 2 / 4)) (by positivity)
  let γ₀ := min (min δ γ₂) (min γβ ((8 * B)⁻¹ ^ 2))
  let C := 2 * B + K + (J₀ : ℝ)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have h8 : 0 < (8 * B)⁻¹ := by positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hB, hK, Nat.cast_nonneg (α := ℝ) J₀]
  refine ⟨C, γ₀, hC, lt_min (lt_min hδ hγ₂) (lt_min hγβ (sq_pos_of_pos h8)),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδ'), ?_⟩
  intro γ hγ hγ₀ p hp hp₂ M hM hR n e e' he he' x
  let h := (blockLength κ γ).toNat
  have hblock0 : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hhZ : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hblock0
  have hhR : (h : ℝ) = (blockLength κ γ : ℝ) := by exact_mod_cast hhZ
  obtain ⟨hh₁, hhsmall⟩ := hblock γ hγ
    (hγ₀.trans ((min_le_left _ _).trans (min_le_left _ _))) h hhZ
  rw [Real.rpow_one, Real.rpow_two] at hhsmall
  have hγh : γ * h ≤ Real.sqrt γ := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hγ.le, mul_pow, pow_two γ, mul_assoc]
    exact mul_le_of_le_one_right hγ.le (hhsmall.trans (min_le_left _ _))
  have hγh' : γ * h ≤ c ^ 2 / 4 :=
    ((mul_le_mul_of_nonneg_left (le_self_pow₀ hh₁ (by decide : 2 ≠ 0)) hγ.le).trans hhsmall).trans
      (min_le_right _ _)
  have htwoRange : (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    rw [← hhR, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    apply le_of_sq_le_sq _ hc.le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hγh']
  have hγ₂le := hγ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγmax := hγ₂le.trans hγ₂'
  have hγβle := hγ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβsmall : B * Real.sqrt γ ≤ 1 / 8 := by
    have H : Real.sqrt γ ≤ (8 * B)⁻¹ := by
      apply le_of_sq_le_sq _ h8.le
      rw [Real.sq_sqrt hγ.le]
      exact hγ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      _ ≤ B * (8 * B)⁻¹ := mul_le_mul_of_nonneg_left H hB0.le
      _ = _ := by field_simp [hB0.ne']
  have hγpow : (2 : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div,
      le_div_iff₀ (Real.sqrt_pos.mpr hγ)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hγ.le]
    linarith only [hγmax]
  obtain ⟨⟨hβ, hQ⟩, hinner'⟩ := hinner γ hγ hγβle M hM hR
  let Z (g : ℕ) := structureFunction M n e e' 2 (n + 2 + g)
  obtain ⟨hbasepos, hbasefin, hbase⟩ := (hinner' n e e' he he').2 2 le_rfl hγpow
  have hlog₃ : Real.log 3 ≤ 2 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hA₂ : growthExponent d 2 = 1 := by
    have hd' : 0 < (d : ℝ) + 2 := by positivity
    unfold growthExponent
    field_simp
    ring
  have hmoment (g : ℕ) (hg : (g : ℤ) ≤ J₀ * blockLength κ γ) :
      0 < (x g).toReal ∧ |Real.log (x g).toReal| ≤ C * p * Real.sqrt γ := by
    let l := n + 2 + (g : ℤ)
    have hl : n + 2 ≤ l := le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hg' : (g : ℤ) ≤ (j + J + 1 : ℕ) * blockLength κ γ := by
      apply hg.trans (mul_le_mul_of_nonneg_right _ hblock0)
      have hJ : J₀ ≤ J := le_max_left _ _
      exact_mod_cast (show J₀ ≤ j + J + 1 by omega)
    obtain ⟨hZpos, hZfin, hZlog⟩ := htwo γ 2 ⟨hγ, hγ₂le, le_rfl, htwoRange⟩ M hM hR n e e'
      he he' g hg'
    have hZpos' : 0 < (Z g).toReal := ENNReal.toReal_pos hZpos.ne' hZfin.ne
    have hcomp := structureFunction_le_rpow_of_order_le M hR hl he he' (zero_lt_one.trans_le hp) hp₂
    change x g ≤ (Z g) ^ (p / 2) at hcomp
    have hZpow : (Z g) ^ (p / 2) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hZfin.ne
    have hfin : x g < ⊤ := hcomp.trans_lt hZpow
    have hβ' : |betaAt M l| ≤ B * Real.sqrt γ := hβ _
    have hβpos : 0 < 1 + betaAt M l := by linarith only [(abs_le.mp hβ').1, hβsmall]
    let : NeZero d := neZero_of_model M
    have hlo := (Fresh.inner_power_of_mean_le_ae M l hp he' (hQ l).1
      (hmean M l M.nu M.nu_pos).2 hβpos.le).trans
        (Fresh.inner_power_le_structureFunction_of_one_le M hR hl he he' hp)
    have hpow : 0 < (1 + betaAt M l) ^ p := Real.rpow_pos_of_pos hβpos p
    have hx : 0 < (x g).toReal :=
      ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hpow).trans_le hlo).ne' hfin.ne
    have hlogLo := Real.log_le_log hpow (show (1 + betaAt M l) ^ p ≤ (x g).toReal by
      simpa only [ENNReal.toReal_ofReal hpow.le] using ENNReal.toReal_mono hfin.ne hlo)
    rw [Real.log_rpow hβpos] at hlogLo
    have hlogβ := (Proof.residue_log_mean hβsmall hβ').2
    have hlogHi := Real.log_le_log hx (show (x g).toReal ≤ (Z g).toReal ^ (p / 2) by
      rw [ENNReal.toReal_rpow]; exact ENNReal.toReal_mono hZpow.ne hcomp)
    rw [Real.log_rpow hZpos'] at hlogHi
    have hZabs : Real.log (Z g).toReal ≤
        (2 * B + 2 * K + 2 * (J₀ : ℝ)) * Real.sqrt γ := by
      have hgR : (g : ℝ) ≤ (J₀ : ℝ) * h := by rw [hhR]; exact_mod_cast hg
      rw [hA₂, one_mul,
        Real.log_div hZpos'.ne' (ENNReal.toReal_pos hbasepos.ne' hbasefin.ne).ne'] at hZlog
      have hτ := ((tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ M.nu M.nu_pos).2.1 (n + 2) g).2
      have hτ' : tau M.nu γ cstar (n + 2) g ≤ 2 * (J₀ : ℝ) * Real.sqrt γ := calc
        _ ≤ Real.log 3 * γ * g := hτ
        _ ≤ 2 * γ * ((J₀ : ℝ) * h) := mul_le_mul
          (mul_le_mul_of_nonneg_right hlog₃ hγ.le) hgR (Nat.cast_nonneg g) (by positivity)
        _ = 2 * (J₀ : ℝ) * (γ * h) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hγh (by positivity)
      linarith only [(abs_le.mp hZlog).2, (abs_le.mp hbase).2, hτ']
    refine ⟨hx, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hL := mul_le_mul_of_nonneg_left (abs_le.mp hlogβ).1 (zero_le_one.trans hp)
      dsimp [C]
      nlinarith only [hlogLo, hL,
        mul_nonneg (show 0 ≤ K + (J₀ : ℝ) by positivity)
          (show 0 ≤ p * Real.sqrt γ by positivity)]
    · have hU := mul_le_mul_of_nonneg_left hZabs (by positivity : 0 ≤ p / 2)
      dsimp [C]
      nlinarith only [hlogHi, hU, show 0 ≤ B * (p * Real.sqrt γ) by positivity]
  refine ⟨hmoment, fun g g' hgg' hg' ↦ ?_⟩
  have hggZ : (g : ℤ) ≤ (g' : ℤ) := by exact_mod_cast hgg'
  obtain ⟨hgPos, hgLog⟩ := hmoment g (hggZ.trans hg')
  obtain ⟨hg'Pos, hg'Log⟩ := hmoment g' hg'
  rw [Real.log_div hg'Pos.ne' hgPos.ne']
  exact (abs_sub _ _).trans ((add_le_add hg'Log hgLog).trans_eq (by ring))

end AnomalousScaling.Pressure
