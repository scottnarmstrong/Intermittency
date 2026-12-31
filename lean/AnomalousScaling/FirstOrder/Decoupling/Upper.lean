module

public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Prelim.Shared.ShellSigma
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.FirstOrder.Decoupling.Martingale
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The upper shells

AZ Step 1 of the proof of Theorem `t.decoupling` (`sections/13-first-order.tex:529-541`), for
fixed shells of scales at most `L'`: the matrix `Φ` is then a deterministic function `ψ` of `A`
with the two bounds, and the coarse slope is a function `σ` of the shells in `(L', m]`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg
  abs_entry_le_matrixOperatorNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- `⟨A, B⟩` is the sum of the products of the entries. -/
theorem dec_matInner_eq (A B : Mat d) : matInner A B = ∑ a, ∑ b, A a b * B a b := by
  unfold matInner Matrix.trace
  rw [Finset.sum_comm]
  rfl

/-- `‖e^X‖₂ ≤ A` if `E e^{Y} ≤ A`, `1 ≤ A` and `2X ≤ Y`. -/
private theorem dec_exp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    {A : ℝ} (hA : 1 ≤ A) (hX : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω)) μ)
    (hXY : ∀ ω, 2 * X ω ≤ Y ω) (hY : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂μ ≤ ENNReal.ofReal A) :
    eLpNorm (fun ω ↦ Real.exp (X ω)) 2 μ ≤ ENNReal.ofReal A := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hX, ENNReal.toReal_ofNat]
  have h1 : ∫⁻ ω, ‖Real.exp (X ω)‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal A := by
    refine le_trans (lintegral_mono fun ω ↦ ?_) hY
    rw [Real.enorm_of_nonneg (Real.exp_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith only [hXY ω]))
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le (y := 1 / 2) (z := 1) ?_ (by norm_num)).trans_eq
    (ENNReal.rpow_one _)
  exact ENNReal.one_le_ofReal.2 hA

private theorem dec_holderTriple : ENNReal.HolderTriple 2 4 (4 / 3) := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)), ← h4, ENNReal.div_eq_inv_mul,
    show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]

private theorem dec_four_thirds_le_two : (4 / 3 : ℝ≥0∞) ≤ 2 := by
  refine ENNReal.div_le_of_le_mul ?_
  norm_num

/-- **Step 1** of AZ Theorem `t.decoupling`, for fixed lower shells. Here `R k` bounds
`E |σ - σ^{(k)}|⁴`, and `C₃ √γ`, `A₁` are the constants of Proposition `p.block`(b). -/
theorem dec_upper (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hL'm : L' < m)
    (i : pairIndex d n L' L m) {p γ A₁ C₃ v : ℝ} (hp : 2 ≤ p) (hA₁ : 1 ≤ A₁) (hC₃ : 0 ≤ C₃)
    (hv : 0 ≤ v) {ψ : Mat d → Mat d} (hψc : Continuous ψ)
    (hψb : ∀ A, matrixOperatorNorm (ψ A) ≤ Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) * v)
    (hψl : ∀ A A', matrixOperatorNorm (ψ A - ψ A') ≤ p * Real.exp ((p - 2) *
      (matrixOperatorNorm (A - 1) + matrixOperatorNorm (A - A'))) *
        matrixOperatorNorm (A - A') * v)
    (hPm : AEStronglyMeasurable (laggedFactor M hs i) M.P.toMeasure)
    (hΔm : ∀ k ∈ Finset.Ioc L' m, AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure)
    (hΔ4 : ∀ k ∈ Finset.Ioc L' m,
      eLpNorm (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C₃ * Real.sqrt γ))
    (hexp : ∀ k ∈ Finset.Ioc L' m, ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤ ENNReal.ofReal A₁)
    {σ : (ℤ → ShellField d) → Mat d}
    (hσm : ∀ a b, StronglyMeasurable[shellsSigma d (Set.Ioc L' m)] fun ω ↦ σ ω a b)
    (hσi : ∀ a b, Integrable (fun ω ↦ σ ω a b) M.P.toMeasure)
    {R : ℤ → ℝ≥0∞} (hR : ∀ k ∈ Finset.Ioc L' m, R k ≠ ⊤)
    (hσR : ∀ k ∈ Finset.Ioc L' m, ∫⁻ x : (ℤ → ShellField d) × (ℤ → ShellField d),
      ENNReal.ofReal (matrixOperatorNorm (σ x.1 - σ (Function.update x.1 k (x.2 k))) ^ 4)
        ∂M.P.toMeasure.prod M.P.toMeasure ≤ R k)
    {X : Mat d} (hX : ∀ a b, X a b = ∫ ω, σ ω a b ∂M.P.toMeasure) :
    Integrable (fun ω ↦ matInner (ψ (laggedFactor M hs i ω)) (σ ω - X)) M.P.toMeasure ∧
    |∫ ω, matInner (ψ (laggedFactor M hs i ω)) (σ ω - X) ∂M.P.toMeasure| ≤
      (d : ℝ) ^ 2 * (v * p * (A₁ * C₃ * Real.sqrt γ) *
        ∑ k ∈ Finset.Ioc L' m, (R k ^ (1 / 4 : ℝ)).toReal) ∧
    ∫ ω, |matInner (ψ (laggedFactor M hs i ω)) (σ ω - X)| ∂M.P.toMeasure ≤
      (d : ℝ) ^ 2 * (v * A₁ * ∑ k ∈ Finset.Ioc L' m, (R k ^ (1 / 4 : ℝ)).toReal) := by
  have := dec_holderTriple
  set μ := M.P.toMeasure with hμ
  set P := laggedFactor M hs i
  set Pk : ℤ → (ℤ → ShellField d) → Mat d :=
    fun k ω ↦ P (Function.update ω k zeroShell) with hPk
  have hΔ : ∀ k ω, laggedDelta M hs i k ω = P ω - Pk k ω := fun _ _ ↦ rfl
  have hA0 : 0 ≤ A₁ := zero_le_one.trans hA₁
  have hc : Continuous (matrixOperatorNorm : Mat d → ℝ) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm
  have hnorm : ∀ {u : (ℤ → ShellField d) → Mat d}, AEStronglyMeasurable u μ →
      AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (u ω)) μ := fun hu ↦
    hc.comp_aestronglyMeasurable hu
  have hPn : AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (P ω - 1)) μ :=
    hnorm (hPm.sub aestronglyMeasurable_const)
  have hPkm : ∀ k ∈ Finset.Ioc L' m, AEStronglyMeasurable (Pk k) μ := by
    intro k hk
    refine (hPm.sub (hΔm k hk)).congr (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.sub_apply, hΔ, sub_sub_cancel]
  have hent : ∀ {u : (ℤ → ShellField d) → Mat d}, AEStronglyMeasurable u μ → ∀ a b,
      AEStronglyMeasurable (fun ω ↦ ψ (u ω) a b) μ := fun hu a b ↦
    (hψc.matrix_elem a b).comp_aestronglyMeasurable hu
  -- a bound `v e^X` with `2X ≤ 2p(…)` gives a bound in `L²`
  have hL2 : ∀ k ∈ Finset.Ioc L' m, ∀ (u X : (ℤ → ShellField d) → ℝ),
      AEStronglyMeasurable u μ → AEStronglyMeasurable X μ →
      (∀ ω, |u ω| ≤ v * Real.exp (X ω)) →
      (∀ ω, X ω ≤ p * (matrixOperatorNorm (P ω - 1) +
        matrixOperatorNorm (laggedDelta M hs i k ω))) →
      eLpNorm u (4 / 3) μ ≤ ENNReal.ofReal (v * A₁) := by
    intro k hk u Y hu hY hub hYb
    have he : AEStronglyMeasurable (fun ω ↦ Real.exp (Y ω)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable hY
    refine (eLpNorm_le_eLpNorm_of_exponent_le dec_four_thirds_le_two).trans ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hu (ae_of_all _ fun ω ↦
      show ‖u ω‖ ≤ v * ‖Real.exp (Y ω)‖ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hub ω) 2).trans ?_
    rw [ENNReal.ofReal_mul hv]
    refine mul_le_mul' le_rfl (dec_exp_two hA₁ he (fun ω ↦ ?_) (hexp k hk))
    nlinarith only [hYb ω]
  have hΔn : ∀ k ∈ Finset.Ioc L' m,
      AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω)) μ :=
    fun k hk ↦ hnorm (hΔm k hk)
  have hPk1 : ∀ k ω, matrixOperatorNorm (Pk k ω - 1) ≤
      matrixOperatorNorm (P ω - 1) + matrixOperatorNorm (laggedDelta M hs i k ω) := by
    intro k ω
    have h : Pk k ω - 1 = (P ω - 1) + -laggedDelta M hs i k ω := by
      rw [hΔ]
      abel
    have hneg : ∀ A : Mat d, matrixOperatorNorm (-A) = matrixOperatorNorm A := fun A ↦ by
      simp [Homogenization.Book.Ch02.matrixOperatorNorm]
    rw [h, ← hneg (laggedDelta M hs i k ω)]
    simp only [Homogenization.Book.Ch02.matrixOperatorNorm, map_add]
    exact norm_add_le _ _
  have hent_le : ∀ (A : Mat d) a b, |ψ A a b| ≤
      v * Real.exp ((p - 1) * matrixOperatorNorm (A - 1)) := fun A a b ↦
    (abs_entry_le_matrixOperatorNorm _ a b).trans ((hψb A).trans_eq (mul_comm _ _))
  have hg : ∀ a b, eLpNorm (fun ω ↦ ψ (P ω) a b) (4 / 3) μ ≤ ENNReal.ofReal (v * A₁) := by
    intro a b
    obtain ⟨k, hk⟩ : (Finset.Ioc L' m).Nonempty := Finset.nonempty_Ioc.2 hL'm
    refine hL2 k hk _ (fun ω ↦ (p - 1) * matrixOperatorNorm (P ω - 1)) (hent hPm a b)
      (hPn.const_mul _) (fun ω ↦ hent_le _ a b) fun ω ↦ ?_
    nlinarith only [hp, matrixOperatorNorm_nonneg (P ω - 1),
      matrixOperatorNorm_nonneg (laggedDelta M hs i k ω)]
  have hg' : ∀ k ∈ Finset.Ioc L' m, ∀ a b,
      eLpNorm (fun ω ↦ ψ (Pk k ω) a b) (4 / 3) μ ≤ ENNReal.ofReal (v * A₁) := by
    intro k hk a b
    refine hL2 k hk _ (fun ω ↦ (p - 1) * (matrixOperatorNorm (P ω - 1) +
      matrixOperatorNorm (laggedDelta M hs i k ω))) (hent (hPkm k hk) a b)
      ((hPn.add (hΔn k hk)).const_mul _) (fun ω ↦ (hent_le _ a b).trans ?_) fun ω ↦ ?_
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (hPk1 k ω) (by linarith only [hp]))) hv
    · exact mul_le_mul_of_nonneg_right (by linarith only [])
        (add_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _))
  -- `Φ(P) - Φ(P^{[k]})`
  have hdiff : ∀ k ∈ Finset.Ioc L' m, ∀ a b,
      eLpNorm ((fun ω ↦ ψ (P ω) a b) - fun ω ↦ ψ (Pk k ω) a b) (4 / 3) μ ≤
        ENNReal.ofReal (v * p * (A₁ * C₃ * Real.sqrt γ)) := by
    intro k hk a b
    set E : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.exp ((p - 2) *
      (matrixOperatorNorm (P ω - 1) + matrixOperatorNorm (laggedDelta M hs i k ω))) with hE
    set D : (ℤ → ShellField d) → ℝ :=
      fun ω ↦ matrixOperatorNorm (laggedDelta M hs i k ω) with hD
    have hEm : AEStronglyMeasurable E μ :=
      Real.continuous_exp.comp_aestronglyMeasurable ((hPn.add (hΔn k hk)).const_mul _)
    have hED : eLpNorm (E • D) (4 / 3) μ ≤ ENNReal.ofReal (A₁ * (C₃ * Real.sqrt γ)) := by
      refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 4) (r := 4 / 3) hEm
        (hΔn k hk)).trans ?_
      rw [ENNReal.ofReal_mul hA0]
      refine mul_le_mul' (dec_exp_two hA₁ hEm (fun ω ↦ ?_) (hexp k hk)) (hΔ4 k hk)
      nlinarith only [matrixOperatorNorm_nonneg (P ω - 1),
        matrixOperatorNorm_nonneg (laggedDelta M hs i k ω)]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hent hPm a b).sub (hent (hPkm k hk) a b))
      (ae_of_all _ fun ω ↦ show ‖ψ (P ω) a b - ψ (Pk k ω) a b‖ ≤ (v * p) * ‖(E • D) ω‖ from ?_)
      (4 / 3)).trans ?_
    · have h := (abs_entry_le_matrixOperatorNorm (ψ (P ω) - ψ (Pk k ω)) a b).trans
        (hψl (P ω) (Pk k ω))
      rw [← hΔ] at h
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ (E • D) ω from
        mul_nonneg (Real.exp_nonneg _) (matrixOperatorNorm_nonneg _))]
      refine h.trans_eq ?_
      change _ = v * p * (E ω * D ω)
      rw [hE, hD]
      ring
    · rw [show v * p * (A₁ * C₃ * Real.sqrt γ) = v * p * (A₁ * (C₃ * Real.sqrt γ)) by ring,
        ENNReal.ofReal_mul (mul_nonneg hv (by linarith only [hp]))]
      exact mul_le_mul' le_rfl hED
  -- the changes of `σ` under the resampling of one shell
  have hσR' : ∀ k ∈ Finset.Ioc L' m, ∀ a b,
      eLpNorm (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        σ x.1 a b - σ (Function.update x.1 k (x.2 k)) a b) 4 (μ.prod μ) ≤
          R k ^ (1 / 4 : ℝ) := by
    intro k hk a b
    have hm : Measurable fun ω ↦ σ ω a b := ((hσm a b).mono (shellsSigma_le_pi _)).measurable
    have hu : Measurable fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        Function.update x.1 k (x.2 k) := by
      refine Measurable.of_eval fun j ↦ ?_
      by_cases hj : j = k
      · subst hj
        simp only [Function.update_self]
        exact (measurable_pi_apply j).comp measurable_snd
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_fst
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      (f := fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        σ x.1 a b - σ (Function.update x.1 k (x.2 k)) a b)
      ((hm.comp measurable_fst).sub (hm.comp hu)).aestronglyMeasurable, ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow (le_trans (lintegral_mono fun x ↦ ?_) (hσR k hk)) (by norm_num)
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_ofNat]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _)
      (abs_entry_le_matrixOperatorNorm (σ x.1 - σ (Function.update x.1 k (x.2 k))) a b) 4)
  have hRt : ∀ k ∈ Finset.Ioc L' m, R k ^ (1 / 4 : ℝ) ≠ ⊤ := fun k hk ↦
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hR k hk)
  set Z : ℝ := ∑ k ∈ Finset.Ioc L' m, (R k ^ (1 / 4 : ℝ)).toReal with hZ
  -- the entries
  have hab : ∀ a b, Integrable (fun ω ↦ ψ (P ω) a b * (σ ω a b - X a b)) μ ∧
      |∫ ω, ψ (P ω) a b * (σ ω a b - X a b) ∂μ| ≤ v * p * (A₁ * C₃ * Real.sqrt γ) * Z ∧
      ∫ ω, |ψ (P ω) a b * (σ ω a b - X a b)| ∂μ ≤ v * A₁ * Z := by
    intro a b
    have hmart := dec_martingale M hL'm.le (f := fun ω ↦ σ ω a b) (g := fun ω ↦ ψ (P ω) a b)
      (fun k ω ↦ ψ (Pk k ω) a b) (hσm a b) (hσi a b)
      (fun k hk ↦ ne_top_of_le_ne_top (hRt k hk) (hσR' k hk a b))
      ((hg a b).trans_lt ENNReal.ofReal_lt_top)
      (fun k hk ↦ (hg' k hk a b).trans_lt ENNReal.ofReal_lt_top)
      (fun k _ ω j ↦ by simp only [hPk, Function.update_idem])
    rw [← hμ, ← hX a b] at hmart
    obtain ⟨hf4, hf4le, hbound⟩ := hmart
    have hgL : MemLp (fun ω ↦ ψ (P ω) a b) (4 / 3) μ := (hg a b).trans_lt ENNReal.ofReal_lt_top
    have hconj : ENNReal.HolderConjugate (4 / 3) 4 := by
      refine ENNReal.holderConjugate_iff.2 ?_
      rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)), ← one_div,
        ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
        ENNReal.div_self (by simp) (by simp)]
    have hint : Integrable (fun ω ↦ ψ (P ω) a b * (σ ω a b - X a b)) μ :=
      hgL.integrable_mul hf4
    refine ⟨hint, hbound.trans ?_, ?_⟩
    · rw [hZ, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul ?_ ?_ ENNReal.toReal_nonneg
        (mul_nonneg (mul_nonneg hv (by linarith only [hp]))
          (mul_nonneg (mul_nonneg hA0 hC₃) (Real.sqrt_nonneg _)))
      · exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hv (by linarith only [hp]))
          (mul_nonneg (mul_nonneg hA0 hC₃) (Real.sqrt_nonneg _))) (hdiff k hk a b)
      · exact ENNReal.toReal_mono (hRt k hk) (hσR' k hk a b)
    · have hsum : eLpNorm (fun ω ↦ σ ω a b - X a b) 4 μ ≤
          ∑ k ∈ Finset.Ioc L' m, R k ^ (1 / 4 : ℝ) :=
        hf4le.trans (Finset.sum_le_sum fun k hk ↦ hσR' k hk a b)
      have h1 : eLpNorm (fun ω ↦ ψ (P ω) a b * (σ ω a b - X a b)) 1 μ ≤
          ENNReal.ofReal (v * A₁) * ∑ k ∈ Finset.Ioc L' m, R k ^ (1 / 4 : ℝ) :=
        (eLpNorm_smul_le_mul_eLpNorm (p := 4 / 3) (q := 4) (r := 1) hgL.aestronglyMeasurable
          hf4.aestronglyMeasurable).trans (mul_le_mul' (hg a b) hsum)
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.2 hRt)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hv hA0),
        ENNReal.toReal_sum hRt, eLpNorm_one_eq_lintegral_enorm hint.1,
        ← integral_norm_eq_lintegral_enorm hint.1] at h2
      exact h2
  have hexpand : (fun ω ↦ matInner (ψ (P ω)) (σ ω - X)) =
      fun ω ↦ ∑ a, ∑ b, ψ (P ω) a b * (σ ω a b - X a b) :=
    funext fun ω ↦ dec_matInner_eq _ _
  have hsumi : ∀ a, Integrable (fun ω ↦ ∑ b, ψ (P ω) a b * (σ ω a b - X a b)) μ :=
    fun a ↦ integrable_finsetSum _ fun b _ ↦ (hab a b).1
  have hcard : ∀ c : ℝ, ∑ _a : Fin d, ∑ _b : Fin d, c = (d : ℝ) ^ 2 * c := fun c ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hint : Integrable (fun ω ↦ matInner (ψ (P ω)) (σ ω - X)) μ := by
    rw [hexpand]
    exact integrable_finsetSum _ fun a _ ↦ hsumi a
  refine ⟨hint, ?_, ?_⟩
  · rw [hexpand, integral_finsetSum _ fun a _ ↦ hsumi a, ← hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [integral_finsetSum _ fun b _ ↦ (hab a b).1]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ (hab a b).2.1)
  · rw [← hcard]
    have habs : ∀ a b, Integrable (fun ω ↦ |ψ (P ω) a b * (σ ω a b - X a b)|) μ :=
      fun a b ↦ (hab a b).1.abs
    have habs' : ∀ a, Integrable (fun ω ↦ ∑ b, |ψ (P ω) a b * (σ ω a b - X a b)|) μ :=
      fun a ↦ integrable_finsetSum _ fun b _ ↦ habs a b
    have hall : Integrable (fun ω ↦ ∑ a, ∑ b, |ψ (P ω) a b * (σ ω a b - X a b)|) μ :=
      integrable_finsetSum _ fun a _ ↦ habs' a
    refine (integral_mono hint.abs hall fun ω ↦ ?_).trans ?_
    · rw [congrFun hexpand ω]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
    · rw [integral_finsetSum _ fun a _ ↦ habs' a]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ habs a b]
      exact Finset.sum_le_sum fun b _ ↦ (hab a b).2.2

end AnomalousScaling.FirstOrder
