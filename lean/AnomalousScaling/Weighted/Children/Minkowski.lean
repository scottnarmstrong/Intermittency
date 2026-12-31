module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import Algsuperdiff.Section4.Provider.BoundsEaL.MinkowskiLp
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Integration of a weighted variable with an expansion and of one step of a recursion

The integration step of AZ `sections/08-weighted.tex:724-727`: Minkowski's inequality in `L^p`
of the measure `S dP`, the measurability of the coefficients for the outside σ-algebra, a bound
for the conditional moments of the pure factors, and Hölder's inequality with the exponents
`4, 2, 4`; and the integration of one step of (e.wt.recursion) against a weight
(`08:719-722`).
-/

public section

open MeasureTheory Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {Ω : Type*} {U m : MeasurableSpace Ω} {μ : Measure[m] Ω}

/-- Hölder's inequality with the exponents `4, 2, 4`. -/
private theorem wtChildren_holder {F Ξ Φ : Ω → ℝ≥0∞} (hF : AEMeasurable F μ)
    (hΞ : AEMeasurable Ξ μ) (hΦ : AEMeasurable Φ μ) {p : ℝ} (hp : 1 ≤ p)
    (hΞ2 : ∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂μ ≤ 8) (hΦ4 : ∫⁻ ω, Φ ω ^ (4 : ℝ) ∂μ ≤ 81) :
    ∫⁻ ω, F ω ^ p * (Ξ ω * Φ ω) ∂μ ≤ 9 * eLpNorm F (ENNReal.ofReal (4 * p)) μ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h22 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h22 ((hF.pow_const p).mul hΦ) hΞ
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h22 (hF.pow_const (2 * p)) (hΦ.pow_const (2 : ℝ))
  have e1 : ∀ ω, (F ω ^ p * Φ ω) ^ (2 : ℝ) = F ω ^ (2 * p) * Φ ω ^ (2 : ℝ) := fun ω ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, mul_comm p]
  have e2 : ∀ ω, (F ω ^ (2 * p)) ^ (2 : ℝ) = F ω ^ (4 * p) := fun ω ↦ by
    rw [← ENNReal.rpow_mul]
    ring_nf
  have e3 : ∀ ω, (Φ ω ^ (2 : ℝ)) ^ (2 : ℝ) = Φ ω ^ (4 : ℝ) := fun ω ↦ by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, e1, e2, e3] at h1 h2
  have hN : (∫⁻ ω, F ω ^ (4 * p) ∂μ) ^ (1 / 4 : ℝ) =
      eLpNorm F (ENNReal.ofReal (4 * p)) μ ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity), ← ENNReal.rpow_mul]
    simp only [enorm_eq_self]
    congr 1
    field_simp
  have h81 : (81 : ℝ≥0∞) ^ (1 / 4 : ℝ) = 3 := by
    rw [show (81 : ℝ≥0∞) = 3 ^ (4 : ℝ) by norm_num, ← ENNReal.rpow_mul]
    norm_num
  have h8 : (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 3 := by
    refine (ENNReal.rpow_le_rpow (show (8 : ℝ≥0∞) ≤ 3 ^ (2 : ℝ) by norm_num)
      (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  have h3 : (∫⁻ ω, F ω ^ (2 * p) * Φ ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      eLpNorm F (ENNReal.ofReal (4 * p)) μ ^ p * 3 := by
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, hN, ← h81]
    exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hΦ4 (by norm_num))
  calc ∫⁻ ω, F ω ^ p * (Ξ ω * Φ ω) ∂μ = ∫⁻ ω, F ω ^ p * Φ ω * Ξ ω ∂μ := by
        simp only [mul_comm (Ξ _), mul_assoc]
    _ ≤ (eLpNorm F (ENNReal.ofReal (4 * p)) μ ^ p * 3) * 3 :=
        h1.trans (mul_le_mul' h3 ((ENNReal.rpow_le_rpow hΞ2 (by norm_num)).trans h8))
    _ = _ := by
        rw [mul_assoc, mul_comm]
        norm_num

/-- Minkowski's inequality for countably many summands. -/
private theorem wtChildren_lintegral_tsum_rpow_le {ι : Type*} [Countable ι] {p : ℝ} (hp : 1 ≤ p)
    (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ ω, (∑' i, f i ω) ^ p ∂μ ≤ (∑' i, (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p)) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑' i : e ⁻¹' {n}, f i ω
  have hg : ∀ n, AEMeasurable (g n) μ := fun n ↦ AEMeasurable.tsum fun i ↦ hf i
  have hsum : ∀ ω, ∑' i, f i ω = ∑' n, g n ω := fun ω ↦
    (ENNReal.tsum_fiberwise (fun i ↦ f i ω) e).symm
  simp only [hsum]
  refine (lintegral_rpow_tsum_le_rpow_tsum hp g hg).trans (ENNReal.rpow_le_rpow ?_ hp0.le)
  refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
    (ENNReal.tsum_fiberwise (fun i ↦ (∫⁻ ω, f i ω ^ p ∂μ) ^ (1 / p)) e).le
  have : Subsingleton (e ⁻¹' {n}) :=
    ⟨fun a b ↦ Subtype.ext (he (a.2.trans b.2.symm))⟩
  rcases isEmpty_or_nonempty (e ⁻¹' {n}) with h | ⟨⟨a⟩⟩
  · simp only [g, tsum_empty, ENNReal.zero_rpow_of_pos hp0, lintegral_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0), le_refl]
  · simp only [g, tsum_eq_single a fun b hb ↦ absurd (Subsingleton.elim b a) hb, le_refl]

/-- **Integration against `S`.** Let `Y ≤ ∑_α F_α Z_α` with `F_α` measurable for `U`, and let
`E[Z_α^p S | U] ≤ (A t_α)^p Ξ_α Φ` with `E Ξ_α² ≤ 8` and `E Φ⁴ ≤ 81`. Then
`E[Y^p S] ≤ (9 A ∑_α t_α ‖F_α‖_{4p})^p`. -/
theorem wtChildren_lintegral_rpow_mul_le [IsProbabilityMeasure μ] (hU : U ≤ m) {ι : Type*}
    [Countable ι] {p : ℝ} (hp : 1 ≤ p) {Y S Φ : Ω → ℝ≥0∞} (hS : Measurable S)
    (hΦ : Measurable[U] Φ) (hΦ4 : ∫⁻ ω, Φ ω ^ (4 : ℝ) ∂μ ≤ 81) {F Z Ξ : ι → Ω → ℝ≥0∞}
    (hF : ∀ α, Measurable[U] (F α)) (hZ : ∀ α, Measurable (Z α)) (hΞ : ∀ α, Measurable[U] (Ξ α))
    (hΞ2 : ∀ α, ∫⁻ ω, Ξ α ω ^ (2 : ℝ) ∂μ ≤ 8) {A : ℝ≥0∞} {t : ι → ℝ≥0∞}
    (hdom : ∀ᵐ ω ∂μ, Y ω ≤ ∑' α, F α ω * Z α ω)
    (hcond : ∀ α, ∀ᵐ ω ∂μ, condLExp U μ (fun η ↦ Z α η ^ p * S η) ω ≤
      (A * t α) ^ p * Ξ α ω * Φ ω) :
    ∫⁻ ω, Y ω ^ p * S ω ∂μ ≤
      (9 * A * ∑' α, t α * eLpNorm (F α) (ENNReal.ofReal (4 * p)) μ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hroot' : ∀ x : ℝ≥0∞, (x ^ (1 / p)) ^ p = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  set f : ι → Ω → ℝ≥0∞ := fun α ω ↦ F α ω * Z α ω * S ω ^ (1 / p) with hf
  have hFm : ∀ α, Measurable (F α) := fun α ↦ (hF α).mono hU le_rfl
  have hfm : ∀ α, Measurable (f α) := fun α ↦ ((hFm α).mul (hZ α)).mul (hS.pow_const _)
  have h1 : ∫⁻ ω, Y ω ^ p * S ω ∂μ ≤ ∫⁻ ω, (∑' α, f α ω) ^ p ∂μ := by
    refine lintegral_mono_ae (hdom.mono fun ω hω ↦ ?_)
    simp only [hf, ENNReal.tsum_mul_right]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot']
    exact mul_le_mul' (ENNReal.rpow_le_rpow hω hp0.le) le_rfl
  have h2 : ∀ α, (∫⁻ ω, f α ω ^ p ∂μ) ^ (1 / p) ≤
      9 * A * (t α * eLpNorm (F α) (ENNReal.ofReal (4 * p)) μ) := fun α ↦ by
    set N := eLpNorm (F α) (ENNReal.ofReal (4 * p)) μ
    have h3 : ∫⁻ ω, f α ω ^ p ∂μ ≤ 9 * (A * t α * N) ^ p := by
      have e : ∀ ω, f α ω ^ p = F α ω ^ p * (Z α ω ^ p * S ω) := fun ω ↦ by
        simp only [hf, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot', mul_assoc]
      simp only [e]
      have hGS : AEMeasurable (fun ω ↦ Z α ω ^ p * S ω) μ :=
        (((hZ α).pow_const p).mul hS).aemeasurable
      rw [← lintegral_condLExp hU μ fun ω ↦ F α ω ^ p * (Z α ω ^ p * S ω),
        lintegral_congr_ae (wtCondLExp_mul_of_measurable hU ((hF α).pow_const p) hGS)]
      refine (lintegral_mono_ae <| (hcond α).mono fun ω h ↦
        mul_le_mul' (le_refl (F α ω ^ p)) h).trans ?_
      have e' : ∀ ω, F α ω ^ p * ((A * t α) ^ p * Ξ α ω * Φ ω) =
          (A * t α) ^ p * (F α ω ^ p * (Ξ α ω * Φ ω)) := fun ω ↦ by ring
      simp only [e']
      have hΞm : Measurable (Ξ α) := (hΞ α).mono hU le_rfl
      have hΦm : Measurable Φ := hΦ.mono hU le_rfl
      have hm : Measurable fun ω ↦ F α ω ^ p * (Ξ α ω * Φ ω) :=
        ((hFm α).pow_const p).mul (hΞm.mul hΦm)
      rw [lintegral_const_mul _ hm, ENNReal.mul_rpow_of_nonneg (A * t α) N hp0.le, mul_left_comm]
      exact mul_le_mul' le_rfl (wtChildren_holder (hFm α).aemeasurable hΞm.aemeasurable
        hΦm.aemeasurable hp (hΞ2 α) hΦ4)
    refine (ENNReal.rpow_le_rpow h3 hp').trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp', hroot, mul_assoc 9, mul_assoc A]
    refine mul_le_mul' ?_ le_rfl
    refine (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
      ((div_le_one hp0).2 hp)).trans_eq (ENNReal.rpow_one _)
  refine h1.trans ((wtChildren_lintegral_tsum_rpow_le hp f fun α ↦ (hfm α).aemeasurable).trans
    (ENNReal.rpow_le_rpow ?_ hp0.le))
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h2

/-- **One step of a recursion, integrated.** If `G^{1/p} ≤ c₁ (⨍ A_j)^{1/p} +
(⨍ w_j^p B_j)^{1/p}` with `w_j ≤ ε + Z_j + P_j` and `A_j ≤ c_A^p B_j`, and the three integrals
`∫ Y^p B_j`, `∫ (Z_j Y)^p B_j`, `∫ (Y P_j)^p B_j` are at most `K^p`, then
`∫ Y^p G ≤ ((c₁ c_A + ε + 2) K)^p`. -/
theorem wtChildren_lintegral_recursion_le {J : Type*} (s : Finset J) (hs : s.Nonempty) {p : ℝ}
    (hp : 1 ≤ p) {Y G : Ω → ℝ≥0∞} {A B Z P : J → Ω → ℝ≥0∞} (hY : Measurable Y)
    (hA : ∀ j ∈ s, Measurable (A j)) (hB : ∀ j ∈ s, Measurable (B j))
    (hZ : ∀ j ∈ s, Measurable (Z j)) (hP : ∀ j ∈ s, Measurable (P j)) {c₁ cA ε K : ℝ≥0∞}
    (hrec : ∀ ω, G ω ^ (1 / p) ≤ c₁ * ((∑ j ∈ s, A j ω) / s.card) ^ (1 / p) +
      ((∑ j ∈ s, (ε + Z j ω + P j ω) ^ p * B j ω) / s.card) ^ (1 / p))
    (hAB : ∀ j ∈ s, ∀ ω, A j ω ≤ cA ^ p * B j ω)
    (h1 : ∀ j ∈ s, ∫⁻ ω, Y ω ^ p * B j ω ∂μ ≤ K ^ p)
    (h2 : ∀ j ∈ s, ∫⁻ ω, (Z j ω * Y ω) ^ p * B j ω ∂μ ≤ K ^ p)
    (h3 : ∀ j ∈ s, ∫⁻ ω, (Y ω * P j ω) ^ p * B j ω ∂μ ≤ K ^ p) :
    ∫⁻ ω, Y ω ^ p * G ω ∂μ ≤ ((c₁ * cA + ε + 2) * K) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
  have hroot : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hroot' : ∀ x : ℝ≥0∞, (x ^ (1 / p)) ^ p = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have havg : ∀ (g : J → Ω → ℝ≥0∞) (C : ℝ≥0∞), (∀ j ∈ s, Measurable (g j)) →
      (∀ j ∈ s, ∫⁻ ω, g j ω ∂μ ≤ C) → ∫⁻ ω, (∑ j ∈ s, g j ω) / s.card ∂μ ≤ C := by
    intro g C hg hC
    have hc0 : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (s.measurable_fun_sum hg), lintegral_finsetSum _ hg, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ((Finset.sum_le_sum hC).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- the three terms at a child
  set w : J → Ω → ℝ≥0∞ := fun j ω ↦ ε + Z j ω + P j ω with hw
  have hchild : ∀ j ∈ s, ∫⁻ ω, (w j ω * Y ω) ^ p * B j ω ∂μ ≤ ((ε + 2) * K) ^ p := by
    intro j hj
    set β : Ω → ℝ≥0∞ := fun ω ↦ B j ω ^ (1 / p) with hβ
    have hβm : Measurable β := (hB j hj).pow_const _
    have e : ∀ x ω, (x * β ω) ^ p = x ^ p * B j ω := fun x ω ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hβ, hroot']
    have hf1 : Measurable fun ω ↦ ε * (Y ω * β ω) := (hY.mul hβm).const_mul ε
    have hf2 : Measurable fun ω ↦ Z j ω * Y ω * β ω := ((hZ j hj).mul hY).mul hβm
    have hf3 : Measurable fun ω ↦ Y ω * P j ω * β ω := (hY.mul (hP j hj)).mul hβm
    have n1 : (∫⁻ ω, (ε * (Y ω * β ω)) ^ p ∂μ) ^ (1 / p) ≤ ε * K := by
      have e1 : ∀ ω, (ε * (Y ω * β ω)) ^ p = ε ^ p * (Y ω ^ p * B j ω) := fun ω ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, e]
      simp only [e1]
      rw [lintegral_const_mul _ (f := fun ω ↦ Y ω ^ p * B j ω) ((hY.pow_const p).mul (hB j hj)),
        ENNReal.mul_rpow_of_nonneg _ _ hp', hroot]
      exact mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (h1 j hj) hp').trans_eq (hroot K))
    have n2 : (∫⁻ ω, (Z j ω * Y ω * β ω) ^ p ∂μ) ^ (1 / p) ≤ K := by
      simp only [e]
      exact (ENNReal.rpow_le_rpow (h2 j hj) hp').trans_eq (hroot K)
    have n3 : (∫⁻ ω, (Y ω * P j ω * β ω) ^ p ∂μ) ^ (1 / p) ≤ K := by
      simp only [e]
      exact (ENNReal.rpow_le_rpow (h3 j hj) hp').trans_eq (hroot K)
    have hsum : (∫⁻ ω, (ε * (Y ω * β ω) + Z j ω * Y ω * β ω + Y ω * P j ω * β ω) ^ p ∂μ) ^
        (1 / p) ≤ (ε + 2) * K := by
      refine (ENNReal.lintegral_Lp_add_le (hf1.add hf2).aemeasurable hf3.aemeasurable hp).trans ?_
      refine (add_le_add (ENNReal.lintegral_Lp_add_le hf1.aemeasurable hf2.aemeasurable hp)
        le_rfl).trans ?_
      exact (add_le_add (add_le_add n1 n2) n3).trans_eq (by ring)
    have h4 := ENNReal.rpow_le_rpow hsum hp0.le
    rw [hroot'] at h4
    refine (lintegral_mono fun ω ↦ ?_).trans h4
    rw [← e]
    refine le_of_eq (congrArg (· ^ p) ?_)
    simp only [hw]
    ring
  -- the two averages
  set f : Ω → ℝ≥0∞ := fun ω ↦ c₁ * ((∑ j ∈ s, Y ω ^ p * A j ω) / s.card) ^ (1 / p) with hf
  set g : Ω → ℝ≥0∞ := fun ω ↦ ((∑ j ∈ s, (w j ω * Y ω) ^ p * B j ω) / s.card) ^ (1 / p) with hg
  have hfm : Measurable f :=
    (((s.measurable_fun_sum fun j hj ↦ (hY.pow_const p).mul (hA j hj)).div_const _).pow_const
      _).const_mul _
  have hpt : ∀ ω, Y ω * G ω ^ (1 / p) ≤ f ω + g ω := fun ω ↦ by
    have e1 : ∀ x : ℝ≥0∞, Y ω * x ^ (1 / p) = (Y ω ^ p * x) ^ (1 / p) := fun x ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp', hroot]
    refine (mul_le_mul' le_rfl (hrec ω)).trans_eq ?_
    rw [mul_add, mul_left_comm, e1, e1]
    simp only [hf, hg, ← mul_div_assoc, Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    congr 3
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have nf : (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) ≤ c₁ * cA * K := by
    have e1 : ∀ ω, f ω ^ p = c₁ ^ p * ((∑ j ∈ s, Y ω ^ p * A j ω) / s.card) := fun ω ↦ by
      rw [hf, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot']
    have hm : ∀ j ∈ s, Measurable fun ω ↦ Y ω ^ p * A j ω := fun j hj ↦
      (hY.pow_const p).mul (hA j hj)
    simp only [e1]
    rw [lintegral_const_mul _ (f := fun ω ↦ (∑ j ∈ s, Y ω ^ p * A j ω) / s.card)
      ((s.measurable_fun_sum hm).div_const _), ENNReal.mul_rpow_of_nonneg _ _ hp', hroot, mul_assoc]
    refine mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow (havg _ ((cA * K) ^ p) hm fun j hj ↦ ?_)
      hp').trans_eq (hroot _))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine (lintegral_mono fun ω ↦ (mul_le_mul' le_rfl (hAB j hj ω)).trans_eq
      (mul_left_comm _ _ _)).trans ?_
    rw [lintegral_const_mul _ (f := fun ω ↦ Y ω ^ p * B j ω) ((hY.pow_const p).mul (hB j hj))]
    exact mul_le_mul' le_rfl (h1 j hj)
  have hwm : ∀ j ∈ s, Measurable fun ω ↦ (w j ω * Y ω) ^ p * B j ω := fun j hj ↦
    (((((hZ j hj).const_add ε).add (hP j hj)).mul hY).pow_const p).mul (hB j hj)
  have hgm : Measurable g := ((s.measurable_fun_sum hwm).div_const _).pow_const _
  have ng : (∫⁻ ω, g ω ^ p ∂μ) ^ (1 / p) ≤ (ε + 2) * K := by
    simp only [hg, hroot']
    exact (ENNReal.rpow_le_rpow (havg _ _ hwm hchild) hp').trans_eq (hroot _)
  have h4 : (∫⁻ ω, (f ω + g ω) ^ p ∂μ) ^ (1 / p) ≤ (c₁ * cA + ε + 2) * K := by
    refine (ENNReal.lintegral_Lp_add_le hfm.aemeasurable hgm.aemeasurable hp).trans ?_
    exact (add_le_add nf ng).trans_eq (by ring)
  have h5 := ENNReal.rpow_le_rpow h4 hp0.le
  rw [hroot'] at h5
  refine (lintegral_mono fun ω ↦ ?_).trans h5
  refine le_trans ?_ (ENNReal.rpow_le_rpow (hpt ω) hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot']

end AnomalousScaling.Weighted
