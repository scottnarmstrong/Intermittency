module

public import IntermittentField.Inviscid.MeasureExists.Point
public import IntermittentField.Inviscid.MeasureExists.Lp
public import IntermittentField.Inviscid.MeasureExists.Approx
import IntermittentField.Inviscid.Measure.Interior.Main

/-!
# The `L^p` estimate of Step 5 (Theorem 3.1(d), 07:281)

`ivmex_key`: let `μ ω` be positive semidefinite matrix measures, carried by `D`, measurable in `ω`, with
the uniform moment bounds on `τ^ν(N_δ(∂D))`, `tr μ(N_δ(∂D))` and on the total masses, and the
interior convergence `∫ g dMg^ν → ∫ g dμ` in `L^p(ℙ)` for `g ∈ C_c^∞(D)`. Then for every continuous `F`,
`∫ F dMg^ν → ∫ F dμ` in `L^p(ℙ)` as `ν ↓ 0`: let first `ν ↓ 0` and then `δ ↓ 0` in
`‖∫F dMg^ν - ∫F dμ‖ ≤ ‖∫g dMg^ν - ∫g dμ‖ + C(δ τ(D̄) + K τ(N_δ))` for `g = φ_δ f_δ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Metric Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The `L^p` estimate of Step 5. -/
theorem ivmex_key (M : ABKModel d) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hpsd : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (hcar : ∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ ball (0 : Vec d) (1 / 2)))
    (hmeas : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E)
    {p : ℝ} (hp : 0 < p) {T : ℝ → ℝ≥0∞} (hT : Tendsto T (𝓝[>] 0) (𝓝 0)) {Kt : ℝ≥0∞} (hKt : Kt ≠ ⊤)
    (hpre1 : ∀ (ν : {v : ℝ // 0 < v}) (δ : ℝ), 0 < δ → δ < 1 / 4 →
      ∫⁻ ω, ivmeasA_tau M ν ω (thickening δ (frontier (ball (0 : Vec d) (1 / 2)))) ^ p ∂M.P.toMeasure ≤ T δ)
    (hpre0 : ∀ ν : {v : ℝ // 0 < v},
      ∫⁻ ω, (ENNReal.ofReal d * ENNReal.ofReal (ivpre_R M ν ω) ^ 2) ^ p ∂M.P.toMeasure ≤ Kt)
    (hmu1 : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∫⁻ ω, ENNReal.ofReal (μ ω (thickening δ (frontier (ball (0 : Vec d) (1 / 2))))).trace ^ p ∂M.P.toMeasure ≤ T δ)
    (hmu0 : ∫⁻ ω, ENNReal.ofReal (μ ω Set.univ).trace ^ p ∂M.P.toMeasure ≤ Kt)
    (hint : ∀ g : Vec d → ℝ, ivmeasA_IsTest g →
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
        (matrixOperatorNorm (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ ω) ^ p) ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0))
    {F : Vec d → ℝ} (hF : Continuous F) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
      (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω) ^ p) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  obtain ⟨B, hB0, -, happ⟩ := ivmex_approx hF
  set K0 := 2 * B + 1 with hK0
  have hK0pos : 0 ≤ K0 := by positivity
  set D2 : ℝ≥0∞ := (d : ℝ≥0∞) ^ 2 with hD2
  have hD2t : D2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top d)
  set P := M.P.toMeasure with hP
  have hrpow : ∀ (ν : {v : ℝ // 0 < v}) (h : (ℤ → ShellField d) → Mat d),
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (h ω) ^ p) ∂P =
        ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (h ω)) ^ p ∂P := fun ν h ↦
    lintegral_congr fun ω ↦ (ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp.le).symm
  have hmtr : ∀ E, MeasurableSet E → Measurable fun ω ↦ ENNReal.ofReal (μ ω E).trace := fun E hE ↦
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun a _ ↦
      (measurable_pi_apply a).comp ((measurable_pi_apply a).comp (hmeas E hE)))
  have hlim1 : Tendsto (fun δ : ℝ ↦ (D2 * ENNReal.ofReal δ) ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ D2 * ENNReal.ofReal δ) (𝓝 0) (𝓝 (D2 * ENNReal.ofReal 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hD2t)
    have := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp h0
    rw [ENNReal.ofReal_zero, mul_zero, ENNReal.zero_rpow_of_pos hp] at this
    exact this.mono_left nhdsWithin_le_nhds
  have he : Tendsto (fun δ : ℝ ↦ 2 * (D2 * ENNReal.ofReal δ) ^ p * Kt +
      2 * (D2 * ENNReal.ofReal K0) ^ p * T δ) (𝓝[>] 0) (𝓝 0) := by
    have a1 := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hlim1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))) (Or.inr hKt)
    have a2 := ENNReal.Tendsto.const_mul hT (Or.inr (by
      exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hp.le
        (ENNReal.mul_ne_top hD2t ENNReal.ofReal_ne_top)) : 2 * (D2 * ENNReal.ofReal K0) ^ p ≠ ⊤))
    simpa using a1.add a2
  refine ivmex_tendsto_zero_of_approx (c := 2 ^ p * 4 ^ p) (by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num))) he ?_
  intro δ hδ hδ4
  obtain ⟨g, ⟨hg1, hg2, hg3⟩, hgb⟩ := happ δ hδ hδ4
  have hgc : Continuous g := hg1.continuous
  set N := thickening δ (frontier (ball (0 : Vec d) (1 / 2))) with hNdef
  have hNm : MeasurableSet N := isOpen_thickening.measurableSet
  refine ⟨fun ν ↦ ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ ω)) ^ p ∂P,
    (hint g ⟨hg1, hg2, hg3⟩).congr fun ν ↦ hrpow ν _, fun ν ↦ ?_⟩
  rw [hrpow ν (fun ω ↦ ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω)]
  set a1 : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ ω)) with ha1
  set Q : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal d * ENNReal.ofReal (ivpre_R M ν ω) ^ 2 with hQ
  set a2 : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ (D2 * ENNReal.ofReal δ) * Q ω with ha2
  set a3 : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    (D2 * ENNReal.ofReal δ) * ENNReal.ofReal (μ ω Set.univ).trace with ha3
  set a4 : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    (D2 * ENNReal.ofReal K0) * ENNReal.ofReal (μ ω N).trace with ha4
  set y : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ (D2 * ENNReal.ofReal K0) * ivmeasA_tau M ν ω N with hy
  have hX : ∀ ω, ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω)) ^ p ≤
      2 ^ p * (4 ^ p * (a1 ω ^ p + a2 ω ^ p + a3 ω ^ p + a4 ω ^ p) + y ω ^ p) := fun ω ↦ by
    have h1 := ivmex_pointwise M ν ω (hpsd ω) (hcar ω) hF hgc hδ.le hK0pos hNm hgb
    have h2 := ivmeasC_sum_rpow (ι := Fin 4) ![a1 ω, a2 ω, a3 ω, a4 ω] hp
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Fintype.card_fin] at h2
    have h3 := ivmex_add_rpow_le (a1 ω + a2 ω + a3 ω + a4 ω) (y ω) hp
    calc _ ≤ (a1 ω + a2 ω + a3 ω + a4 ω + y ω) ^ p := ENNReal.rpow_le_rpow h1 hp.le
      _ ≤ _ := h3.trans (by
          gcongr
          simpa using h2)
  have hUm := ivmex_measurable_A M ν hgc
  have hBm := ivmex_measurable_integral hmeas hcar hgc
  have hm1 : Measurable fun ω ↦ a1 ω ^ p :=
    (ENNReal.measurable_ofReal.comp (ShellField.continuous_matrixOperatorNorm.measurable.comp (hUm.sub hBm))).pow_const p
  have hQm : Measurable Q :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M ν)).pow_const 2)
  have hm2 : Measurable fun ω ↦ a2 ω ^ p := (measurable_const.mul hQm).pow_const p
  have hm3 : Measurable fun ω ↦ a3 ω ^ p :=
    (measurable_const.mul (hmtr Set.univ MeasurableSet.univ)).pow_const p
  have hm4 : Measurable fun ω ↦ a4 ω ^ p := (measurable_const.mul (hmtr N hNm)).pow_const p
  have hc1 : (D2 * ENNReal.ofReal δ) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.mul_ne_top hD2t ENNReal.ofReal_ne_top)
  have hc2 : (D2 * ENNReal.ofReal K0) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.mul_ne_top hD2t ENNReal.ofReal_ne_top)
  have hI2 : ∫⁻ ω, a2 ω ^ p ∂P ≤ (D2 * ENNReal.ofReal δ) ^ p * Kt := by
    rw [lintegral_congr fun ω ↦ ENNReal.mul_rpow_of_nonneg (D2 * ENNReal.ofReal δ) (Q ω) hp.le,
      lintegral_const_mul' _ _ hc1]
    exact mul_le_mul' le_rfl (hpre0 ν)
  have hI3 : ∫⁻ ω, a3 ω ^ p ∂P ≤ (D2 * ENNReal.ofReal δ) ^ p * Kt := by
    rw [lintegral_congr fun ω ↦ ENNReal.mul_rpow_of_nonneg (D2 * ENNReal.ofReal δ)
      (ENNReal.ofReal (μ ω Set.univ).trace) hp.le, lintegral_const_mul' _ _ hc1]
    exact mul_le_mul' le_rfl hmu0
  have hI4 : ∫⁻ ω, a4 ω ^ p ∂P ≤ (D2 * ENNReal.ofReal K0) ^ p * T δ := by
    rw [lintegral_congr fun ω ↦ ENNReal.mul_rpow_of_nonneg (D2 * ENNReal.ofReal K0)
      (ENNReal.ofReal (μ ω N).trace) hp.le, lintegral_const_mul' _ _ hc2]
    exact mul_le_mul' le_rfl (hmu1 δ hδ hδ4)
  have hIy : ∫⁻ ω, y ω ^ p ∂P ≤ (D2 * ENNReal.ofReal K0) ^ p * T δ := by
    rw [lintegral_congr fun ω ↦ ENNReal.mul_rpow_of_nonneg (D2 * ENNReal.ofReal K0)
      (ivmeasA_tau M ν ω N) hp.le, lintegral_const_mul' _ _ hc2]
    exact mul_le_mul' le_rfl (hpre1 ν δ hδ hδ4)
  have h2t : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)
  have h4t : (4 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le (by norm_num)
  have h41 : 1 ≤ (4 : ℝ≥0∞) ^ p := ENNReal.one_le_rpow (by norm_num) hp
  calc ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ ω)) ^ p ∂P
      ≤ ∫⁻ ω, 2 ^ p * (4 ^ p * (a1 ω ^ p + a2 ω ^ p + a3 ω ^ p + a4 ω ^ p) + y ω ^ p) ∂P :=
        lintegral_mono hX
    _ = 2 ^ p * (4 ^ p * (∫⁻ ω, a1 ω ^ p ∂P + ∫⁻ ω, a2 ω ^ p ∂P + ∫⁻ ω, a3 ω ^ p ∂P +
          ∫⁻ ω, a4 ω ^ p ∂P) + ∫⁻ ω, y ω ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ h2t, lintegral_add_left (f := fun ω ↦
          4 ^ p * (a1 ω ^ p + a2 ω ^ p + a3 ω ^ p + a4 ω ^ p)) (measurable_const.mul
            (((hm1.add hm2).add hm3).add hm4)), lintegral_const_mul' _ _ h4t,
          lintegral_add_left (f := fun ω ↦ a1 ω ^ p + a2 ω ^ p + a3 ω ^ p) ((hm1.add hm2).add hm3),
          lintegral_add_left (f := fun ω ↦ a1 ω ^ p + a2 ω ^ p) (hm1.add hm2),
          lintegral_add_left (f := fun ω ↦ a1 ω ^ p) hm1]
    _ ≤ 2 ^ p * (4 ^ p * (∫⁻ ω, a1 ω ^ p ∂P + (D2 * ENNReal.ofReal δ) ^ p * Kt +
          (D2 * ENNReal.ofReal δ) ^ p * Kt + (D2 * ENNReal.ofReal K0) ^ p * T δ) +
          (D2 * ENNReal.ofReal K0) ^ p * T δ) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl
          (add_le_add (add_le_add (add_le_add le_rfl hI2) hI3) hI4)) hIy)
    _ ≤ 2 ^ p * 4 ^ p * (∫⁻ ω, a1 ω ^ p ∂P + (2 * (D2 * ENNReal.ofReal δ) ^ p * Kt +
          2 * (D2 * ENNReal.ofReal K0) ^ p * T δ)) := by
        have hw : (D2 * ENNReal.ofReal K0) ^ p * T δ ≤ 4 ^ p * ((D2 * ENNReal.ofReal K0) ^ p * T δ) :=
          le_mul_of_one_le_left (zero_le) h41
        calc 2 ^ p * (4 ^ p * (∫⁻ ω, a1 ω ^ p ∂P + (D2 * ENNReal.ofReal δ) ^ p * Kt +
            (D2 * ENNReal.ofReal δ) ^ p * Kt + (D2 * ENNReal.ofReal K0) ^ p * T δ) +
            (D2 * ENNReal.ofReal K0) ^ p * T δ) ≤ 2 ^ p * (4 ^ p * (∫⁻ ω, a1 ω ^ p ∂P +
            (D2 * ENNReal.ofReal δ) ^ p * Kt + (D2 * ENNReal.ofReal δ) ^ p * Kt +
            (D2 * ENNReal.ofReal K0) ^ p * T δ) + 4 ^ p * ((D2 * ENNReal.ofReal K0) ^ p * T δ)) :=
              mul_le_mul' le_rfl (add_le_add le_rfl hw)
          _ = _ := by ring


end IntermittentField
