module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import IntermittentField.Genealogy.Descent.Average

/-! # The moment bounds of Step 3 (`11-law.tex:22-24`)

`affBind_law` is the product of the uniform law on a finite set of cells with `P`; its `L^r` norms
are the norms `‖f‖_r = E[⨍_Q |f|^r]^{1/r}` of the source. `affBind_holder` is the application of
Hölder's inequality to the two terms of (e.law.remainder). -/

public section

open MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency.Affine

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSpace Ω]

/-- The product of the uniform law on a finite set of cells with `P`. -/
noncomputable def affBind_law (ι : Type*) [Fintype ι] [MeasurableSpace ι] (P : Measure Ω) :
    Measure (ι × Ω) :=
  ((Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count).prod P

private theorem affBind_law_prob [MeasurableSingletonClass ι] [Nonempty ι] (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (affBind_law ι P) := by
  have : IsProbabilityMeasure ((Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count : Measure ι) := by
    constructor
    rw [Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ,
      Set.Finite.toFinset_univ, Finset.card_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  unfold affBind_law
  infer_instance

private theorem affBind_lintegral_law [MeasurableSingletonClass ι] (P : Measure Ω) [SFinite P]
    {F : ι × Ω → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂affBind_law ι P = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ ω, F (i, ω) ∂P := by
  rw [affBind_law, lintegral_prod _ hF.aemeasurable, lintegral_smul_measure, lintegral_count,
    tsum_fintype, smul_eq_mul]

private theorem affBind_lintegral_avg [MeasurableSingletonClass ι] [Countable ι]
    (P : Measure Ω) [SFinite P]
    {F : ι → Ω → ℝ} (hF : ∀ i, Measurable (F i)) (h0 : ∀ i ω, 0 ≤ F i ω) :
    ∫⁻ ω, ENNReal.ofReal ((∑ i, F i ω) / Fintype.card ι) ∂P =
      ∫⁻ z, ENNReal.ofReal (F z.1 z.2) ∂affBind_law ι P := by
  have hm : Measurable fun z : ι × Ω ↦ F z.1 z.2 := measurable_from_prod_countable_right hF
  rw [IntermittentField.gndesc_lintegral_avg F (fun i ↦ (hF i).aemeasurable) h0,
    affBind_lintegral_law P hm.ennreal_ofReal]

/-- `‖F‖_r = E[⨍ F^r]^{1/r}` for `F ≥ 0`. -/
theorem affBind_eLpNorm_avg [MeasurableSingletonClass ι] [Countable ι] (P : Measure Ω) [SFinite P]
    {F : ι → Ω → ℝ} (hF : ∀ i, Measurable (F i)) (h0 : ∀ i ω, 0 ≤ F i ω) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z : ι × Ω ↦ F z.1 z.2) (ENNReal.ofReal r) (affBind_law ι P) =
      (∫⁻ ω, ENNReal.ofReal ((∑ i, F i ω ^ r) / Fintype.card ι) ∂P) ^ (1 / r) := by
  have hm : Measurable fun z : ι × Ω ↦ F z.1 z.2 := measurable_from_prod_countable_right hF
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
    affBind_lintegral_avg P (F := fun i ω ↦ F i ω ^ r) (fun i ↦ (hF i).pow_const r)
      fun i ω ↦ Real.rpow_nonneg (h0 i ω) r]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [Real.enorm_of_nonneg (h0 _ _), ENNReal.ofReal_rpow_of_nonneg (h0 _ _) hr.le]

/-- A bound uniform in the cell is a bound for `affBind_law`. -/
theorem affBind_eLpNorm_le [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι] (P : Measure Ω)
    [SFinite P] {F : ι → Ω → ℝ} (hF : ∀ i, Measurable (F i)) {r : ℝ} (hr : 0 < r) {B : ℝ≥0∞}
    (h : ∀ i, eLpNorm (F i) (ENNReal.ofReal r) P ≤ B) :
    eLpNorm (fun z : ι × Ω ↦ F z.1 z.2) (ENNReal.ofReal r) (affBind_law ι P) ≤ B := by
  have hm : Measurable fun z : ι × Ω ↦ F z.1 z.2 := measurable_from_prod_countable_right hF
  have hr0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, one_div, ENNReal.rpow_inv_le_iff hr,
    affBind_lintegral_law P (F := fun z ↦ ‖F z.1 z.2‖ₑ ^ r) (hm.enorm.pow_const r)]
  have h' : ∀ i, ∫⁻ ω, ‖F i ω‖ₑ ^ r ∂P ≤ B ^ r := fun i ↦ by
    have := h i
    rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 ENNReal.ofReal_ne_top
      (hF i).aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, one_div,
      ENNReal.rpow_inv_le_iff hr] at this
  refine (mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ h' i) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- Hölder's inequality with real exponents and real bounds. -/
private theorem affBind_mul_le {μ : Measure Ω} {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) {p q r a b : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p⁻¹ + q⁻¹ = r⁻¹)
    (ha : 0 ≤ a) (hfa : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a)
    (hgb : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (a * b) := by
  have := (⟨h, hp, hq⟩ : Real.HolderTriple p q r).ennrealOfReal
  refine (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans ?_
  rw [ENNReal.ofReal_mul ha]
  exact mul_le_mul' hfa hgb

private theorem affBind_add_le {μ : Measure Ω} {f g : Ω → ℝ} {p a b : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal a)
    (hgb : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ f ω + g ω) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le (f := f) (g := g) (by simpa using ENNReal.ofReal_le_ofReal hp)).trans
    (add_le_add hfa hgb)

private theorem affBind_mono_exp {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {p q : ℝ}
    {B : ℝ≥0∞} (hpq : p ≤ q) (h : eLpNorm f (ENNReal.ofReal q) μ ≤ B) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ B :=
  (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans h

private theorem affBind_rpow_le {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω)
    {q s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (h : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ f ω ^ s) (ENNReal.ofReal (q / s)) μ ≤ ENNReal.ofReal (b ^ s) := by
  have e : (fun ω ↦ f ω ^ s) = fun ω ↦ ‖f ω‖ ^ s := by
    funext ω
    rw [Real.norm_of_nonneg (h0 ω)]
  rw [e, eLpNorm_norm_rpow f hf.aestronglyMeasurable hs, ← ENNReal.ofReal_mul' hs.le,
    div_mul_cancel₀ q hs.ne', ← ENNReal.ofReal_rpow_of_nonneg hb hs.le]
  exact ENNReal.rpow_le_rpow h hs.le

/-- **Step 3, Hölder** (`11-law.tex:24`). With `‖E₁‖_{4q} ≤ e₁`, `‖E₂‖_{16q} ≤ e₂`, `‖N‖_{8q} ≤ n`,
`‖H‖_{2q} ≤ h`, `a = C E₁ (1+E₂)² N`, `μ = N + a` and `θ = 1/(d+1)`:
`‖a^θ (a + Hμ)^{1-θ}‖_q ≤ A^θ (A + h (n+A))^{1-θ}` and `‖μ‖_q ≤ n + A`, where
`A = C e₁ (1+e₂)² n`. -/
private theorem affBind_holder {μ : Measure Ω} [IsProbabilityMeasure μ] {E₁ E₂ N H : Ω → ℝ}
    (hE₁ : Measurable E₁) (hE₂ : Measurable E₂) (hN : Measurable N) (hH : Measurable H)
    (hE₁0 : ∀ ω, 0 ≤ E₁ ω) (hN0 : ∀ ω, 0 ≤ N ω) (hH0 : ∀ ω, 0 ≤ H ω)
    {C e₁ e₂ n h q θ : ℝ} (hC : 0 ≤ C) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hn : 0 ≤ n) (hh : 0 ≤ h)
    (hq : 1 ≤ q) (hθ : 0 < θ) (hθ1 : θ < 1)
    (b₁ : eLpNorm E₁ (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal e₁)
    (b₂ : eLpNorm E₂ (ENNReal.ofReal (16 * q)) μ ≤ ENNReal.ofReal e₂)
    (bN : eLpNorm N (ENNReal.ofReal (8 * q)) μ ≤ ENNReal.ofReal n)
    (bH : eLpNorm H (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal h) :
    let a := fun ω ↦ C * E₁ ω * (1 + E₂ ω) ^ 2 * N ω
    let A := C * e₁ * (1 + e₂) ^ 2 * n
    eLpNorm (fun ω ↦ a ω ^ θ * (a ω + H ω * (N ω + a ω)) ^ (1 - θ)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (A ^ θ * (A + h * (n + A)) ^ (1 - θ)) ∧
      eLpNorm (fun ω ↦ N ω + a ω) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (n + A) := by
  intro a A
  have hq0 : 0 < q := by linarith
  have hA : 0 ≤ A := by positivity
  have ha0 (ω : Ω) : 0 ≤ a ω :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (hE₁0 ω)) (sq_nonneg _)) (hN0 ω)
  have haM : Measurable a := by fun_prop
  have hE : eLpNorm (fun ω ↦ 1 + E₂ ω) (ENNReal.ofReal (16 * q)) μ ≤ ENNReal.ofReal (1 + e₂) := by
    refine affBind_add_le (f := fun _ ↦ (1 : ℝ)) (by linarith) zero_le_one he₂ ?_ b₂
    rw [eLpNorm_const (1 : ℝ) (by simp; positivity) (IsProbabilityMeasure.ne_zero μ)]
    simp
  have h1 : eLpNorm (fun ω ↦ (C * E₁ ω) * (1 + E₂ ω)) (ENNReal.ofReal (16 * q / 5)) μ ≤
      ENNReal.ofReal (C * e₁ * (1 + e₂)) := by
    refine affBind_mul_le (by fun_prop) (by fun_prop) (p := 4 * q) (by positivity)
      (by positivity : (0 : ℝ) < 16 * q) (by field_simp; norm_num) (mul_nonneg hC he₁) ?_ hE
    refine (eLpNorm_const_smul C E₁ _ μ).trans_le ?_
    rw [Real.enorm_of_nonneg hC, ENNReal.ofReal_mul hC]
    exact mul_le_mul_right b₁ _
  have h2 : eLpNorm (fun ω ↦ (1 + E₂ ω) * N ω) (ENNReal.ofReal (16 * q / 3)) μ ≤
      ENNReal.ofReal ((1 + e₂) * n) :=
    affBind_mul_le (by fun_prop) hN (by positivity : (0 : ℝ) < 16 * q)
      (by positivity : (0 : ℝ) < 8 * q) (by field_simp; norm_num) (by linarith) hE bN
  have ha : eLpNorm a (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal A := by
    have e : a = fun ω ↦ ((C * E₁ ω) * (1 + E₂ ω)) * ((1 + E₂ ω) * N ω) := by
      funext ω
      simp only [a]
      ring
    have eA : A = (C * e₁ * (1 + e₂)) * ((1 + e₂) * n) := by
      simp only [A]
      ring
    rw [e, eA]
    exact affBind_mul_le (by fun_prop) (by fun_prop) (p := 16 * q / 5) (q := 16 * q / 3)
      (by positivity) (by positivity) (by field_simp; norm_num) (by positivity) h1 h2
  have hμ : eLpNorm (fun ω ↦ N ω + a ω) (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (n + A) :=
    affBind_add_le (by linarith) hn hA (affBind_mono_exp (by linarith) bN) ha
  have hHμ : eLpNorm (fun ω ↦ H ω * (N ω + a ω)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (h * (n + A)) :=
    affBind_mul_le hH (by fun_prop) (by positivity : (0 : ℝ) < 2 * q)
      (by positivity : (0 : ℝ) < 2 * q) (by field_simp; norm_num) hh bH hμ
  have haq : eLpNorm a (ENNReal.ofReal q) μ ≤ ENNReal.ofReal A :=
    affBind_mono_exp (by linarith) ha
  refine ⟨?_, affBind_mono_exp (by linarith) hμ⟩
  have hs : eLpNorm (fun ω ↦ a ω + H ω * (N ω + a ω)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (A + h * (n + A)) :=
    affBind_add_le hq hA (by positivity) haq hHμ
  have hθ' : 0 < 1 - θ := by linarith
  have hs0 (ω : Ω) : 0 ≤ a ω + H ω * (N ω + a ω) :=
    add_nonneg (ha0 ω) (mul_nonneg (hH0 ω) (add_nonneg (hN0 ω) (ha0 ω)))
  exact affBind_mul_le (by fun_prop) (by fun_prop) (p := q / θ) (q := q / (1 - θ))
    (div_pos hq0 hθ) (div_pos hq0 hθ') (by field_simp; ring) (Real.rpow_nonneg hA _)
    (affBind_rpow_le haM ha0 hθ hA haq) (affBind_rpow_le (by fun_prop) hs0 hθ' (by positivity) hs)

/-- **The moment of the SS Hölder constant** (`11-law.tex:23`): if
`E[e^{(q log 3/2) Z}] ≤ (1 + C) e^{(q log 3/2) k}` then `‖C 3^{Z/4}‖_{2q} ≤ C (1+C) 3^{k/4}`. -/
theorem affBind_tail_norm {P : Measure Ω} {Z : Ω → ℕ} (hZ : Measurable Z) {C q k : ℝ}
    (hC : 0 ≤ C) (hq : 1 ≤ q)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (q * Real.log 3 / 2 * (Z ω : ℝ))) ∂P ≤
      ENNReal.ofReal ((1 + C) * Real.exp (q * Real.log 3 / 2 * k))) :
    eLpNorm (fun ω ↦ C * (3 : ℝ) ^ ((1 - 1 / 2) * (Z ω : ℝ) / 2)) (ENNReal.ofReal (2 * q)) P ≤
      ENNReal.ofReal (C * (1 + C) * (3 : ℝ) ^ (k / 4)) := by
  have h2 : 0 < 2 * q := by linarith
  have h0 (ω : Ω) : 0 ≤ C * (3 : ℝ) ^ ((1 - 1 / 2) * (Z ω : ℝ) / 2) :=
    mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hm : Measurable fun ω ↦ C * (3 : ℝ) ^ ((1 - 1 / 2) * (Z ω : ℝ) / 2) := by
    have h : Measurable fun ω ↦ (Z ω : ℝ) := measurable_from_nat.comp hZ
    exact (((h.const_mul _).div_const 2).const_pow (3 : ℝ)).const_mul C
  have e (ω : Ω) : ‖C * (3 : ℝ) ^ ((1 - 1 / 2) * (Z ω : ℝ) / 2)‖ₑ ^ (2 * q) =
      ENNReal.ofReal (C ^ (2 * q)) *
        ENNReal.ofReal (Real.exp (q * Real.log 3 / 2 * (Z ω : ℝ))) := by
    rw [Real.enorm_of_nonneg (h0 ω), ENNReal.ofReal_rpow_of_nonneg (h0 ω) h2.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    congr 1
    rw [Real.mul_rpow hC (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 2
    ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofReal h2.le, one_div (2 * q),
    ENNReal.rpow_inv_le_iff h2]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hexp _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h2.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e3 : Real.exp (q * Real.log 3 / 2 * k) = ((3 : ℝ) ^ (k / 4)) ^ (2 * q) := by
    rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have h1C : 1 + C ≤ (1 + C) ^ (2 * q) :=
    Real.self_le_rpow_of_one_le (by linarith) (by linarith)
  rw [e3, Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
    Real.mul_rpow hC (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1C
    (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)) (Real.rpow_nonneg hC _)

/-- **Step 3** (`11-law.tex:22-24`), assembled: the cell moments of `X` from the pointwise bound
(e.law.remainder), `X ≤ C (t a^θ (a + Hμ)^{1-θ} + s μ)` with `a = C E₁ (1+E₂)² N`, `μ = N + a`. -/
theorem affBind_moment [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι] (P : Measure Ω)
    [IsProbabilityMeasure P] {E₁ E₂ N H X : ι → Ω → ℝ}
    (hE₁ : ∀ i, Measurable (E₁ i)) (hE₂ : ∀ i, Measurable (E₂ i)) (hN : ∀ i, Measurable (N i))
    (hH : ∀ i, Measurable (H i)) (hE₁0 : ∀ i ω, 0 ≤ E₁ i ω)
    (hN0 : ∀ i ω, 0 ≤ N i ω) (hH0 : ∀ i ω, 0 ≤ H i ω) (hX0 : ∀ i ω, 0 ≤ X i ω)
    {C e₁ e₂ n h q θ t s : ℝ} (hC : 0 ≤ C) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hn : 0 ≤ n)
    (hh : 0 ≤ h) (hq : 1 ≤ q) (hθ : 0 < θ) (hθ1 : θ < 1) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (b₁ : eLpNorm (fun z : ι × Ω ↦ E₁ z.1 z.2) (ENNReal.ofReal (4 * q)) (affBind_law ι P) ≤
      ENNReal.ofReal e₁)
    (b₂ : eLpNorm (fun z : ι × Ω ↦ E₂ z.1 z.2) (ENNReal.ofReal (16 * q)) (affBind_law ι P) ≤
      ENNReal.ofReal e₂)
    (bN : eLpNorm (fun z : ι × Ω ↦ N z.1 z.2) (ENNReal.ofReal (8 * q)) (affBind_law ι P) ≤
      ENNReal.ofReal n)
    (bH : eLpNorm (fun z : ι × Ω ↦ H z.1 z.2) (ENNReal.ofReal (2 * q)) (affBind_law ι P) ≤
      ENNReal.ofReal h)
    (hX : ∀ᵐ ω ∂P, ∀ i,
      let a := C * E₁ i ω * (1 + E₂ i ω) ^ 2 * N i ω
      X i ω ≤ C * (t * (a ^ θ * (a + H i ω * (N i ω + a)) ^ (1 - θ)) + s * (N i ω + a))) :
    let A := C * e₁ * (1 + e₂) ^ 2 * n
    (∫⁻ ω, ENNReal.ofReal ((∑ i, X i ω ^ q) / Fintype.card ι) ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (C * (t * (A ^ θ * (A + h * (n + A)) ^ (1 - θ)) + s * (n + A))) := by
  intro A
  have hq0 : 0 < q := by linarith
  have := affBind_law_prob (ι := ι) P
  have hm {F : ι → Ω → ℝ} (hF : ∀ i, Measurable (F i)) : Measurable fun z : ι × Ω ↦ F z.1 z.2 :=
    measurable_from_prod_countable_right hF
  obtain ⟨bR, bμ⟩ := affBind_holder (μ := affBind_law ι P) (hm hE₁) (hm hE₂) (hm hN) (hm hH)
    (fun z ↦ hE₁0 _ _) (fun z ↦ hN0 _ _) (fun z ↦ hH0 _ _) hC he₁ he₂ hn hh hq hθ hθ1 b₁ b₂ bN bH
  have hA0 : 0 ≤ A := by positivity
  let a := fun (i : ι) ω ↦ C * E₁ i ω * (1 + E₂ i ω) ^ 2 * N i ω
  let W := fun (i : ι) ω ↦ a i ω ^ θ * (a i ω + H i ω * (N i ω + a i ω)) ^ (1 - θ)
  let μ := fun (i : ι) ω ↦ N i ω + a i ω
  have ha0 (i : ι) (ω : Ω) : 0 ≤ a i ω :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (hE₁0 i ω)) (sq_nonneg _)) (hN0 i ω)
  have hμ0 (i : ι) (ω : Ω) : 0 ≤ μ i ω := add_nonneg (hN0 i ω) (ha0 i ω)
  have hW0 (i : ι) (ω : Ω) : 0 ≤ W i ω :=
    mul_nonneg (Real.rpow_nonneg (ha0 i ω) _)
      (Real.rpow_nonneg (add_nonneg (ha0 i ω) (mul_nonneg (hH0 i ω) (hμ0 i ω))) _)
  have ham (i : ι) : Measurable (a i) :=
    (((hE₁ i).const_mul C).mul (((hE₂ i).const_add 1).pow_const 2)).mul (hN i)
  have hμm (i : ι) : Measurable (μ i) := (hN i).add (ham i)
  have hWm (i : ι) : Measurable (W i) :=
    ((ham i).pow_const θ).mul (((ham i).add ((hH i).mul (hμm i))).pow_const (1 - θ))
  let G := fun (i : ι) ω ↦ C * (t * W i ω + s * μ i ω)
  have hG0 (i : ι) (ω : Ω) : 0 ≤ G i ω :=
    mul_nonneg hC (add_nonneg (mul_nonneg ht (hW0 i ω)) (mul_nonneg hs (hμ0 i ω)))
  have hGm (i : ι) : Measurable (G i) :=
    (((hWm i).const_mul t).add ((hμm i).const_mul s)).const_mul C
  have hLG : (∫⁻ ω, ENNReal.ofReal ((∑ i, X i ω ^ q) / Fintype.card ι) ∂P) ^ (1 / q) ≤
      eLpNorm (fun z : ι × Ω ↦ G z.1 z.2) (ENNReal.ofReal q) (affBind_law ι P) := by
    rw [affBind_eLpNorm_avg P hGm hG0 hq0]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hX] with ω hω
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hX0 _ _) (hω i) hq0.le) (Nat.cast_nonneg _))
  have hAB : 0 ≤ A ^ θ * (A + h * (n + A)) ^ (1 - θ) :=
    mul_nonneg (Real.rpow_nonneg hA0 _)
      (Real.rpow_nonneg (add_nonneg hA0 (mul_nonneg hh (add_nonneg hn hA0))) _)
  have hnA : 0 ≤ n + A := add_nonneg hn hA0
  have e : (fun z : ι × Ω ↦ G z.1 z.2) =
      C • (t • (fun z : ι × Ω ↦ W z.1 z.2) + s • fun z : ι × Ω ↦ μ z.1 z.2) := rfl
  refine hLG.trans ?_
  rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg hC, ENNReal.ofReal_mul hC,
    ENNReal.ofReal_add (mul_nonneg ht hAB) (mul_nonneg hs hnA), ENNReal.ofReal_mul ht,
    ENNReal.ofReal_mul hs]
  refine mul_le_mul_right ((eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal hq)).trans
    (add_le_add ?_ ?_)) _
  · rw [eLpNorm_const_smul, Real.enorm_of_nonneg ht]
    exact mul_le_mul_right bR _
  · rw [eLpNorm_const_smul, Real.enorm_of_nonneg hs]
    exact mul_le_mul_right bμ _

end LagrangianIntermittency.Affine
