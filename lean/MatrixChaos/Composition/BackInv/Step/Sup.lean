module

public import MatrixChaos.Composition.Inverse.Sup
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # A polynomially weighted supremum of a random field

For a continuous random field `A` with `q`-th moments at a centre and in its increments
(`q > d`), the supremum over all of `ℝ^d` of `‖A y‖` weighted by `(1 + ‖y - a‖)⁻²` has a finite
`q`-th moment. This turns the sup bound on balls (`compFlow_lintegral_sup_pow_le`) into a
pointwise bound `‖A y‖ ≤ Θ (1 + ‖y - a‖)²` with a single random `Θ`, usable at random radii.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos

/-- The weighted supremum `Θ = sup_y ‖A y‖ (1 + ‖y - a‖)⁻²`. -/
@[expose] noncomputable def weightedSup {d : ℕ} {Ω G : Type*} [NormedAddCommGroup G]
    (A : EuclideanSpace ℝ (Fin d) → Ω → G) (a : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ≥0∞ :=
  ⨆ y, ‖A y ω‖ₑ * ENNReal.ofReal (((1 + ‖y - a‖) ^ 2)⁻¹)

theorem enorm_le_weightedSup_mul {d : ℕ} {Ω G : Type*} [NormedAddCommGroup G]
    (A : EuclideanSpace ℝ (Fin d) → Ω → G) (a y : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    ‖A y ω‖ₑ ≤ weightedSup A a ω * ENNReal.ofReal ((1 + ‖y - a‖) ^ 2) := by
  have hpos : 0 < (1 + ‖y - a‖) ^ 2 := by positivity
  have h := le_iSup (fun y => ‖A y ω‖ₑ * ENNReal.ofReal (((1 + ‖y - a‖) ^ 2)⁻¹)) y
  calc ‖A y ω‖ₑ = ‖A y ω‖ₑ * ENNReal.ofReal (((1 + ‖y - a‖) ^ 2)⁻¹) *
        ENNReal.ofReal ((1 + ‖y - a‖) ^ 2) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpos.ne',
          ENNReal.ofReal_one, mul_one]
    _ ≤ _ := by gcongr; exact h

theorem lintegral_weightedSup_pow_le {d q : ℕ} (hq : d + 2 ≤ q)
    {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (A : EuclideanSpace ℝ (Fin d) → Ω → G) (a : EuclideanSpace ℝ (Fin d)) {M L : ℝ},
      0 ≤ M → 0 ≤ L → (∀ y, Measurable (A y)) → (∀ ω, Continuous fun y => A y ω) →
      (∫⁻ ω, ‖A a ω‖ₑ ^ q ∂P) ≤ ENNReal.ofReal L →
      (∀ y z, ∫⁻ ω, ‖A y ω - A z ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal (M * ‖y - z‖ ^ q)) →
      ∫⁻ ω, weightedSup A a ω ^ q ∂P ≤ ENNReal.ofReal (C * (L + M)) := by
  obtain ⟨C₀, hC₀, hC⟩ := compFlow_lintegral_sup_pow_le (d := d) (G := G) (p := q) (b := q)
    (by omega) (by omega)
  have hs : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ q)⁻¹ := by
    have := (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := q)).2 (by omega))
    simpa using this
  refine ⟨C₀ * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ q)⁻¹,
    mul_nonneg hC₀ (tsum_nonneg fun k => by positivity), ?_⟩
  intro Ω _ P A a M L hM hL hm hc ha hinc
  -- the shell suprema
  let T (k : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ y : Metric.ball a ((k : ℝ) + 1), ‖A y ω‖ₑ ^ q
  have hT (k : ℕ) : ∫⁻ ω, T k ω ∂P ≤ ENNReal.ofReal (C₀ * (L + M * ((k : ℝ) + 1) ^ q)) :=
    hC P A a (by positivity) hM hL hm hc ha fun y z _ _ => hinc y z
  have hpt (ω : Ω) : weightedSup A a ω ^ q ≤
      ∑' k : ℕ, T k ω * ENNReal.ofReal (((((k : ℝ) + 1) ^ 2) ^ q)⁻¹) := by
    have hle : weightedSup A a ω ≤
        (∑' k : ℕ, T k ω * ENNReal.ofReal (((((k : ℝ) + 1) ^ 2) ^ q)⁻¹)) ^ ((q : ℝ)⁻¹) := by
      refine iSup_le fun y => ?_
      rw [ENNReal.le_rpow_inv_iff (by exact_mod_cast (by omega : 0 < q)), ENNReal.rpow_natCast, mul_pow]
      set k := ⌊‖y - a‖⌋₊
      have hk1 : ‖y - a‖ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk0 : (k : ℝ) ≤ ‖y - a‖ := Nat.floor_le (norm_nonneg _)
      have hyT : ‖A y ω‖ₑ ^ q ≤ T k ω :=
        le_iSup (fun z : Metric.ball a ((k : ℝ) + 1) => ‖A z ω‖ₑ ^ q) ⟨y, by
          simpa [Metric.mem_ball, dist_eq_norm] using hk1⟩
      have hw : ENNReal.ofReal (((1 + ‖y - a‖) ^ 2)⁻¹) ^ q ≤
          ENNReal.ofReal (((((k : ℝ) + 1) ^ 2) ^ q)⁻¹) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : ((k : ℝ) + 1) ^ 2 ≤ (1 + ‖y - a‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h2 := inv_anti₀ (by positivity) this
        rw [← inv_pow (((k : ℝ) + 1) ^ 2) q]
        exact pow_le_pow_left₀ (by positivity) h2 q
      exact (mul_le_mul' hyT hw).trans (ENNReal.le_tsum
        (f := fun k : ℕ => T k ω * ENNReal.ofReal (((((k : ℝ) + 1) ^ 2) ^ q)⁻¹)) k)
    exact (pow_le_pow_left' hle q).trans_eq (ENNReal.rpow_inv_natCast_pow (by omega) _)
  have hmeas (k : ℕ) : Measurable (T k) :=
    compFlow_measurable_iSup (A := fun (y : Metric.ball a ((k : ℝ) + 1)) ω => ‖A y ω‖ₑ ^ q)
      (fun y => ((hm y).enorm).pow_const q)
      (fun ω => (ENNReal.continuous_pow q).comp (((hc ω).comp continuous_subtype_val).enorm))
  calc ∫⁻ ω, weightedSup A a ω ^ q ∂P
      ≤ ∫⁻ ω, ∑' k : ℕ, T k ω * ENNReal.ofReal (((((k : ℝ) + 1) ^ 2) ^ q)⁻¹) ∂P :=
        lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ ω, T k ω * ENNReal.ofReal (((((k : ℝ) + 1) ^ 2) ^ q)⁻¹) ∂P :=
        lintegral_tsum fun k => ((hmeas k).mul_const _).aemeasurable
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C₀ * (L + M) * (((k + 1 : ℕ) : ℝ) ^ q)⁻¹) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [lintegral_mul_const _ (hmeas k)]
        refine (mul_le_mul_left (hT k) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        push_cast
        have e1 : ((((k : ℝ) + 1) ^ 2) ^ q)⁻¹ = (((k : ℝ) + 1) ^ q)⁻¹ * (((k : ℝ) + 1) ^ q)⁻¹ := by
          rw [← pow_mul, mul_comm 2 q, pow_mul, sq, mul_inv]
        have e2 : (((k : ℝ) + 1) ^ q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hk)
        have e3 : (((k : ℝ) + 1) ^ q) * (((k : ℝ) + 1) ^ q)⁻¹ = 1 :=
          mul_inv_cancel₀ (by positivity)
        rw [e1]
        have hp : (0 : ℝ) ≤ (((k : ℝ) + 1) ^ q)⁻¹ := by positivity
        calc C₀ * (L + M * ((k : ℝ) + 1) ^ q) * ((((k : ℝ) + 1) ^ q)⁻¹ * (((k : ℝ) + 1) ^ q)⁻¹)
            = C₀ * (L * (((k : ℝ) + 1) ^ q)⁻¹ * (((k : ℝ) + 1) ^ q)⁻¹ + M * (((k : ℝ) + 1) ^ q)⁻¹) := by
              field_simp
          _ ≤ C₀ * (L + M) * (((k : ℝ) + 1) ^ q)⁻¹ := by
              have : L * (((k : ℝ) + 1) ^ q)⁻¹ * (((k : ℝ) + 1) ^ q)⁻¹ ≤ L * (((k : ℝ) + 1) ^ q)⁻¹ := by
                nlinarith [mul_nonneg hL hp]
              have : L * (((k : ℝ) + 1) ^ q)⁻¹ ≤ L := by nlinarith [mul_nonneg hL hp]
              nlinarith [mul_nonneg hC₀ hp, mul_nonneg hL hp, mul_nonneg hM hp]
    _ = ENNReal.ofReal (C₀ * (L + M) * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ q)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (hs.mul_left _), tsum_mul_left]
    _ = _ := by congr 1; ring

end MatrixChaos
