module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MatrixChaos.Common.Kolmogorov.Modification
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Joint continuity from separate increment estimates

Clamp the time coordinate to nonnegative values to apply the Euclidean
Kolmogorov theorem in one more dimension.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos.Kolmogorov

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem timeSpace_eLpNorm_bound
    {Y : ℝ≥0 → Space d → Ω → ℝ} {q : ℕ} (hq : 0 < q)
    {a A B R : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {s t : ℝ≥0} {x y : Space d}
    (ht : eLpNorm (Y t y - Y s y) q P ≤ ENNReal.ofReal (A * dist t s ^ a))
    (hx : eLpNorm (Y s y - Y s x) q P ≤ ENNReal.ofReal (B * dist y x))
    {D : ℝ} (htD : dist t s ≤ D) (hxD : dist y x ≤ D) (hDR : D ≤ R) :
    eLpNorm (Y t y - Y s x) q P ≤ ENNReal.ofReal ((A + B * R ^ (1 - a)) * D ^ a) := by
  have hp : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  rw [show Y t y - Y s x = (Y t y - Y s y) + (Y s y - Y s x) by abel]
  refine (eLpNorm_add_le hp).trans ((add_le_add ht hx).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hD₀ : 0 ≤ D := dist_nonneg.trans htD
  have hlin : D ≤ R ^ (1 - a) * D ^ a := calc
    D = D ^ (1 - a) * D ^ a := by
      rw [← Real.rpow_add_of_nonneg hD₀ (sub_nonneg.mpr ha₁) ha.le,
        sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hD₀ hDR (sub_nonneg.mpr ha₁))
      (Real.rpow_nonneg hD₀ _)
  rw [add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg htD ha.le) hA)
    (mul_le_mul_of_nonneg_left (hxD.trans hlin) hB)

/-- Uniform spatial Lipschitz bounds and local time Hölder bounds in L^q yield
an everywhere continuous modification when the time moment exponent exceeds d + 1. -/
theorem exists_continuous_modification_timeSpace
    {Y : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hm : ∀ t x, Measurable (Y t x))
    {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hqa : ((d + 1 : ℕ) : ℝ) < a * q)
    (hbound : ∀ T : ℝ≥0, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ s ≤ T, ∀ t ≤ T, ∀ x, eLpNorm (Y t x - Y s x) q P ≤ ENNReal.ofReal (A * dist t s ^ a)) ∧
      ∀ s ≤ T, ∀ x y, eLpNorm (Y s y - Y s x) q P ≤ ENNReal.ofReal (B * dist y x)) :
    ∃ Z : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      Measurable (fun p : Ω × ℝ≥0 × EuclideanSpace ℝ (Fin d) => Z p.2.1 p.2.2 p.1) ∧
      (∀ ω, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => Z p.1 p.2 ω) ∧
      ∀ t x, Z t x =ᵐ[P] Y t x := by
  let τ (y : Space (d + 1)) := (y 0).toNNReal
  let ξ (y : Space (d + 1)) : Space d := WithLp.toLp 2 fun i => y i.succ
  have hτ : LipschitzWith 1 τ := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [NNReal.coe_one, one_mul, NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal', dist_eq_norm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (PiLp.norm_apply_le (y - z) 0)
  have hξ : LipschitzWith 1 ξ := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_succ (fun i : Fin (d + 1) => ‖(y - z) i‖ ^ 2)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hτR (R : ℝ≥0) (y : Space (d + 1)) (hy : ‖y‖ ≤ R) : τ y ≤ R :=
    Real.toNNReal_le_iff_le_coe.2 ((le_abs_self _).trans ((PiLp.norm_apply_le y 0).trans hy))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨W, hWm, hWc, hWa⟩ := exists_continuous_modification_euclidean (P := P)
    (X := fun z => Y (τ z) (ξ z)) (fun z => hm (τ z) (ξ z)) hqR hqa (by
      intro R
      obtain ⟨A, B, hA, hB, ht, hx⟩ := hbound R
      let C : ℝ≥0 := ⟨A + B * (2 * (R : ℝ)) ^ (1 - a), by positivity⟩
      refine ⟨C ^ (q : ℝ), fun y hy z hz => ?_⟩
      have hD : dist y z ≤ 2 * (R : ℝ) := by
        rw [dist_eq_norm, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add hy hz)
      have htD : dist (τ y) (τ z) ≤ dist y z := by simpa using hτ.dist_le_mul y z
      have hxD : dist (ξ y) (ξ z) ≤ dist y z := by simpa using hξ.dist_le_mul y z
      have hb := timeSpace_eLpNorm_bound hq ha ha₁ hA hB
        (ht _ (hτR R z hz) _ (hτR R y hy) (ξ y))
        (hx _ (hτR R z hz) (ξ z) (ξ y)) htD hxD hD
      have hme := ((hm (τ y) (ξ y)).sub (hm (τ z) (ξ z))).aestronglyMeasurable (μ := P)
      have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (q : ℝ≥0))
        (by exact_mod_cast hq.ne') hme
      change (∫⁻ ω, ‖(Y (τ y) (ξ y) - Y (τ z) (ξ z)) ω‖ₑ ^ (q : ℝ) ∂P) ≤ _
      simp only [NNReal.coe_natCast, ENNReal.coe_natCast] at hpow
      rw [← hpow]
      have hb' : eLpNorm (Y (τ y) (ξ y) - Y (τ z) (ξ z)) q P ≤
          (C : ℝ≥0∞) * edist y z ^ a := by
        refine hb.trans_eq ?_
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ha.le,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
        rfl
      refine (ENNReal.rpow_le_rpow hb' (by positivity : 0 ≤ (q : ℝ))).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.coe_rpow_of_nonneg _ (by positivity),
        ← ENNReal.rpow_mul])
  let emb (p : ℝ≥0 × Space d) : Space (d + 1) :=
    WithLp.toLp 2 (Fin.cons (p.1 : ℝ) fun i => p.2 i)
  have hemb : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (Continuous.finCons (NNReal.continuous_coe.comp continuous_fst)
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  refine ⟨fun t x => W (emb (t, x)), hWm.comp (measurable_fst.prodMk (hemb.measurable.comp measurable_snd)),
    fun ω => (hWc ω).comp hemb, fun t x => ?_⟩
  have h₁ : τ (emb (t, x)) = t := by simp [τ, emb]
  have h₂ : ξ (emb (t, x)) = x := by ext i; simp [ξ, emb]
  simpa only [h₁, h₂] using hWa (emb (t, x))

end MatrixChaos.Kolmogorov
