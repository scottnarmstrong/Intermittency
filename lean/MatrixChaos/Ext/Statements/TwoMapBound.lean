module

public import MatrixChaos.Ext.Statements.RandomField
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module

/-! # The increment of a map along a small displacement

The deterministic estimate in Step 1 of the proof of Lemma 3.5. A map `F` which is, on a compact set, a small
multiple of a `C^1` field plus smaller terms is compared at `Y x` and at `x`, where `Y` is close to the
identity. The case where `Y` moves some point too far is included: it costs powers of the displacement, so
that no exceptional event remains.
-/

public section

open Set
open scoped ENNReal

namespace MatrixChaos

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The mean value inequality for the difference from a linear map, in extended norms. -/
private theorem enorm_image_sub_sub_le {f : E → V} {x y : E} {L : E →L[ℝ] V} {C : ℝ≥0∞}
    (hd : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (hC : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - L‖ₑ ≤ C) :
    ‖f y - f x - L (y - x)‖ₑ ≤ C * ‖y - x‖ₑ := by
  by_cases hxy : y - x = 0
  · rw [sub_eq_zero.1 hxy]; simp
  by_cases hC' : C = ∞
  · rw [hC', ENNReal.top_mul (by simpa using hxy)]; exact le_top
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := L) (C := C.toReal)
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => by
      rw [← toReal_enorm]; exact ENNReal.toReal_mono hC' (hC z hz))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal hC',
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- The oscillation over a random distance `ε Q` is controlled by the oscillation over the
deterministic distance `√ε`. -/
private theorem enorm_sub_le_osc_sqrt {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
    {K : Set E} {h : E → V}
    {x z : E} (hx : x ∈ K) (hz : z ∈ K) {ε : ℝ} (hε : 0 < ε) {Q : ℝ≥0∞} (hQ : ‖z - x‖ₑ ≤ ENNReal.ofReal ε * Q) :
    ‖h z - h x‖ₑ ≤ oscOn K (√ε) h + ENNReal.ofReal (2 * √ε) * (Q * supNormOn K h) := by
  by_cases hzx : ‖z - x‖ ≤ √ε
  · exact (enorm_sub_le_oscOn hz hx hzx).trans (le_add_right le_rfl)
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  have h1 : 1 ≤ ENNReal.ofReal (√ε) * Q := by
    have h2 : ENNReal.ofReal (√ε) * 1 ≤ ENNReal.ofReal (√ε) * (ENNReal.ofReal (√ε) * Q) := by
      rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, Real.mul_self_sqrt hε.le]
      refine le_trans ?_ hQ
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (not_le.1 hzx).le
    exact (ENNReal.mul_le_mul_iff_right (by simpa using hs) ENNReal.ofReal_ne_top).1 h2
  refine le_add_left ?_
  calc ‖h z - h x‖ₑ ≤ ‖h z‖ₑ + ‖h x‖ₑ := enorm_sub_le
    _ ≤ 1 * (2 * supNormOn K h) := by
      rw [one_mul, two_mul]; exact add_le_add (enorm_le_supNormOn hz) (enorm_le_supNormOn hx)
    _ ≤ (ENNReal.ofReal (√ε) * Q) * (2 * supNormOn K h) := mul_le_mul_left h1 _
    _ = _ := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring

/-- The part of the bound which comes from displacements inside the compact set `K'`. -/
@[expose] noncomputable def nearBound (K K' : Set E) (ε a b : ℝ) (Y χ ψ ρ d τ : E → E) : ℝ≥0∞ :=
  let Q := supNormOn K fun x => ε⁻¹ • (Y x - x)
  ‖a‖ₑ * ((oscOn K' (√ε) (fderiv ℝ ψ)
      + ENNReal.ofReal (2 * √ε) * (Q * supNormOn K' (fderiv ℝ ψ))) * Q)
    + supNormOn K' (fderiv ℝ ρ) * Q
    + ‖a‖ₑ * (supNormOn K' (fderiv ℝ ψ) * supNormOn K fun x => ε⁻¹ • (Y x - x) - χ x)
    + ‖a - b‖ₑ * (supNormOn K' (fderiv ℝ ψ) * supNormOn K χ)
    + (oscOn K' (√ε) d + ENNReal.ofReal (2 * √ε) * (Q * supNormOn K' d))
    + 2 * supNormOn K' τ

/-- The part of the bound which comes from displacements larger than `r`. -/
@[expose] noncomputable def farBound (K K' : Set E) (ε r b M : ℝ) (Y χ ψ : E → E) : ℝ≥0∞ :=
  let Q := supNormOn K fun x => ε⁻¹ • (Y x - x)
  ENNReal.ofReal ((ε ^ 2)⁻¹ * (2 * M) * (ε / r) ^ 3) * (Q * (Q * Q))
    + ENNReal.ofReal (|b| * (ε / r)) * ((supNormOn K' (fderiv ℝ ψ) * supNormOn K χ) * Q)

variable {K K' : Set E} {ε r a b M : ℝ} {F Y χ ψ ρ d τ : E → E}

private theorem near_estimate (hε : 0 < ε) (hKK' : ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ r → y ∈ K')
    (hF : ∀ x ∈ K', F x = ε • (a • ψ x + ρ x) + ε ^ 2 • (d x + τ x))
    (hψ : ∀ x ∈ K', DifferentiableAt ℝ ψ x) (hρ : ∀ x ∈ K', DifferentiableAt ℝ ρ x)
    {x : E} (hx : x ∈ K) (hr : ‖Y x - x‖ ≤ r) :
    ‖(ε ^ 2)⁻¹ • (F (Y x) - F x) - b • fderiv ℝ ψ x (χ x)‖ₑ
      ≤ nearBound K K' ε a b Y χ ψ ρ d τ := by
  set Q := supNormOn K fun x => ε⁻¹ • (Y x - x) with hQdef
  have hq : ‖ε⁻¹ • (Y x - x)‖ₑ ≤ Q := enorm_le_supNormOn (f := fun x => ε⁻¹ • (Y x - x)) hx
  have hxK' : x ∈ K' := hKK' x hx x (by simpa using (norm_nonneg _).trans hr)
  have hyK' : Y x ∈ K' := hKK' x hx _ hr
  have hseg : ∀ z ∈ segment ℝ x (Y x), z ∈ K' ∧ ‖z - x‖ ≤ ‖Y x - x‖ := by
    intro z hz
    have h := norm_sub_le_of_mem_segment hz
    exact ⟨hKK' x hx z (h.trans hr), h⟩
  have hgQ : ‖Y x - x‖ₑ ≤ ENNReal.ofReal ε * Q := by
    calc ‖Y x - x‖ₑ = ‖ε • (ε⁻¹ • (Y x - x))‖ₑ := by rw [smul_inv_smul₀ hε.ne']
      _ = ENNReal.ofReal ε * ‖ε⁻¹ • (Y x - x)‖ₑ := by
        rw [enorm_smul, Real.enorm_of_nonneg hε.le]
      _ ≤ _ := mul_le_mul_right hq _
  have hscale {v : E} {C : ℝ≥0∞} (h : ‖v‖ₑ ≤ C * ‖Y x - x‖ₑ) : ‖ε⁻¹ • v‖ₑ ≤ C * Q := by
    calc ‖ε⁻¹ • v‖ₑ ≤ ‖ε⁻¹‖ₑ * (C * ‖Y x - x‖ₑ) := by
          rw [enorm_smul]; exact mul_le_mul_right h _
      _ = C * ‖ε⁻¹ • (Y x - x)‖ₑ := by rw [enorm_smul]; ring
      _ ≤ C * Q := mul_le_mul_right hq _
  have h1 : ‖ε⁻¹ • (ψ (Y x) - ψ x - fderiv ℝ ψ x (Y x - x))‖ₑ
      ≤ (oscOn K' (√ε) (fderiv ℝ ψ)
        + ENNReal.ofReal (2 * √ε) * (Q * supNormOn K' (fderiv ℝ ψ))) * Q :=
    hscale (enorm_image_sub_sub_le (fun z hz => hψ z (hseg z hz).1) fun z hz =>
      enorm_sub_le_osc_sqrt hxK' (hseg z hz).1 hε ((enorm_le_iff_norm_le.2 (hseg z hz).2).trans hgQ))
  have h2 : ‖ε⁻¹ • (ρ (Y x) - ρ x)‖ₑ ≤ supNormOn K' (fderiv ℝ ρ) * Q := by
    refine hscale ?_
    have h := enorm_image_sub_sub_le (f := ρ) (L := 0) (C := supNormOn K' (fderiv ℝ ρ))
      (fun z hz => hρ z (hseg z hz).1)
      (fun z hz => by rw [sub_zero]; exact enorm_le_supNormOn (hseg z hz).1)
    simpa using h
  have happ {v : E} {C : ℝ≥0∞} (h : ‖v‖ₑ ≤ C) : ‖fderiv ℝ ψ x v‖ₑ ≤ supNormOn K' (fderiv ℝ ψ) * C :=
    ((fderiv ℝ ψ x).le_opENorm v).trans (mul_le_mul' (enorm_le_supNormOn hxK') h)
  have h3 : ‖fderiv ℝ ψ x (ε⁻¹ • (Y x - x) - χ x)‖ₑ ≤ _ :=
    happ (enorm_le_supNormOn (f := fun x => ε⁻¹ • (Y x - x) - χ x) hx)
  have h4 : ‖fderiv ℝ ψ x (χ x)‖ₑ ≤ _ := happ (enorm_le_supNormOn (f := χ) hx)
  have h5 : ‖d (Y x) - d x‖ₑ ≤ _ := enorm_sub_le_osc_sqrt (h := d) hxK' hyK' hε hgQ
  have h6 : ‖τ (Y x) - τ x‖ₑ ≤ 2 * supNormOn K' τ := by
    rw [two_mul]
    exact enorm_sub_le.trans (add_le_add (enorm_le_supNormOn hyK') (enorm_le_supNormOn hxK'))
  have hid : (ε ^ 2)⁻¹ • (F (Y x) - F x) - b • fderiv ℝ ψ x (χ x)
      = a • (ε⁻¹ • (ψ (Y x) - ψ x - fderiv ℝ ψ x (Y x - x))) + ε⁻¹ • (ρ (Y x) - ρ x)
        + a • fderiv ℝ ψ x (ε⁻¹ • (Y x - x) - χ x) + (a - b) • fderiv ℝ ψ x (χ x)
        + (d (Y x) - d x) + (τ (Y x) - τ x) := by
    rw [hF _ hyK', hF _ hxK', map_sub (fderiv ℝ ψ x) (ε⁻¹ • (Y x - x)) (χ x), map_smul]
    generalize fderiv ℝ ψ x (Y x - x) = u
    match_scalars <;> field_simp <;> ring
  rw [hid]
  have hsm {c : ℝ} {v : E} {C : ℝ≥0∞} (h : ‖v‖ₑ ≤ C) : ‖c • v‖ₑ ≤ ‖c‖ₑ * C := by
    rw [enorm_smul]; exact mul_le_mul_right h _
  exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add
    ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add
      ((enorm_add_le _ _).trans (add_le_add (hsm h1) h2)) (hsm h3))) (hsm h4))) h5)) h6)

private theorem far_estimate (hε : 0 < ε) (hr : 0 < r) (hKK' : K ⊆ K') {x : E} (hx : x ∈ K)
    (hM : ‖F (Y x)‖ ≤ M) (hM' : ‖F x‖ ≤ M) (hfar : r < ‖Y x - x‖) :
    ‖(ε ^ 2)⁻¹ • (F (Y x) - F x) - b • fderiv ℝ ψ x (χ x)‖ₑ
      ≤ farBound K K' ε r b M Y χ ψ := by
  set Q := supNormOn K fun x => ε⁻¹ • (Y x - x) with hQdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hw : 1 ≤ ENNReal.ofReal (ε / r) * Q := by
    have h1 : ENNReal.ofReal (r / ε) ≤ Q := by
      refine le_trans ?_ (enorm_le_supNormOn (f := fun x => ε⁻¹ • (Y x - x)) hx)
      rw [← ofReal_norm, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_inv_mul]
      gcongr
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε / r) * ENNReal.ofReal (r / ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ hr.ne', div_self hε.ne',
            ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_right h1 _
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · calc ‖(ε ^ 2)⁻¹ • (F (Y x) - F x)‖ₑ ≤ ENNReal.ofReal ((ε ^ 2)⁻¹ * (2 * M)) := by
          rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          gcongr
          exact (norm_sub_le _ _).trans (by linarith)
      _ ≤ ENNReal.ofReal ((ε ^ 2)⁻¹ * (2 * M)) * (ENNReal.ofReal (ε / r) * Q) ^ 3 :=
          le_mul_of_one_le_right zero_le (one_le_pow₀ hw)
      _ = _ := by
          rw [ENNReal.ofReal_mul (p := (ε ^ 2)⁻¹ * (2 * M)) (by positivity),
            ENNReal.ofReal_pow (by positivity)]
          ring
  · calc ‖b • fderiv ℝ ψ x (χ x)‖ₑ
          ≤ ENNReal.ofReal |b| * (supNormOn K' (fderiv ℝ ψ) * supNormOn K χ) := by
          rw [enorm_smul, ← ofReal_norm, Real.norm_eq_abs]
          exact mul_le_mul_right (((fderiv ℝ ψ x).le_opENorm _).trans
            (mul_le_mul' (enorm_le_supNormOn (hKK' hx)) (enorm_le_supNormOn hx))) _
      _ ≤ ENNReal.ofReal |b| * (supNormOn K' (fderiv ℝ ψ) * supNormOn K χ)
            * (ENNReal.ofReal (ε / r) * Q) := le_mul_of_one_le_right zero_le hw
      _ = _ := by rw [ENNReal.ofReal_mul (abs_nonneg b)]; ring

/-- **The increment of a map along a displacement.** If `F = ε (a ψ + ρ) + ε² (d + τ)` near `K` then
`ε⁻² (F ∘ Y - F)` differs from `b Dψ χ` on `K` by at most the sum of `nearBound` and `farBound`. -/
theorem supNormOn_increment_le (hε : 0 < ε) (hr : 0 < r)
    (hKK' : ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ r → y ∈ K')
    (hF : ∀ x ∈ K', F x = ε • (a • ψ x + ρ x) + ε ^ 2 • (d x + τ x))
    (hψ : ∀ x ∈ K', DifferentiableAt ℝ ψ x) (hρ : ∀ x ∈ K', DifferentiableAt ℝ ρ x)
    (hM : ∀ x ∈ K, ‖F (Y x)‖ ≤ M) (hM' : ∀ x ∈ K, ‖F x‖ ≤ M) :
    supNormOn K (fun x => (ε ^ 2)⁻¹ • (F (Y x) - F x) - b • fderiv ℝ ψ x (χ x))
      ≤ nearBound K K' ε a b Y χ ψ ρ d τ + farBound K K' ε r b M Y χ ψ := by
  refine supNormOn_le fun x hx => ?_
  rcases le_or_gt ‖Y x - x‖ r with h | h
  · exact (near_estimate hε hKK' hF hψ hρ hx h).trans (le_add_right le_rfl)
  · exact (far_estimate hε hr (fun x hx => hKK' x hx x (by simpa using hr.le)) hx (hM x hx) (hM' x hx)
      h).trans (le_add_left le_rfl)

end MatrixChaos
