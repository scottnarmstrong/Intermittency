module

public import MatrixChaos.Separable.Smooth.Version.DerivativeNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Uniform derivative moments under polynomial operations

Finite sums and products preserve uniform bounds of all derivative moments.
The product estimate uses the derivative Leibniz bound and Hölder with twice
the requested exponent.
-/

public section

open MeasureTheory Filter
open scoped ENNReal ContDiff Topology

namespace MatrixChaos.Smooth

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem eLpNorm_le_of_spatial_rpow_bound {f : Ω → ℝ} {q C : ℝ} (hq : 0 < q)
    (hm : AEStronglyMeasurable f P) (hi : Integrable (fun w => ‖f w‖ ^ q) P)
    (hC : integral P (fun w => ‖f w‖ ^ q) ≤ C) :
    eLpNorm f (ENNReal.ofReal q) P ≤ ENNReal.ofReal C ^ (1 / q) := by
  have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hpT := ENNReal.ofReal_ne_top (r := q)
  have he := ENNReal.toReal_ofReal hq.le
  have hf := (integrable_norm_rpow_iff hm hp0 hpT).1 (by rwa [he])
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hpT, he, ← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
  simpa only [one_div] using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hC)
    (show 0 ≤ q⁻¹ by positivity)

omit [IsProbabilityMeasure P] in
theorem spatial_rpow_integrable_integral_le {f : Ω → ℝ} {q : ℝ} (hq : 0 < q)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (h : eLpNorm f (ENNReal.ofReal q) P ≤ C) :
    Integrable (fun w => ‖f w‖ ^ q) P ∧ integral P (fun w => ‖f w‖ ^ q) ≤ C.toReal ^ q := by
  have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hpT := ENNReal.ofReal_ne_top (r := q)
  have he := ENNReal.toReal_ofReal hq.le
  have hf : MemLp f (ENNReal.ofReal q) P := memLp_iff.mpr (h.trans_lt hC)
  have hi := hf.integrable_norm_rpow hp0 hpT
  rw [he] at hi
  refine ⟨hi, ?_⟩
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hpT, he] at h
  have hle := ENNReal.toReal_mono hC.ne h
  have hnon : 0 ≤ integral P (fun w => ‖f w‖ ^ q) :=
    integral_nonneg fun w => Real.rpow_nonneg (norm_nonneg (f w)) q
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnon _)] at hle
  rw [← one_div q] at hle
  have hb := Real.rpow_le_rpow (Real.rpow_nonneg hnon (1 / q)) hle hq.le
  rwa [← Real.rpow_mul hnon, one_div_mul_cancel (ne_of_gt hq), Real.rpow_one] at hb

omit [IsProbabilityMeasure P] in
/-- A pointwise sum of nonnegative random bounds gives the corresponding sum of (L^q) bounds. -/
theorem eLpNorm_le_spatial_finsetSum {ι : Type*} {s : Finset ι}
    {f : Ω → ℝ} {g : ι → Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable f P)
    (hle : ∀ w, ‖f w‖ ≤ ∑ i ∈ s, g i w) :
    eLpNorm f p P ≤ ∑ i ∈ s, eLpNorm (g i) p P := by
  apply (eLpNorm_mono_ae_real hm (.of_forall hle)).trans
  have he : (fun w => ∑ i ∈ s, g i w) = ∑ i ∈ s, g i :=
    funext fun w => (Finset.sum_apply w s g).symm
  rw [he]
  exact eLpNorm_sum_le hp

variable {d : ℕ} {I : Type*} {T : Set I}

private theorem holder_spatial_double {q : ℝ} (hq : 0 < q) :
    (ENNReal.ofReal (2 * q)).HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal q) := by
  apply Real.HolderTriple.ennrealOfReal
  refine ⟨?_, by positivity, by positivity⟩
  field_simp
  ring

omit [IsProbabilityMeasure P] in
/-- Uniform (L^q) bounds for derivatives of a finite sum. -/
theorem eLpNorm_iteratedFDeriv_spatial_sum {ι : Type*} (s : Finset ι)
    {f : ι → I → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ∀ i ∈ s, ∀ t, Measurable (Function.uncurry (f i t)))
    (hs : ∀ i ∈ s, ∀ t w, ContDiff ℝ ∞ (f i t w)) (n : ℕ) (q : ℝ) (hq : 1 ≤ q)
    (hb : ∀ i ∈ s, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ n (f i t w) x‖) (ENNReal.ofReal q) P ≤ C) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => ∑ i ∈ s, f i t w y) x‖)
        (ENNReal.ofReal q) P ≤ C := by
  classical
  choose C hC hbound using hb
  let c (i : ι) := if hi : i ∈ s then C i hi else 0
  have hc : ∀ i ∈ s, c i < ⊤ := fun i hi => by simpa only [c, dite_eq_left hi] using hC i hi
  refine ⟨∑ i ∈ s, c i, ENNReal.sum_lt_top.mpr fun i hi => hc i hi, fun t ht x => ?_⟩
  have hms : Measurable (Function.uncurry fun w y => ∑ i ∈ s, f i t w y) :=
    Finset.measurable_sum _ fun i hi => hm i hi t
  have hss (w : Ω) : ContDiff ℝ ∞ fun y => ∑ i ∈ s, f i t w y :=
    ContDiff.sum fun i hi => hs i hi t w
  refine (eLpNorm_le_spatial_finsetSum (P := P) (s := s)
    (f := fun w => ‖iteratedFDeriv ℝ n (fun y => ∑ i ∈ s, f i t w y) x‖)
    (g := fun i w => ‖iteratedFDeriv ℝ n (f i t w) x‖) (p := ENNReal.ofReal q)
    (by simpa using ENNReal.ofReal_le_ofReal hq)
    (measurable_norm_iteratedFDeriv_spatial hms hss n x).aestronglyMeasurable
    ?_).trans (Finset.sum_le_sum fun i hi => ?_)
  · intro w
    rw [Real.norm_of_nonneg (norm_nonneg _), iteratedFDeriv_fun_sum_apply (fun i hi => (hs i hi t w).contDiffAt.of_le (by simp))]
    exact norm_sum_le _ _
  · simpa only [c, dite_eq_left hi] using hbound i hi t ht x

omit [IsProbabilityMeasure P] in
/-- The uniform derivative moment bound for a product, from bounds on its factors. -/
theorem eLpNorm_iteratedFDeriv_spatial_mul
    {f g : I → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfm : ∀ t, Measurable (Function.uncurry (f t))) (hgm : ∀ t, Measurable (Function.uncurry (g t)))
    (hf : ∀ t w, ContDiff ℝ ∞ (f t w)) (hg : ∀ t w, ContDiff ℝ ∞ (g t w))
    (n : ℕ) (q : ℝ) (hq : 1 ≤ q)
    (hfbound : ∀ k : ℕ, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ k (f t w) x‖) (ENNReal.ofReal (2 * q)) P ≤ C)
    (hgbound : ∀ k : ℕ, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ k (g t w) x‖) (ENNReal.ofReal (2 * q)) P ≤ C) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => f t w y * g t w y) x‖)
        (ENNReal.ofReal q) P ≤ C := by
  choose A hA hAf using hfbound
  choose B hB hBg using hgbound
  let c (k : ℕ) : ℝ≥0∞ := (n.choose k : ℝ≥0∞) * (A k * B (n - k))
  have hc (k : ℕ) : c k < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (hA k) (hB (n - k)))
  refine ⟨∑ k ∈ Finset.range (n + 1), c k, ENNReal.sum_lt_top.mpr fun k _ => hc k, fun t ht x => ?_⟩
  have hm : Measurable (Function.uncurry fun w y => f t w y * g t w y) := (hfm t).mul (hgm t)
  let a (k : ℕ) (w : Ω) := ‖iteratedFDeriv ℝ k (f t w) x‖
  let b (k : ℕ) (w : Ω) := ‖iteratedFDeriv ℝ k (g t w) x‖
  have hma (k) : Measurable (a k) := measurable_norm_iteratedFDeriv_spatial (hfm t) (hf t) k x
  have hmb (k) : Measurable (b k) := measurable_norm_iteratedFDeriv_spatial (hgm t) (hg t) k x
  refine (eLpNorm_le_spatial_finsetSum (P := P) (s := Finset.range (n + 1))
    (f := fun w => ‖iteratedFDeriv ℝ n (fun y => f t w y * g t w y) x‖)
    (g := fun k w => (n.choose k : ℝ) * (a k w * b (n - k) w)) (p := ENNReal.ofReal q)
    (by simpa using ENNReal.ofReal_le_ofReal hq)
    (measurable_norm_iteratedFDeriv_spatial hm (fun w => (hf t w).mul (hg t w)) n x).aestronglyMeasurable
    ?_).trans (Finset.sum_le_sum fun k _ => ?_)
  · intro w
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [a, b, mul_assoc] using norm_iteratedFDeriv_mul_le (hf t w) (hg t w) x
      (show (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
  · let _ := holder_spatial_double (show 0 < q by linarith)
    have hmul := eLpNorm_smul_le_mul_eLpNorm (μ := P) (p := ENNReal.ofReal (2 * q))
      (q := ENNReal.ofReal (2 * q)) (r := ENNReal.ofReal q)
      (hma k).aestronglyMeasurable (hmb (n - k)).aestronglyMeasurable
    have he : (fun w => (n.choose k : ℝ) * (a k w * b (n - k) w)) =
        (n.choose k : ℝ) • (a k • b (n - k)) := rfl
    rw [he, eLpNorm_const_smul]
    simp only [c, Real.enorm_natCast]
    gcongr
    exact hmul.trans (mul_le_mul' (hAf k t ht x) (hBg (n - k) t ht x))

/-- Uniform moments for a spatially constant field. -/
theorem eLpNorm_iteratedFDeriv_spatial_const (a : I → ℝ) {B : ℝ≥0∞} (hB : B < ⊤)
    (ha : ∀ t ∈ T, ‖a t‖ₑ ≤ B) (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x : EuclideanSpace ℝ (Fin d),
      eLpNorm (fun _ : Ω => ‖iteratedFDeriv ℝ n (fun _ : EuclideanSpace ℝ (Fin d) => a t) x‖)
        (ENNReal.ofReal q) P ≤ C := by
  refine ⟨B, hB, fun t ht x => ?_⟩
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
      (IsProbabilityMeasure.ne_zero P)]
    simpa using ha t ht
  | succ n =>
    simp only [iteratedFDeriv_succ_const]
    rw [eLpNorm_const _ (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) (IsProbabilityMeasure.ne_zero P)]
    simp

/-- Uniform moments for the derivatives of a finite product of scalar fields. -/
theorem eLpNorm_iteratedFDeriv_spatial_prod {ι : Type*} (s : Finset ι)
    {f : ι → I → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ∀ i ∈ s, ∀ t, Measurable (Function.uncurry (f i t)))
    (hs : ∀ i ∈ s, ∀ t w, ContDiff ℝ ∞ (f i t w))
    (hb : ∀ i ∈ s, ∀ (k : ℕ) (q : ℝ), 1 ≤ q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ k (f i t w) x‖) (ENNReal.ofReal q) P ≤ C)
    (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ T, ∀ x,
      eLpNorm (fun w => ‖iteratedFDeriv ℝ n (fun y => ∏ i ∈ s, f i t w y) x‖)
        (ENNReal.ofReal q) P ≤ C := by
  classical
  induction s using Finset.induction_on generalizing n q with
  | empty =>
    simpa only [Finset.prod_empty] using eLpNorm_iteratedFDeriv_spatial_const
      (P := P) (d := d) (T := T) (fun _ => 1) (B := 1) ENNReal.one_lt_top (by simp) n q hq
  | @insert i s hi ih =>
    let g (t : I) (w : Ω) (x : Space d) := ∏ j ∈ s, f j t w x
    have hms (t : I) : Measurable (Function.uncurry (g t)) :=
      Finset.measurable_prod _ fun j hj => hm j (Finset.mem_insert_of_mem hj) t
    have hss (t : I) (w : Ω) : ContDiff ℝ ∞ (g t w) :=
      contDiff_prod fun j hj => hs j (Finset.mem_insert_of_mem hj) t w
    simpa only [Finset.prod_insert hi, g] using eLpNorm_iteratedFDeriv_spatial_mul
      (hm i (Finset.mem_insert_self _ _)) hms (hs i (Finset.mem_insert_self _ _)) hss n q hq
      (fun k => hb i (Finset.mem_insert_self _ _) k _ (by linarith))
      (fun k => ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
        (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj)) k (2 * q) (by linarith))

end MatrixChaos.Smooth
