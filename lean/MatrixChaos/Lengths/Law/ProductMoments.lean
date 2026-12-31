module

public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.IdentDistrib
import MatrixChaos.Lengths.Gen.Moments
import MatrixChaos.Lengths.Law.Frames
import MatrixChaos.Lengths.Law.RealLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-! # Moments under independent matrix multiplication -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Lengths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d k : ℕ}

omit [IsProbabilityMeasure P] in
private theorem identDistrib_wedgeNorm_rpow_of_frame
    {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ R ∈ orthogonalGroup (Fin d) ℝ,
      IdentDistrib (fun ω => R * A ω * Rᵀ) A P P)
    (hkd : k ≤ d) {e v : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0)
    (hv : ∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) (p : ℝ) :
    IdentDistrib (fun ω => wedgeNorm (fun a => A ω *ᵥ v a) ^ p)
      (fun ω => wedgeNorm (fun a => A ω *ᵥ e a) ^ p) P P := by
  obtain ⟨R, hR, hRe⟩ := exists_orthogonal_mulVec_frame hkd hv he
  have hRt : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 hR
  have hl := (hA R hR).comp (measurable_wedgeNorm_rpow_mulVec e p)
  refine (IdentDistrib.of_ae_eq hl.aemeasurable_fst (Filter.Eventually.of_forall fun ω => ?_)).symm.trans hl
  change wedgeNorm (fun a => (R * A ω * Rᵀ) *ᵥ e a) ^ p = _
  have h (a : Fin k) : (R * A ω * Rᵀ) *ᵥ e a = R *ᵥ (A ω *ᵥ v a) := by
    rw [← hRe, mulVec_mulVec, Matrix.mul_assoc (R * A ω) Rᵀ, hRt, Matrix.mul_one,
      ← mulVec_mulVec]
  simp only [h, wedgeNorm_orthogonal_mulVec _ hR]

private theorem lintegral_wedgeNorm_rpow_mul
    {A B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ R ∈ orthogonalGroup (Fin d) ℝ,
      IdentDistrib (fun ω => R * A ω * Rᵀ) A P P)
    (hBm : AEMeasurable B P) (hAB : IndepFun A B P) (hBu : ∀ᵐ ω ∂P, IsUnit (B ω).det)
    (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => (A ω * B ω) *ᵥ e a) ^ p) ∂P) =
      (∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => A ω *ᵥ e a) ^ p) ∂P) *
        (∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => B ω *ᵥ e a) ^ p) ∂P) := by
  let V := fun M : Matrix (Fin d) (Fin d) ℝ => ENNReal.ofReal (wedgeNorm (fun a => M *ᵥ e a) ^ p)
  have hV : Measurable V := ENNReal.measurable_ofReal.comp (measurable_wedgeNorm_rpow_mulVec e p)
  have hAm := (hA _ (show (1 : Matrix (Fin d) (Fin d) ℝ) ∈ _ by rw [mem_orthogonalGroup_iff]; simp)).aemeasurable_snd
  let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hVm : Measurable (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      V (z.2 * z.1)) := hV.comp (continuous_snd.matrix_mul continuous_fst).measurable
  let c := ∫⁻ ω, V (A ω) ∂P
  change (∫⁻ ω, V (A ω * B ω) ∂P) = c * ∫⁻ ω, V (B ω) ∂P
  have hmap := hAB.symm.map_prod_eq_prod_map_map hBm hAm
  calc
    _ = ∫⁻ z, V (z.2 * z.1) ∂(P.map B).prod (P.map A) := by
      rw [← hmap, lintegral_map' hVm.aemeasurable (hBm.prodMk hAm)]
    _ = ∫⁻ b, ∫⁻ a, V (a * b) ∂P.map A ∂P.map B := lintegral_prod _ hVm.aemeasurable
    _ = ∫⁻ ω, ∫⁻ a, V (a * B ω) ∂P.map A ∂P := by
      rw [lintegral_map' hVm.lintegral_prod_right'.aemeasurable hBm]
    _ = ∫⁻ ω, c * V (B ω) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hBu] with ω hω
      obtain ⟨v, hv, hratio⟩ := exists_frame_wedgeNorm_mul (B ω) hω he
      let W := fun M : Matrix (Fin d) (Fin d) ℝ =>
        ENNReal.ofReal (wedgeNorm (fun a => M *ᵥ v a) ^ p)
      have hW : Measurable W :=
        ENNReal.measurable_ofReal.comp (measurable_wedgeNorm_rpow_mulVec v p)
      have hVW (M : Matrix (Fin d) (Fin d) ℝ) : V (M * B ω) = W M * V (B ω) := by
        dsimp only [V, W]
        have h₁ : 0 ≤ wedgeNorm (fun a => M *ᵥ v a) := Real.sqrt_nonneg _
        have h₂ : 0 ≤ wedgeNorm (fun a => B ω *ᵥ e a) := Real.sqrt_nonneg _
        rw [hratio, Real.mul_rpow h₁ h₂, ENNReal.ofReal_mul (Real.rpow_nonneg h₁ _)]
      simp_rw [hVW]
      rw [lintegral_mul_const _ hW, lintegral_map' hW.aemeasurable hAm]
      exact congrArg (· * V (B ω))
        ((identDistrib_wedgeNorm_rpow_of_frame hA hkd he hv p).comp ENNReal.measurable_ofReal).lintegral_eq
    _ = _ := lintegral_const_mul'' _ (hV.comp_aemeasurable hBm)

/-- An independent left factor with orthogonally invariant law multiplies volume moments
by its moment on the original frame. This holds for extended nonnegative moments. -/
theorem lintegral_wedgeNorm_rpow_restart
    {A B X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ R ∈ orthogonalGroup (Fin d) ℝ,
      IdentDistrib (fun ω => R * A ω * Rᵀ) A P P)
    (hAB : IndepFun A B P) (hBu : ∀ᵐ ω ∂P, IsUnit (B ω).det)
    (hX : X =ᵐ[P] fun ω => A ω * B ω) (hY : IdentDistrib A Y P P)
    (hBm : AEMeasurable B P) (hkd : k ≤ d) {e : Fin k → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (p : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => X ω *ᵥ e a) ^ p) ∂P) =
      (∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => Y ω *ᵥ e a) ^ p) ∂P) *
        (∫⁻ ω, ENNReal.ofReal (wedgeNorm (fun a => B ω *ᵥ e a) ^ p) ∂P) := by
  rw [lintegral_congr_ae (hX.mono fun ω hω => by rw [hω]),
    lintegral_wedgeNorm_rpow_mul hA hBm hAB hBu hkd he p]
  exact congrArg (· * _) ((hY.comp (measurable_wedgeNorm_rpow_mulVec e p)).comp
    ENNReal.measurable_ofReal).lintegral_eq

omit [IsProbabilityMeasure P] in
/-- A nonnegative observable whose extended moments multiply in time, with finite moments
and a first-order expansion near zero, has finite exponential moments at every time. -/
theorem integrable_eq_exp_of_lintegral_mul {Z : ℝ≥0 → Ω → ℝ} {a C : ℝ}
    (hZ : ∀ t, AEMeasurable (Z t) P) (hnn : ∀ t ω, 0 ≤ Z t ω)
    (hmul : ∀ s t,
      (∫⁻ ω, ENNReal.ofReal (Z (s + t) ω) ∂P) =
        (∫⁻ ω, ENNReal.ofReal (Z s ω) ∂P) * (∫⁻ ω, ENNReal.ofReal (Z t ω) ∂P))
    (hsmall : ∀ t : ℝ≥0, t ≤ 1 → Integrable (Z t) P ∧
      |(∫ ω, Z t ω ∂P) - 1 - (t : ℝ) * a| ≤ C * (t : ℝ) ^ (3 / 2 : ℝ))
    (t : ℝ≥0) : Integrable (Z t) P ∧ (∫ ω, Z t ω ∂P) = Real.exp (a * t) := by
  let f := fun t => ∫⁻ ω, ENNReal.ofReal (Z t ω) ∂P
  have hfin (x : ℝ≥0) : f x < ∞ := by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    let N := n + 1
    let y := x / (N : ℝ≥0)
    have hNy : (N : ℝ≥0) * y = x := mul_div_cancel₀ _ (by positivity)
    have hy : y ≤ 1 := (div_le_iff₀ (by positivity : 0 < (N : ℝ≥0))).2
      (by simpa only [one_mul] using hn.trans (Nat.cast_le.mpr n.le_succ))
    have hsmallFin (u : ℝ≥0) (hu : u ≤ 1) : f u < ∞ := by
      dsimp only [f]
      rw [← ofReal_integral_eq_lintegral_ofReal (hsmall u hu).1
        (Filter.Eventually.of_forall (hnn u))]
      exact ENNReal.ofReal_lt_top
    have H (j : ℕ) : f (j • y) < ∞ := by
      induction j with
      | zero => simpa only [zero_nsmul] using hsmallFin 0 zero_le_one
      | succ j ih =>
        rw [succ_nsmul, show f (j • y + y) = f (j • y) * f y from hmul _ _]
        exact ENNReal.mul_lt_top ih (hsmallFin y hy)
    simpa only [nsmul_eq_mul, hNy] using H N
  have hI (x : ℝ≥0) : Integrable (Z x) P := by
    refine ⟨(hZ x).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal (hnn x _)] using hfin x
  have hf (x : ℝ≥0) : (∫ ω, Z x ω ∂P) = (f x).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hnn x))
      (hZ x).aestronglyMeasurable]
  refine ⟨hI t, eq_exp_of_mul_and_small_time (fun s t => ?_) (fun x hx => (hsmall x hx).2) t⟩
  rw [hf (s + t), hf s, hf t, show f (s + t) = f s * f t from hmul s t, ENNReal.toReal_mul]

end MatrixChaos.Lengths
