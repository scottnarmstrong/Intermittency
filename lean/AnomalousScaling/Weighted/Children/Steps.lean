module

public import AnomalousScaling.Root.Algebra.Calculus
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Recursion.ChildMoment
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Steps of the insertion at the children

The self-contained steps of the proof of AZ Proposition p.wt.children
(`sections/08-weighted.tex:717-735`): a measurable majorant of `Y` carrying the expansions at all
children, the three integrals at one child, the bound of the weight of the recursion, the
first-moment bound and the final arithmetic of the constants.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The finitely many expansions of `Y` have a common measurable majorant of `Y`. -/
theorem wtChildren_majorant {Ω Atom J : Type*} [Finite J] {m : MeasurableSpace Ω}
    {μ : @Measure Ω m} {out : J → MeasurableSpace Ω} (hout : ∀ j, out j ≤ m)
    {cnt : J → Ω → ℝ≥0∞} {err : J → Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    {ι : J → Type*} [∀ j, Countable (ι j)]
    (E : ∀ j, Expansion (m := m) (ι j) μ (out j) (cnt j) (err j) Y)
    (hZ : ∀ j α, Measurable[m] (((E j).index α).eval (cnt j) (err j))) :
    ∃ Yh : Ω → ℝ≥0∞, Measurable[m] Yh ∧ (∀ᵐ ω ∂μ, Y ω ≤ Yh ω) ∧
      ∀ j ω, Yh ω ≤ ∑' α, (E j).coeff α ω * ((E j).index α).eval (cnt j) (err j) ω := by
  refine ⟨fun ω ↦ ⨅ j, ∑' α, (E j).coeff α ω * ((E j).index α).eval (cnt j) (err j) ω, ?_, ?_,
    fun j ω ↦ iInf_le (fun j ↦ ∑' α, (E j).coeff α ω *
      ((E j).index α).eval (cnt j) (err j) ω) j⟩
  · exact Measurable.iInf fun j ↦ Measurable.tsum fun α ↦
      (((E j).measurable_coeff α).mono (hout j) le_rfl).mul (hZ j α)
  · exact (ae_all_iff.2 fun j ↦ (E j).dominates).mono fun ω hω ↦ le_iInf hω

/-- `E Y ≤ 𝔫_{8p}(Y)` when the pure factors satisfy `‖Y^ι‖_{4p} ≤ 𝔱(ι)` (`08:735`). -/
theorem wtChildren_lintegral_le_norm_of_one_le {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {out : MeasurableSpace Ω}
    (hout : out ≤ m) {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion (m := m) ι μ out cnt err Y)
    (hZ : ∀ α, Measurable[m] ((E.index α).eval cnt err)) {CX : ℝ} {ρ : ℕ → ℝ≥0∞} {p : ℝ}
    (hp : 1 ≤ p)
    (hmom : ∀ α, eLpNorm ((E.index α).eval cnt err) (ENNReal.ofReal (4 * p)) μ ≤
      (E.index α).profile CX ρ) :
    ∫⁻ ω, Y ω ∂μ ≤ E.norm CX ρ (ENNReal.ofReal (8 * p)) := by
  have hF : ∀ α, Measurable[m] (E.coeff α) := fun α ↦ (E.measurable_coeff α).mono hout le_rfl
  refine (lintegral_mono_ae E.dominates).trans ?_
  rw [lintegral_tsum (f := fun α ω ↦ E.coeff α ω * (E.index α).eval cnt err ω)
    fun α ↦ ((hF α).mul (hZ α)).aemeasurable]
  refine ENNReal.tsum_le_tsum fun α ↦ ?_
  have h2 : ∀ f : Ω → ℝ≥0∞, Measurable[m] f → ∀ q : ℝ, 2 ≤ q →
      (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ eLpNorm f (ENNReal.ofReal q) μ := fun f hf q hq ↦ by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (p := 2) (q := ENNReal.ofReal q) (f := f)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hq)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofNat] at h
    simpa only [enorm_eq_self] using h
  refine (@ENNReal.lintegral_mul_le_Lp_mul_Lq Ω m μ 2 2 Real.HolderConjugate.two_two _ _
    (hF α).aemeasurable (hZ α).aemeasurable).trans ?_
  rw [mul_comm ((E.index α).profile CX ρ)]
  exact mul_le_mul' (h2 _ (hF α) (8 * p) (by linarith only [hp]))
    ((h2 _ (hZ α) (4 * p) (by linarith only [hp])).trans (hmom α))

/-- The three integrals at one child (`08:727-731`): `Y` itself, `Y` times the outside weight `Z`,
and `Y` times `P = Π_v`, each bounded by the tree estimate `hchild` of the child. -/
theorem wtChildren_three_of_one_le {Ω Atom : Type*} {ι κ : Type} [Countable ι] [Countable κ]
    {m : MeasurableSpace Ω} {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
    {out : MeasurableSpace Ω} (hout : out ≤ m) {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞}
    {Y Z P B : Ω → ℝ≥0∞} (F : Expansion (m := m) ι μ out cnt err Y)
    (G : Expansion (m := m) κ μ out cnt err P) {CX p : ℝ} (hp : 1 ≤ p) {ρ : ℕ → ℝ≥0∞}
    {N D aStar : ℕ} {Mb K : ℝ≥0∞}
    (hF : ∀ α, (F.index α).factors.length + 3 * N ≤ D ∧ (F.index α).rate ≤ aStar)
    (hFr : ∀ α, ∀ k ∈ (F.index α).factors, k.2 = 0)
    (hFn : F.norm CX ρ (ENNReal.ofReal (8 * p)) ≤ Mb)
    (hG : ∀ β, (G.index β).Admissible (3 * N) 0)
    (hGn : G.norm CX ρ (ENNReal.ofReal (8 * p)) ≤ 1)
    (hZ : Measurable[out] Z) (hZn : eLpNorm Z (ENNReal.ofReal (8 * p)) μ ≤ 1)
    (hchild : ∀ (Y' : Ω → ℝ≥0∞) (κ' : Type) [Countable κ']
      (F' : Expansion (m := m) κ' μ out cnt err Y'),
      (∀ α, (F'.index α).factors.length ≤ D ∧ (F'.index α).rate ≤ aStar) →
      F'.norm CX ρ (ENNReal.ofReal (4 * p)) ≤ Mb → ∫⁻ ω, Y' ω ^ p * B ω ∂μ ≤ K) :
    ∫⁻ ω, Y ω ^ p * B ω ∂μ ≤ K ∧ ∫⁻ ω, (Z ω * Y ω) ^ p * B ω ∂μ ≤ K ∧
      ∫⁻ ω, (Y ω * P ω) ^ p * B ω ∂μ ≤ K := by
  have hF' : ∀ α, (F.index α).factors.length ≤ D ∧ (F.index α).rate ≤ aStar :=
    fun α ↦ ⟨(Nat.le_add_right _ _).trans (hF α).1, (hF α).2⟩
  refine ⟨hchild Y _ F hF' ((F.norm_mono CX ρ
    (ENNReal.ofReal_le_ofReal (by linarith only [hp]))).trans hFn),
    hchild _ _ (F.mulOutside hZ) hF' ?_, hchild _ _ (F.mul G le_rfl le_rfl) (fun α ↦ ?_) ?_⟩
  · have : ENNReal.HolderTriple (ENNReal.ofReal (8 * p)) (ENNReal.ofReal (8 * p))
        (ENNReal.ofReal (4 * p)) := ⟨by
      rw [show 8 * p = 2 * (4 * p) by ring, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]⟩
    refine (F.norm_mulOutside_le hZ hout CX ρ (p := ENNReal.ofReal (8 * p))
      (q := ENNReal.ofReal (8 * p)) (r := ENNReal.ofReal (4 * p))
      (ENNReal.ofReal_pos.2 (by linarith only [hp])) ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top).trans ?_
    exact (mul_le_mul' hZn hFn).trans_eq (one_mul _)
  · have hadm := F.admissible_mul G le_rfl le_rfl (D := D) (aStar := aStar) (i := α.1)
      (j := α.2) ((Nat.add_le_add_left (hG α.2).1 _).trans (hF α.1).1)
      (by rw [Nat.le_zero.1 (hG α.2).2.1, add_zero]; exact (hF α.1).2) (hFr α.1) (hG α.2).2.2
    exact ⟨hadm.1, hadm.2.1⟩
  · have e8 : 2 * ENNReal.ofReal (4 * p) = ENNReal.ofReal (8 * p) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      ring_nf
    refine (F.norm_mul_le G le_rfl le_rfl hout CX ρ
      (ENNReal.one_le_ofReal.2 (by linarith only [hp])) ENNReal.ofReal_ne_top).trans ?_
    rw [e8]
    exact (mul_le_mul' hFn hGn).trans_eq (mul_one _)

/-- The weight `υ` of (e.wt.recursion) at a child of `V`, with `top = m_b` the scale of `V`, is at
most `3 C` plus the outside weight of the shells above `V` plus `Π_v` (`08:721-725`). -/
theorem wtChildren_recursionWeight_le {d : ℕ} [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    {γ cstar cT cb Cex Cδ : ℝ} (hcT : 0 ≤ cT) (hcb : 0 < cb) (hCex : 0 ≤ Cex) (hCδ : 1 ≤ Cδ)
    (N : ℕ) {h : ℕ} (hh : 1 ≤ h) (V v : Window d) (ω : ℤ → ShellField d) :
    ENNReal.ofReal (recursionWeight ν σbar γ cstar cT cb
        (Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹)) h V.scale V v ω) ≤
      ENNReal.ofReal (3 * Cex) +
        ENNReal.ofReal (badConstant d h) *
          {ω | thetaOne cT cstar γ h / 2 < windowShellSum γ V.scale v ω}.indicator
            (fun _ ↦ 1) ω +
        ENNReal.ofReal (badPolynomial ν σbar cb N h v ω) := by
  classical
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hx : windowShellSum γ V.scale V ω = 0 := by
    rw [windowShellSum, Finset.Ioc_self, Finset.sum_empty]
  have hθ0 : 0 ≤ thetaOne cT cstar γ h := by
    unfold thetaOne
    positivity
  have hε3 : Cex * ((3 : ℝ) ^ (-((h : ℝ) / 4)) + (h : ℝ)⁻¹ + Cδ⁻¹) ≤ 3 * Cex := by
    have h1 : (3 : ℝ) ^ (-((h : ℝ) / 4)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
    rw [mul_comm 3]
    refine mul_le_mul_of_nonneg_left ?_ hCex
    linarith only [h1, inv_le_one_of_one_le₀ hh1, inv_le_one_of_one_le₀ hCδ]
  have hP := indicator_badEvent_le_badPolynomial ν σbar hcb N (h := h) hh v ω
  have hυ : ∀ ε : ℝ, recursionWeight ν σbar γ cstar cT cb ε h V.scale V v ω =
      ε + (if thetaOne cT cstar γ h / 2 < windowShellSum γ V.scale v ω
          then badConstant d h else 0) +
        (badEvent ν σbar cb h v).indicator (fun _ ↦ badConstant d h) ω := fun ε ↦ by
    simp only [recursionWeight, hx, gt_iff_lt, not_lt.2 hθ0, ite_false, zero_add,
      Set.indicator_apply, mul_add, mul_ite, mul_one, mul_zero, add_assoc]
  rw [hυ]
  refine (ENNReal.ofReal_add_le).trans (add_le_add ((ENNReal.ofReal_add_le).trans
    (add_le_add (ENNReal.ofReal_le_ofReal hε3) (le_of_eq ?_))) (ENNReal.ofReal_le_ofReal hP))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split <;> simp

/-- The arithmetic of the constants at the end of the proof. -/
theorem wtChildren_constants {a A T Mb CM C p : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hMb : 0 ≤ Mb) (hCM : 0 ≤ CM) (hp : 0 < p) (hC : a * A * (9 * T) * CM ≤ C)
    {Mm S : ℝ≥0∞} (hMS : Mm ≤ ENNReal.ofReal (CM ^ p) * S) :
    ENNReal.ofReal (a ^ p) *
        (ENNReal.ofReal A * (9 * (ENNReal.ofReal T * Mm ^ (1 / p)) * ENNReal.ofReal Mb)) ^ p ≤
      ENNReal.ofReal (C * Mb) ^ p * S := by
  set q : ℝ≥0∞ := ENNReal.ofReal a *
    (ENNReal.ofReal A * (9 * ENNReal.ofReal T * ENNReal.ofReal Mb)) with hq
  have e1 : ENNReal.ofReal a *
      (ENNReal.ofReal A * (9 * (ENNReal.ofReal T * Mm ^ (1 / p)) * ENNReal.ofReal Mb)) =
      q * Mm ^ (1 / p) := by
    rw [hq]
    ring
  have e2 : (Mm ^ (1 / p)) ^ p = Mm := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have e3 : q * ENNReal.ofReal CM = ENNReal.ofReal (a * A * (9 * T) * CM * Mb) := by
    have haA : 0 ≤ a * A := mul_nonneg ha hA
    have h9 : 0 ≤ 9 * T := mul_nonneg (by norm_num) hT
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg haA h9) hCM),
      ENNReal.ofReal_mul (mul_nonneg haA h9), ENNReal.ofReal_mul haA, ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_ofNat, hq]
    ring
  rw [← ENNReal.ofReal_rpow_of_nonneg ha hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, e1,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, e2]
  refine (mul_le_mul' le_rfl hMS).trans ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg hCM hp.le, ← mul_assoc,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, e3]
  exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC hMb)) hp.le) le_rfl

theorem wtChildren_lintegral_le_norm {Ω Atom ι : Type*} {m : MeasurableSpace Ω}
    [Countable ι] {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ] {out : MeasurableSpace Ω}
    (hout : out ≤ m) {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : Expansion (m := m) ι μ out cnt err Y)
    (hZ : ∀ α, Measurable[m] ((E.index α).eval cnt err)) {CX : ℝ} {ρ : ℕ → ℝ≥0∞} {p : ℝ}
    (hp : 2 ≤ p)
    (hmom : ∀ α, eLpNorm ((E.index α).eval cnt err) (ENNReal.ofReal (4 * p)) μ ≤
      (E.index α).profile CX ρ) :
    ∫⁻ ω, Y ω ∂μ ≤ E.norm CX ρ (ENNReal.ofReal (8 * p)) :=
  wtChildren_lintegral_le_norm_of_one_le hout E hZ (one_le_two.trans hp) hmom

theorem wtChildren_three {Ω Atom : Type*} {ι κ : Type} [Countable ι] [Countable κ]
    {m : MeasurableSpace Ω} {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
    {out : MeasurableSpace Ω} (hout : out ≤ m) {cnt : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞}
    {Y Z P B : Ω → ℝ≥0∞} (F : Expansion (m := m) ι μ out cnt err Y)
    (G : Expansion (m := m) κ μ out cnt err P) {CX p : ℝ} (hp : 2 ≤ p) {ρ : ℕ → ℝ≥0∞}
    {N D aStar : ℕ} {Mb K : ℝ≥0∞}
    (hF : ∀ α, (F.index α).factors.length + 3 * N ≤ D ∧ (F.index α).rate ≤ aStar)
    (hFr : ∀ α, ∀ k ∈ (F.index α).factors, k.2 = 0)
    (hFn : F.norm CX ρ (ENNReal.ofReal (8 * p)) ≤ Mb)
    (hG : ∀ β, (G.index β).Admissible (3 * N) 0)
    (hGn : G.norm CX ρ (ENNReal.ofReal (8 * p)) ≤ 1)
    (hZ : Measurable[out] Z) (hZn : eLpNorm Z (ENNReal.ofReal (8 * p)) μ ≤ 1)
    (hchild : ∀ (Y' : Ω → ℝ≥0∞) (κ' : Type) [Countable κ']
      (F' : Expansion (m := m) κ' μ out cnt err Y'),
      (∀ α, (F'.index α).factors.length ≤ D ∧ (F'.index α).rate ≤ aStar) →
      F'.norm CX ρ (ENNReal.ofReal (4 * p)) ≤ Mb → ∫⁻ ω, Y' ω ^ p * B ω ∂μ ≤ K) :
    ∫⁻ ω, Y ω ^ p * B ω ∂μ ≤ K ∧ ∫⁻ ω, (Z ω * Y ω) ^ p * B ω ∂μ ≤ K ∧
      ∫⁻ ω, (Y ω * P ω) ^ p * B ω ∂μ ≤ K :=
  wtChildren_three_of_one_le hout F G (one_le_two.trans hp) hF hFr hFn hG hGn hZ hZn hchild

end AnomalousScaling.Weighted
