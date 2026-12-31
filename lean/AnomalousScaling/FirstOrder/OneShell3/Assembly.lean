module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.FirstOrder.OneShell3.Probability
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.FirstOrder.OneShell3.Centred
import AnomalousScaling.FirstOrder.OneShell3.Moments
import AnomalousScaling.SecondOrder.Slopes.Data
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The assembly estimates of Step 3

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:340-356`): the
absorption of the error terms into `R_k`, the moment of `X_k`, the `L^4` norm of `c_k` on an event
of the shells other than `k`, and the passage to the conditional norm given the shells up to `L'`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The absorption of the three error terms of the pathwise bound into `R_k`. -/
theorem os3_absorb {C B Z τ g h P W X ς q : ℝ} (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hg : 1 ≤ g)
    (hh : 1 ≤ h) (hW : 0 ≤ W) (hς : 0 ≤ ς) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hB : B = C * q * Z)
    (hτ : τ ≤ C * q ^ 2 * h ^ 2) (hP : P = q * W) (hWX : W ≤ X)
    (hZX : Z * (1 + Z) ≤ X) :
    B * h * g * (1 + g * ς) * (ς + B) + τ * (h * P) + P * ς ≤
      (C * (1 + C) + C + 1) * (q * g) * h ^ 4 * X * (1 + g * ς) ^ 2 * (ς + q) := by
  have hX : 0 ≤ X := hW.trans hWX
  have hg0 : 0 ≤ g := zero_le_one.trans hg
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hv : 1 ≤ 1 + g * ς := le_add_of_nonneg_right (mul_nonneg hg0 hς)
  have hv0 : 0 ≤ 1 + g * ς := zero_le_one.trans hv
  set Y : ℝ := (q * g) * h ^ 4 * X * (1 + g * ς) ^ 2 * (ς + q) with hY
  have hςq : 0 ≤ ς + q := add_nonneg hς hq
  have hh4 : ∀ a : ℕ, a ≤ 4 → h ^ a ≤ h ^ 4 := fun a ha ↦ pow_le_pow_right₀ hh ha
  have hv2 : 1 + g * ς ≤ (1 + g * ς) ^ 2 := le_self_pow₀ hv two_ne_zero
  have hv21 : 1 ≤ (1 + g * ς) ^ 2 := one_le_pow₀ hv
  have hmain : ∀ (a : ℕ), a ≤ 4 → ∀ b v : ℝ, 1 ≤ b → b ≤ g → 0 ≤ v → v ≤ (1 + g * ς) ^ 2 →
      q * b * h ^ a * X * v * (ς + q) ≤ Y := by
    intro a ha b v hb hbg hv0' hvv
    rw [hY]
    have h1 := hh4 a ha
    gcongr
  have e1 : B * h * g * (1 + g * ς) * (ς + B) ≤ C * (1 + C) * Y := by
    have h1 : ς + B ≤ (1 + C * Z) * (ς + q) := by
      have h2 : 0 ≤ C * Z * ς := mul_nonneg (mul_nonneg hC hZ) hς
      rw [hB]
      linear_combination h2 + hq
    have h3 : Z * (1 + C * Z) ≤ (1 + C) * X := by
      have h4 : Z * (1 + C * Z) ≤ (1 + C) * (Z * (1 + Z)) := by
        have : 0 ≤ C * Z + Z ^ 2 := add_nonneg (mul_nonneg hC hZ) (sq_nonneg Z)
        linear_combination this
      exact h4.trans (mul_le_mul_of_nonneg_left hZX (add_nonneg zero_le_one hC))
    have h5 := hmain 1 (by norm_num) g (1 + g * ς) hg le_rfl hv0 hv2
    rw [pow_one] at h5
    have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg hC hq) hZ
    calc B * h * g * (1 + g * ς) * (ς + B)
        ≤ B * h * g * (1 + g * ς) * ((1 + C * Z) * (ς + q)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * (q * g * h * (1 + g * ς) * (ς + q)) * (Z * (1 + C * Z)) := by rw [hB]; ring
      _ ≤ C * (q * g * h * (1 + g * ς) * (ς + q)) * ((1 + C) * X) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C * (1 + C) * (q * g * h * X * (1 + g * ς) * (ς + q)) := by ring
      _ ≤ C * (1 + C) * Y := mul_le_mul_of_nonneg_left h5 (by positivity)
  have e2 : τ * (h * P) ≤ C * Y := by
    have h5 := hmain 3 (by norm_num) 1 1 le_rfl hg zero_le_one hv21
    have h6 : q ^ 2 ≤ ς + q := by
      rw [sq]
      exact (mul_le_of_le_one_left hq hq1).trans (le_add_of_nonneg_left hς)
    have hP0 : 0 ≤ P := by rw [hP]; exact mul_nonneg hq hW
    calc τ * (h * P) ≤ C * q ^ 2 * h ^ 2 * (h * P) :=
          mul_le_mul_of_nonneg_right hτ (mul_nonneg hh0 hP0)
      _ = C * (q * h ^ 3 * W * q ^ 2) := by rw [hP]; ring
      _ ≤ C * (q * h ^ 3 * X * (ς + q)) := by gcongr
      _ = C * (q * 1 * h ^ 3 * X * 1 * (ς + q)) := by ring
      _ ≤ C * Y := mul_le_mul_of_nonneg_left h5 hC
  have e3 : P * ς ≤ Y := by
    have h5 := hmain 0 (by norm_num) 1 1 le_rfl hg zero_le_one hv21
    calc P * ς = q * W * ς := by rw [hP]
      _ ≤ q * X * (ς + q) := by
        gcongr
        exact le_add_of_nonneg_right hq
      _ = q * 1 * h ^ 0 * X * 1 * (ς + q) := by ring
      _ ≤ Y := h5
  refine (add_le_add (add_le_add e1 e2) e3).trans_eq ?_
  rw [hY]
  ring

/-- `(∫_{A × copies} c^4) ≤ b^4 P(A)` on the events of the shells up to `L'` gives the bound on
the conditional norm. -/
theorem os3_condNorm {M : ABKModel d} {k L' : ℤ} (hk : L' < k)
    {c : (ℤ → ShellField d) × ShellField d × ShellField d → ℝ≥0∞} (hc : Measurable c) {b : ℝ≥0∞}
    (h : ∀ B : Set ({i : ℤ // i ≠ k} → ShellField d), MeasurableSet B →
      let A : Set (ℤ → ShellField d) := (fun ω (i : {i : ℤ // i ≠ k}) ↦ ω i) ⁻¹' B
      let ν := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k
      eLpNorm c 4 ((M.P.toMeasure.restrict A).prod (ν.prod ν)) ≤
        b * M.P.toMeasure A ^ (1 / 4 : ℝ)) :
    let ν := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k
    @foCondNorm _ (Root.completedSigma M) (sigmaLE M L' Set.univ) (Root.completedLaw M) 4
        (fun ω ↦ (∫⁻ x, ∫⁻ y, c (ω, x, y) ^ (4 : ℝ) ∂ν ∂ν) ^ (1 / 4 : ℝ))
      ≤ᵐ[Root.completedLaw M] fun _ ↦ b := by
  intro ν
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2
    inferInstance
  set P := M.P.toMeasure with hP
  set H : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ∫⁻ y, c (ω, x, y) ^ (4 : ℝ) ∂ν ∂ν with hH
  have hc4 : Measurable fun p ↦ c p ^ (4 : ℝ) := hc.pow_const _
  have hHm : Measurable H := by
    have h1 : Measurable fun q : ((ℤ → ShellField d) × ShellField d) × ShellField d ↦
        c (q.1.1, q.1.2, q.2) ^ (4 : ℝ) :=
      hc4.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (h1.lintegral_prod_right' (ν := ν)).lintegral_prod_right' (ν := ν)
  refine os3_foCondNorm_le (Root.sigmaLE_le_completedSigma M L' Set.univ) (by norm_num)
    fun A hA ↦ ?_
  obtain ⟨A₀, hA₀, hAA⟩ := os3_exists_ae_eq_of_completion (mΩ := MeasurableSpace.pi) (μ := P) hA
  have hR : MeasurableSet[MeasurableSpace.comap
      (fun (ω : ℤ → ShellField d) (i : {i : ℤ // i ≠ k}) ↦ ω i) inferInstance] A₀ := by
    refine (iSup₂_le fun l hl ↦ iSup₂_le fun x _ ↦ ?_ :
      (⨆ l ≤ L', ⨆ x ∈ (Set.univ : Set (Vec d)),
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l x) inferInstance) ≤ _) A₀ hA₀
    refine measurable_iff_comap_le.1 ?_
    have hlk : l ≠ k := by omega
    have h1 : Measurable fun r : {i : ℤ // i ≠ k} → ShellField d ↦ r ⟨l, hlk⟩ x :=
      (ShellField.measurable_eval x).comp (measurable_pi_apply _)
    exact h1.comp (comap_measurable _)
  obtain ⟨B, hB, hBA⟩ := hR
  have hAB : A =ᵐ[P] A₀ := hAA
  have h1 : ∫⁻ ω in A, H ω ∂Root.completedLaw M = ∫⁻ ω in A₀, H ω ∂P := by
    have hA₀m : MeasurableSet A₀ := by
      rw [← hBA]
      exact (Measurable.of_eval fun i ↦ measurable_pi_apply _) hB
    have hAc : A =ᵐ[Root.completedLaw M] A₀ := hAB
    rw [setLIntegral_congr hAc,
      ← @lintegral_indicator _ (Root.completedSigma M) _ _ (Root.pi_le_completedSigma M _ hA₀m),
      AnomalousScaling.SecondOrder.so_lintegral_completedLaw M (hHm.indicator hA₀m).aemeasurable,
      lintegral_indicator hA₀m]
  have h2 : Root.completedLaw M A = P A₀ := measure_congr (μ := P) hAB
  have h3 : ∀ ω, ((H ω) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = H ω := fun ω ↦ by
    rw [one_div, ENNReal.rpow_inv_rpow (by norm_num)]
  change @lintegral _ (Root.completedSigma M) ((Root.completedLaw M).restrict A)
      (fun ω ↦ ((H ω) ^ (1 / 4 : ℝ)) ^ (4 : ℝ)) ≤ b ^ (4 : ℝ) * Root.completedLaw M A
  simp only [h3]
  rw [h1, h2]
  have h4 := ENNReal.rpow_le_rpow (h B hB) (show (0 : ℝ) ≤ 4 by norm_num)
  simp only [hBA] at h4
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hc.aestronglyMeasurable, ENNReal.toReal_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    one_div, ENNReal.rpow_inv_rpow (by norm_num), ENNReal.rpow_inv_rpow (by norm_num)] at h4
  simp only [enorm_eq_self] at h4
  rw [lintegral_prod _ hc4.aemeasurable] at h4
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) h4
  have h5 : Measurable fun q : ShellField d × ShellField d ↦ c (ω, q) ^ (4 : ℝ) :=
    hc4.comp measurable_prodMk_left
  exact (lintegral_prod (μ := ν) (ν := ν) _ h5.aemeasurable).symm

/-- The moment of `X_k = (1 + Σ_copies s + γ^{-1/2} σ̄^{-1} Σ g)²`. -/
theorem os3_X_moment {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {s g : α → ℝ} (hs : Measurable s) (hg : Measurable g) {γ σ t Cz Cg Ci : ℝ} {h : ℕ}
    (hγ : 0 < γ) (hσ : 0 < σ) (ht : 0 ≤ t) (hCz : 0 ≤ Cz) (hCg : 0 ≤ Cg) (hCi : 0 ≤ Ci)
    (hh : 1 ≤ h) (hA : eLpNorm s 16 ν ≤ ENNReal.ofReal (Cz * √h))
    (hB : eLpNorm g 16 ν ≤ ENNReal.ofReal (Cg * t)) (hin : σ⁻¹ * t ≤ Ci * √γ) :
    eLpNorm (fun p : α × α × α ↦
        (1 + (s p.1 + s p.2.1 + s p.2.2) + (√γ)⁻¹ * σ⁻¹ * (g p.1 + g p.2.1)) ^ 2) 8
        (ν.prod (ν.prod ν)) ≤
      ENNReal.ofReal ((1 + 3 * Cz + 2 * Cg * Ci) ^ 2 * (h : ℝ) ^ 2) := by
  have hq : 0 < √γ := Real.sqrt_pos.2 hγ
  have hhr : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have ha : 0 ≤ (√γ)⁻¹ * σ⁻¹ := mul_nonneg (inv_nonneg.2 hq.le) (inv_nonneg.2 hσ.le)
  refine (os3_sq_moment hs hg ha (mul_nonneg hCz (Real.sqrt_nonneg _)) (mul_nonneg hCg ht) hA
    hB).trans (ENNReal.ofReal_le_ofReal ?_)
  have haB : (√γ)⁻¹ * σ⁻¹ * (Cg * t) ≤ Cg * Ci := by
    have h2 : (√γ)⁻¹ * (σ⁻¹ * t) ≤ Ci := by
      rw [inv_mul_le_iff₀ hq, mul_comm (√γ)]
      exact hin
    have h3 := mul_le_mul_of_nonneg_left h2 hCg
    linear_combination h3
  have hr : 1 ≤ √(h : ℝ) := Real.one_le_sqrt.2 hhr
  have h1 : 1 + 3 * (Cz * √h) + 2 * ((√γ)⁻¹ * σ⁻¹) * (Cg * t) ≤
      (1 + 3 * Cz + 2 * Cg * Ci) * √h := by
    have h2 : 2 * Cg * Ci ≤ 2 * Cg * Ci * √h :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg zero_le_two hCg) hCi) hr
    linear_combination hr + 2 * haB + h2
  have h2 : 0 ≤ 1 + 3 * (Cz * √h) + 2 * ((√γ)⁻¹ * σ⁻¹) * (Cg * t) :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_three
      (mul_nonneg hCz (Real.sqrt_nonneg _))))
      (mul_nonneg (mul_nonneg zero_le_two ha) (mul_nonneg hCg ht))
  refine (pow_le_pow_left₀ h2 h1 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hhr two_ne_zero) (sq_nonneg _)

/-- The `L^4` norm of `c_k` on an event of the shells other than `k`. -/
theorem os3_copy_moment {ι : Type*} [Fintype ι] (M : ABKModel d) (k : ℤ)
    {B : Set ({i : ℤ // i ≠ k} → ShellField d)} (hB : MeasurableSet B)
    {f : ι → ShellField d → ℝ} (hf : ∀ e, Measurable (f e))
    {r : ι → (ℤ → ShellField d) × ShellField d × ShellField d → ℝ} {a b w F G : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hfF : ∀ e, eLpNorm (fun ω : ℤ → ShellField d ↦ f e (ω k)) 4 M.P.toMeasure ≤
      ENNReal.ofReal F) :
    let A : Set (ℤ → ShellField d) := (fun ω (i : {i : ℤ // i ≠ k}) ↦ ω i) ⁻¹' B
    let ν := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k
    let Q := (M.P.toMeasure.restrict A).prod (ν.prod ν)
    (∀ e, eLpNorm (r e) 4 Q ≤ ENNReal.ofReal G * M.P.toMeasure A ^ (1 / 4 : ℝ)) →
    eLpNorm (fun p ↦ ∑ e, w * (a * (f e (p.1 k) + f e p.2.1) + b * r e p)) 4 Q ≤
      ENNReal.ofReal (Fintype.card ι * (w * (a * (F + F) + b * G))) *
        M.P.toMeasure A ^ (1 / 4 : ℝ) := by
  intro A ν Q hr
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hmap := os3_map_restrict M k hB
  set P := M.P.toMeasure with hP
  have hA1 : P A ^ (1 / 4 : ℝ) = P A ^ (1 / ((4 : ℝ≥0∞).toReal)) := by norm_num
  have hfitQ : ∀ (e : ι) (J : (ℤ → ShellField d) × ShellField d × ShellField d → ShellField d),
      Measurable J → Q.map J = P A • ν →
      eLpNorm (fun p ↦ f e (J p)) 4 Q ≤ ENNReal.ofReal F * P A ^ (1 / 4 : ℝ) :=
    fun e J hJ hlaw ↦ by
      have h1 : eLpNorm (fun p ↦ f e (J p)) 4 Q = eLpNorm (f e) 4 (Q.map J) :=
        (eLpNorm_map_measure (hf e).aestronglyMeasurable hJ.aemeasurable).symm
      have h2 : eLpNorm (f e) 4 ν ≤ ENNReal.ofReal F := by
        rw [show ν = P.map (fun ω : ℤ → ShellField d ↦ ω k) from rfl,
          eLpNorm_map_measure (hf e).aestronglyMeasurable hmk.aemeasurable]
        exact hfF e
      rw [h1, hlaw, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
        (hf e).aestronglyMeasurable, smul_eq_mul, mul_comm, hA1, ENNReal.toReal_div,
        ENNReal.toReal_one]
      exact mul_le_mul_left h2 _
  set T : ι → (ℤ → ShellField d) × ShellField d × ShellField d → ℝ := fun e ↦
    a • ((fun p ↦ f e (p.1 k)) + fun p ↦ f e p.2.1) + b • r e with hT
  have hTQ : ∀ e, eLpNorm (T e) 4 Q ≤
      ENNReal.ofReal (a * (F + F) + b * G) * P A ^ (1 / 4 : ℝ) := fun e ↦ by
    have h1 : eLpNorm (T e) 4 Q ≤
        ENNReal.ofReal a * (ENNReal.ofReal F * P A ^ (1 / 4 : ℝ) +
          ENNReal.ofReal F * P A ^ (1 / 4 : ℝ)) +
        ENNReal.ofReal b * (ENNReal.ofReal G * P A ^ (1 / 4 : ℝ)) := by
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
      · rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha]
        exact mul_le_mul_right ((eLpNorm_add_le (by norm_num)).trans
          (add_le_add (hfitQ e _ (hmk.comp measurable_fst) hmap.1)
            (hfitQ e _ measurable_snd.fst hmap.2))) _
      · rw [eLpNorm_const_smul, Real.enorm_of_nonneg hb]
        exact mul_le_mul_right (hr e) _
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg ha (add_nonneg hF hF)) (mul_nonneg hb hG),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_add hF hF]
    ring
  have hsum : (fun p ↦ ∑ e, w * (a * (f e (p.1 k) + f e p.2.1) + b * r e p)) =
      ∑ e, w • T e := by
    funext p
    rw [Finset.sum_apply]
    rfl
  rw [hsum]
  refine (eLpNorm_sum_le (by norm_num)).trans ?_
  refine (Finset.sum_le_sum fun e _ ↦ show eLpNorm (w • T e) 4 Q ≤
      ENNReal.ofReal w * (ENNReal.ofReal (a * (F + F) + b * G) * P A ^ (1 / 4 : ℝ)) by
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hw]
    exact mul_le_mul_right (hTQ e) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hw, ENNReal.ofReal_natCast]
  ring

end AnomalousScaling.FirstOrder
