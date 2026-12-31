module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.Consumption
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells

/-!
# The conditional means of the copy

Section 11, Step 6h(5)–(6) (`12-order.tex:400–402`).

* `tiltCopyLaw_mean_le`: if on `𝖠 ∩ 𝖥_o` a local variable `Z(ω, ζ̂(ω'))` is at most `K₀ F(ω)` plus the
  sum of the products of the three pure factors with the maximal observables of the root window, then the
  conditional means given `σ(ω') ∨ 𝒰_w(ω)` bound `c P_K[𝖠 ∩ 𝖥_o]`, where `c ≤ E[Z(·, ζ)]`.
* `tiltCopyLaw_setLIntegral_le_of_likelihood`: the return from `P_K` to `P`, on an event where the
  likelihood of `ω'` is bounded.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderLowerCopy
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ} [NeZero d] (M : ABKModel d) (cstar : ℝ) (r : ℕ) {I : Finset ℤ} (K : ℝ) {jd : ℕ} {l : ℤ}

/-- A property which holds almost surely holds almost surely for the copy. -/
theorem tiltCopyLaw_ae_snd {P : (ℤ → ShellField d) → Prop} (h : ∀ᵐ ω ∂M.P.toMeasure, P ω) :
    ∀ᵐ q ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)), P q.2 := by
  refine (tiltCopyLaw_absolutelyContinuous M cstar r 0 K (cube 0 (l + jd))).ae_le ?_
  rw [← exjLaw_map_snd M l (cube 0 (l + jd))] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

private theorem aemeasurable_snd {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : AEMeasurable f M.P.toMeasure) :
    AEMeasurable (fun q : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ f q.2)
      (tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))) := by
  rw [← exjLaw_map_snd M l (cube 0 (l + jd))] at hf
  exact (hf.comp_measurable measurable_snd).mono_ac
    (tiltCopyLaw_absolutelyContinuous M cstar r 0 K (cube 0 (l + jd)))

omit [NeZero d] in
private theorem ae_of_completedLaw {P : (ℤ → ShellField d) → Prop} (h : ∀ᵐ ω ∂completedLaw M, P ω) :
    ∀ᵐ ω ∂M.P.toMeasure, P ω := by
  exact (Measure.completion_apply M.P.toMeasure {ω | ¬ P ω}).symm.trans h

/-- On the event `𝖠 ∩ 𝖥_o` the conditional mean of a product with bounded root variables. -/
private theorem setLIntegral_factor_le
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (hI : ∀ k ∈ I, l < k)
    {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))}
    (hE : MeasurableSet[MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))] E)
    {f Ψ : (ℤ → ShellField d) → ℝ≥0∞} (hf : AEMeasurable f M.P.toMeasure) {B D : ℝ≥0∞}
    (h : ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M (baseWindow d l)) (completedLaw M) f ω ≤ B * Ψ ω)
    (hΨ : ∀ q ∈ E, Ψ q.2 ≤ D) :
    ∫⁻ q in E, f q.2 ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) ≤
      B * D * tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) E := by
  set μ := tiltCopyLaw M cstar r 0 I K l (cube (0 : Vec d) (l + jd))
  have hE0 : NullMeasurableSet E μ :=
    tiltCopyLaw_nullMeasurableSet M cstar r 0 K (cube 0 (l + jd)) (baseWindow d l) hE
  have hG : Measurable[MeasurableSpace.pi.prod (outsideSigma M (baseWindow d l))]
      (E.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
    Measurable.indicator (@measurable_const _ _ _ (MeasurableSpace.pi.prod _) 1) hE
  have hmul (g : (ℤ → ShellField d) × (ℤ → ShellField d) → ℝ≥0∞) :
      ∫⁻ q in E, g q ∂μ = ∫⁻ q, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) q * g q ∂μ := by
    rw [← lintegral_indicator₀ hE0]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ E <;> simp [hq]
  rw [hmul, tiltCopyLaw_root_lintegral_mul_condLExp M cstar r K hjd hI hG hf, ← hmul,
    ← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_iff'₀ hE0).2 ?_)
  filter_upwards [tiltCopyLaw_ae_snd M cstar r K (jd := jd) (ae_of_completedLaw M h)] with q hq hqE
  exact hq.trans (mul_le_mul' le_rfl (hΨ q hqE))

omit [NeZero d] in
/-- The integral of the right-hand side of (e.ord6.cell). -/
private theorem lintegral_cell_sum_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {F : Ω → ℝ≥0∞}
    (hF : AEMeasurable F ν) {V : Fin 3 → Ω → ℝ≥0∞} {O : Fin d → Ω → ℝ≥0∞}
    (hVO : ∀ i a, AEMeasurable (fun q ↦ V i q * O a q) ν) {K₀ : ℝ≥0∞} {b t : Fin 3 → ℝ≥0∞}
    (h : ∀ i a, ∫⁻ q, V i q * O a q ∂ν ≤ t i) :
    ∫⁻ q, (K₀ * F q + ∑ i, b i * (V i q * ∑ a, O a q)) ∂ν ≤
      K₀ * ∫⁻ q, F q ∂ν + ∑ i, b i * (d * t i) := by
  have hVS (i : Fin 3) : AEMeasurable (fun q ↦ V i q * ∑ a, O a q) ν := by
    simp only [Finset.mul_sum]
    exact Finset.aemeasurable_fun_sum _ fun a _ ↦ hVO i a
  have hsum (i : Fin 3) : ∫⁻ q, V i q * ∑ a, O a q ∂ν ≤ d * t i := by
    simp only [Finset.mul_sum]
    rw [lintegral_finsetSum' _ fun a _ ↦ hVO i a]
    refine (Finset.sum_le_sum fun a _ ↦ h i a).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [lintegral_add_left' (hF.const_mul _), lintegral_const_mul'' _ hF,
    lintegral_finsetSum' _ fun i _ ↦ (hVS i).const_mul _]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [lintegral_const_mul'' _ (hVS i)]
  exact mul_le_mul' le_rfl (hsum i)

/-- On `𝖥_o` the root variables are at most `100 d`. -/
private theorem rootVariable_le {t : ℝ} {Ψ : Fin 3 → Fin d → (ℤ → ShellField d) → ℝ≥0∞}
    {ω : ℤ → ShellField d}
    (hω : ω ∈ copyGoodEvent M jd l t fun i ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω) (i : Fin 3) (a : Fin d) :
    Ψ i a ω ≤ d * 100 := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h1 : (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω ≤ 100 :=
    (Finset.single_le_sum (f := fun i ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)).trans hω.2
  calc Ψ i a ω ≤ ∑ a, Ψ i a ω :=
        Finset.single_le_sum (f := fun a ↦ Ψ i a ω) (fun _ _ ↦ zero_le) (Finset.mem_univ a)
    _ = d * ((d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hd0 (ENNReal.natCast_ne_top d), one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h1

/-- **The conditional means** (`12-order.tex:400`). -/
theorem tiltCopyLaw_mean_le {γ : ℝ} (hM : IsShellModel M γ cstar)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (hI : ∀ k ∈ I, l < k)
    {A : Set (ℤ → ShellField d)} (hA : MeasurableSet A) (t : ℝ)
    {Ψ : Fin 3 → Fin d → (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : ∀ i, Measurable[outsideSigma M (baseWindow d l)] fun ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω)
    {ζ : (ℤ → ShellField d) → Vec d} (hζ : Measurable ζ) (hζ1 : ∀ ω, vecNorm (ζ ω) = 1)
    {Z : Vec d × (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : Measurable[(inferInstance : MeasurableSpace (Vec d)).prod (insideSigma M (baseWindow d l))] Z)
    {c : ℝ≥0∞} (hc : ∀ x, vecNorm x = 1 → c ≤ ∫⁻ η, Z (x, η) ∂M.P.toMeasure)
    {F : (ℤ → ShellField d) → ℝ≥0∞} (hF : AEMeasurable F M.P.toMeasure)
    {V : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞} (hV : ∀ i, AEMeasurable (V i) M.P.toMeasure)
    {O : Fin d → (ℤ → ShellField d) → ℝ≥0∞} (hO : ∀ a, AEMeasurable (O a) M.P.toMeasure)
    {K₀ S : ℝ≥0∞} {b B : Fin 3 → ℝ≥0∞} (hcond : ∀ i a, ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M (baseWindow d l)) (completedLaw M) (fun η ↦ V i η * O a η) ω ≤
        B i * S * Ψ i a ω) :
    let μ := tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
    let E := (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹'
      copyGoodEvent M jd l t fun i ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω :
        Set ((ℤ → ShellField d) × (ℤ → ShellField d)))
    (∀ᵐ q ∂μ, q ∈ E → Z (ζ q.1, q.2) ≤ K₀ * F q.2 + ∑ i, b i * (V i q.2 * ∑ a, O a q.2)) →
    c * μ E ≤ K₀ * ∫⁻ q in E, F q.2 ∂μ + (∑ i, b i * B i) * (100 * d ^ 2) * S * μ E := by
  intro μ E hpt
  have hE := measurableSet_goodPair M (jd := jd) (l := l) t hΞ hA
  have hE0 : NullMeasurableSet E μ :=
    tiltCopyLaw_nullMeasurableSet M cstar r 0 K (cube 0 (l + jd)) (baseWindow d l) hE
  have hVO (i : Fin 3) (a : Fin d) : AEMeasurable (fun q : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
      V i q.2 * O a q.2) (μ.restrict E) :=
    (aemeasurable_snd M cstar r K ((hV i).mul (hO a))).restrict
  have hterm (i : Fin 3) (a : Fin d) : ∫⁻ q in E, V i q.2 * O a q.2 ∂μ ≤ B i * S * (d * 100) * μ E :=
    setLIntegral_factor_le M cstar r K hjd hI hE ((hV i).mul (hO a)) (hcond i a)
      fun q hq ↦ rootVariable_le M hq.2 i a
  have h1 := tiltCopyLaw_root_setLIntegral_ge M cstar r K hM hjd hI hE hζ hZ (S := {x | vecNorm x = 1})
    hζ1 hc
  have h2 := h1.trans (lintegral_mono_ae ((ae_restrict_iff'₀ hE0).2 hpt))
  have h3 := h2.trans (lintegral_cell_sum_le (aemeasurable_snd M cstar r K hF).restrict hVO hterm)
  refine h3.trans_eq (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The return to `P`** (`12-order.tex:402`): on `𝖠` the likelihood is at most `e^Λ`. -/
theorem tiltCopyLaw_setLIntegral_le_of_likelihood (hcstar : 0 < cstar) {γ : ℝ}
    (hM : IsShellModel M γ cstar) (hI : ∀ k ∈ I, l < k) (δ : ℝ)
    {E : Set ((ℤ → ShellField d) × (ℤ → ShellField d))}
    (hE : NullMeasurableSet E (tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))))
    (hEA : E ⊆ Prod.fst ⁻¹' likelihoodEvent M cstar r I K δ)
    {F : (ℤ → ShellField d) → ℝ≥0∞} (hF : AEMeasurable F M.P.toMeasure) :
    let L := cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure
    ∫⁻ q in E, F q.2 ∂tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd)) ≤
      ENNReal.ofReal (Real.exp ((K * deriv L K - L K + δ) * I.card)) * ∫⁻ ω, F ω ∂M.P.toMeasure := by
  intro L
  have hprob : IsProbabilityMeasure (shellTilt M cstar r 0 I K) :=
    (shellTilt_spec cstar hcstar M hM r 0 I K).1
  set μ := tiltCopyLaw M cstar r 0 I K l (cube (0 : Vec d) (l + jd))
  set H := likelihoodEvent M cstar r I K δ
  have hH : MeasurableSet H := measurableSet_likelihoodEvent M cstar r I K δ
  have hdens := shellTilt_eq_withDensity cstar hcstar M hM r 0 I K
  have hFQ : AEMeasurable (H.indicator F) (shellTilt M cstar r 0 I K) := by
    rw [hdens]
    exact (hF.indicator hH).mono_ac (withDensity_absolutelyContinuous _ _)
  calc ∫⁻ q in E, F q.2 ∂μ ≤ ∫⁻ q in E, H.indicator F q.2 ∂μ := by
        refine lintegral_mono_ae ((ae_restrict_iff'₀ hE).2 ?_)
        filter_upwards [tiltCopyLaw_ae_gt M cstar r 0 K (cube 0 (l + jd)) (I := I)] with q hq hqE
        have h1 : q.2 ∈ H := by
          have h2 : q.1 ∈ H := hEA hqE
          change ∑ k ∈ I, _ ≤ _ at h2 ⊢
          rwa [Finset.sum_congr rfl fun k hk ↦ by rw [← hq k (hI k hk)]]
        rw [Set.indicator_of_mem h1]
    _ ≤ ∫⁻ q, H.indicator F q.2 ∂μ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ ω, H.indicator F ω ∂shellTilt M cstar r 0 I K := by
        have hsnd := tiltCopyLaw_map_snd M cstar r 0 K (cube (0 : Vec d) (l + jd)) hI
        rw [← hsnd] at hFQ ⊢
        exact (lintegral_map' hFQ measurable_snd.aemeasurable).symm
    _ ≤ _ := by
        have hm : Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
            (Real.exp (∑ k ∈ I, (K * shellStrain cstar M.gamma r 0 k (ω k) - L K))) :=
          ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _ fun k _ ↦
            (((measurable_shellStrain cstar M.gamma r 0 k).comp (measurable_pi_apply k)).const_mul
              K).sub_const _).exp
        rw [hdens, lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable (hF.indicator hH),
          ← lintegral_const_mul'' _ hF]
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : ω ∈ H
        · simp only [Pi.mul_apply, Set.indicator_of_mem hω]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hω)) le_rfl
        · simp [Set.indicator_of_notMem hω]

/-- The conditional means and the return to `P`, together. -/
theorem tiltCopyLaw_mean_le_of_likelihood (hcstar : 0 < cstar) {γ : ℝ} (hM : IsShellModel M γ cstar)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) (hI : ∀ k ∈ I, l < k)
    {A : Set (ℤ → ShellField d)} (hA : MeasurableSet A) (δ t : ℝ)
    (hAL : A ⊆ likelihoodEvent M cstar r I K δ)
    {Ψ : Fin 3 → Fin d → (ℤ → ShellField d) → ℝ≥0∞}
    (hΞ : ∀ i, Measurable[outsideSigma M (baseWindow d l)] fun ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω)
    {ζ : (ℤ → ShellField d) → Vec d} (hζ : Measurable ζ) (hζ1 : ∀ ω, vecNorm (ζ ω) = 1)
    {Z : Vec d × (ℤ → ShellField d) → ℝ≥0∞}
    (hZ : Measurable[(inferInstance : MeasurableSpace (Vec d)).prod (insideSigma M (baseWindow d l))] Z)
    {c : ℝ≥0∞} (hc : ∀ x, vecNorm x = 1 → c ≤ ∫⁻ η, Z (x, η) ∂M.P.toMeasure)
    {F : (ℤ → ShellField d) → ℝ≥0∞} (hF : AEMeasurable F M.P.toMeasure)
    {V : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞} (hV : ∀ i, AEMeasurable (V i) M.P.toMeasure)
    {O : Fin d → (ℤ → ShellField d) → ℝ≥0∞} (hO : ∀ a, AEMeasurable (O a) M.P.toMeasure)
    {K₀ S : ℝ≥0∞} {b B : Fin 3 → ℝ≥0∞} (hcond : ∀ i a, ∀ᵐ ω ∂completedLaw M,
      condLExp (outsideSigma M (baseWindow d l)) (completedLaw M) (fun η ↦ V i η * O a η) ω ≤
        B i * S * Ψ i a ω) :
    let μ := tiltCopyLaw M cstar r 0 I K l (cube 0 (l + jd))
    let E := (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹'
      copyGoodEvent M jd l t fun i ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω :
        Set ((ℤ → ShellField d) × (ℤ → ShellField d)))
    let L := cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure
    (∀ᵐ q ∂μ, q ∈ E → Z (ζ q.1, q.2) ≤ K₀ * F q.2 + ∑ i, b i * (V i q.2 * ∑ a, O a q.2)) →
    c * μ E ≤ K₀ * (ENNReal.ofReal (Real.exp ((K * deriv L K - L K + δ) * I.card)) *
      ∫⁻ ω, F ω ∂M.P.toMeasure) + (∑ i, b i * B i) * (100 * d ^ 2) * S * μ E := by
  intro μ E L hpt
  have hE : NullMeasurableSet E μ := tiltCopyLaw_nullMeasurableSet M cstar r 0 K _ (baseWindow d l)
    (measurableSet_goodPair M (jd := jd) t hΞ hA)
  refine (tiltCopyLaw_mean_le M cstar r K hM hjd hI hA t hΞ hζ hζ1 hZ hc hF hV hO hcond hpt).trans ?_
  exact add_le_add (mul_le_mul' le_rfl (tiltCopyLaw_setLIntegral_le_of_likelihood M cstar r K hcstar hM hI
    δ hE (fun q hq ↦ hAL hq.1) hF)) le_rfl

end QuenchedIntermittency.OrderLowerFinal
