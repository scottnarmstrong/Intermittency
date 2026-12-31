module

public import MatrixChaos.Common.CondCLT.Lyapunov
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import MatrixChaos.Common.FieldLaw.Freezing
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # The Lyapunov bound conditionally on a σ-algebra

Let `𝓖, (𝓦 k)_k` be independent σ-algebras (a finite family of "blocks" besides `𝓖`), and let the
real variable `ξ_k` be measurable for `𝓖 ⊔ 𝓦 k`, centred given `𝓖`, with a finite moment of order
`p ∈ (2, 3]`. Then, almost surely,
`|E[e^{i Σ ξ_k} | 𝓖] − exp(−½ Σ E[ξ_k² | 𝓖])| ≤ 2 Σ E[|ξ_k|^p | 𝓖]`
(`norm_condExp_exp_sum_sub_le`). `norm_integral_mul_exp_sum_sub_le` is the integrated form,
against a bounded `𝓖`-measurable weight (proof of Theorem 4.6, Step 4, `10-pf-noise.tex`).

The proof freezes the `𝓖`-variable (`condExp_comp_indep_eq`) and applies the unconditional bound
`norm_charFun_sum_sub_gaussian_le`.
-/

public section

open MeasureTheory ProbabilityTheory Complex

namespace MatrixChaos

/-- A variable measurable for `𝓖 ⊔ 𝓦` is the diagonal of a function which is jointly measurable
for `𝓖 ⊗ 𝓦`. -/
private theorem condCLT_exists_diag {Ω : Type*} (𝓖 𝓦 : MeasurableSpace Ω) {η : Ω → ℝ}
    (hη : Measurable[𝓖 ⊔ 𝓦] η) :
    ∃ H : Ω × Ω → ℝ, Measurable[𝓖.prod 𝓦] H ∧ ∀ ω, H (ω, ω) = η ω := by
  have hcomap : (𝓖.prod 𝓦).comap (fun ω => (ω, ω)) = 𝓖 ⊔ 𝓦 := by
    rw [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp]
    exact congrArg₂ (· ⊔ ·) MeasurableSpace.comap_id MeasurableSpace.comap_id
  rw [← hcomap] at hη
  obtain ⟨H, hH, h⟩ := @Measurable.exists_eq_measurable_comp Ω (Ω × Ω) ℝ (𝓖.prod 𝓦)
    (fun ω => (ω, ω)) η _ _ _ hη
  exact ⟨H, hH, fun ω => (congrFun h ω).symm⟩

/-- **Conditional Lyapunov bound.** Let `𝓖` and the σ-algebras `𝓦 k` be (jointly) independent, and
let `ξ k` be a.e. measurable for `𝓖 ⊔ 𝓦 k`, centred given `𝓖`, with a finite moment of order
`p ∈ (2, 3]`. Then the conditional characteristic function of `Σ ξ_k` at `1` is close to the
Gaussian one with the conditional variances. -/
theorem norm_condExp_exp_sum_sub_le {p : ℝ} (hp : 2 < p) (hp3 : p ≤ 3) {Ω ι : Type*} [Fintype ι]
    {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓦 : ι → MeasurableSpace Ω} {ξ : ι → Ω → ℝ} (h𝓖 : 𝓖 ≤ mΩ) (h𝓦 : ∀ k, 𝓦 k ≤ mΩ)
    (hind : iIndep (fun a : Option ι => a.elim 𝓖 𝓦) P)
    (hm : ∀ k, AEStronglyMeasurable[𝓖 ⊔ 𝓦 k] (ξ k) P)
    (hξ : ∀ k, MemLp (ξ k) (ENNReal.ofReal p) P) (hmean : ∀ k, P[ξ k | 𝓖] =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, ‖(P[fun ω => cexp ((∑ k, ξ k ω : ℝ) * I) | 𝓖]) ω -
        (Real.exp (-(∑ k, (P[fun ω => ξ k ω ^ 2 | 𝓖]) ω) / 2) : ℂ)‖ ≤
      2 * ∑ k, (P[fun ω => |ξ k ω| ^ p | 𝓖]) ω := by
  have hp0 : 0 ≤ p := by linarith
  -- represent `ξ k` as `H k (ω, ω)`, with the two arguments in `(Ω, 𝓖)` and `(Ω, 𝓦 k)`
  have hrep : ∀ k, ∃ H : Ω × Ω → ℝ, Measurable[𝓖.prod (𝓦 k)] H ∧ ξ k =ᵐ[P] fun ω => H (ω, ω) := by
    intro k
    obtain ⟨η, hη, hξη⟩ := hm k
    obtain ⟨H, hH, hd⟩ := condCLT_exists_diag 𝓖 (𝓦 k) hη.measurable
    exact ⟨H, hH, hξη.trans (.of_forall fun ω => (hd ω).symm)⟩
  choose H hH hξH using hrep
  -- the independence of the blocks, among themselves and from `𝓖`
  have hblocks : iIndep 𝓦 P := by
    have h := hind.precomp (Option.some_injective ι)
    exact h
  have hpast : Indep (⨆ k, 𝓦 k) 𝓖 P := by
    have hle : ∀ a : Option ι, a.elim 𝓖 𝓦 ≤ mΩ := fun a => by
      cases a
      exacts [h𝓖, h𝓦 _]
    have h := indep_iSup_of_disjoint hle hind (S := Set.range some) (T := {none})
      (by simp)
    simpa only [iSup_range, iSup_singleton, Option.elim_some, Option.elim_none] using h
  -- freezing: `W` is the identity of `Ω`, seen with the σ-algebra `𝓦 k` in the `k`-th slot
  let mW : MeasurableSpace (ι → Ω) := @MeasurableSpace.pi ι (fun _ => Ω) 𝓦
  let W : Ω → ι → Ω := fun ω _ => ω
  have hW : @Measurable Ω (ι → Ω) mΩ mW W :=
    @Measurable.of_eval Ω ι (fun _ => Ω) mΩ 𝓦 W fun k => measurable_id'' (h𝓦 k)
  have hWind : Indep (mW.comap W) 𝓖 P := by
    have hc : mW.comap W = ⨆ k, 𝓦 k := by
      simp only [mW, MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact iSup_congr fun k => MeasurableSpace.comap_id
    rwa [hc]
  have hHW : ∀ k, Measurable[𝓖.prod mW] fun q : Ω × (ι → Ω) => H k (q.1, q.2 k) := fun k =>
    (hH k).comp ((@measurable_fst Ω (ι → Ω) 𝓖 mW).prodMk
      ((@measurable_pi_apply ι (fun _ => Ω) 𝓦 k).comp (@measurable_snd Ω (ι → Ω) 𝓖 mW)))
  have hdiag : ∀ᵐ ω ∂P, ∀ k, ξ k ω = H k (ω, ω) := ae_all_iff.2 hξH
  -- the conditional expectation of `φ (ξ k)` is the average with the `𝓖`-variable frozen
  have hfreeze : ∀ k (φ : ℝ → ℝ), Measurable φ → Integrable (fun ω => φ (ξ k ω)) P →
      ∀ᵐ ω ∂P, (P[fun ω => φ (ξ k ω) | 𝓖]) ω = ∫ ω', φ (H k (ω, ω')) ∂P ∧
        Integrable (fun ω' => φ (H k (ω, ω'))) P := by
    intro k φ hφ hint
    have he : (fun ω => φ (ξ k ω)) =ᵐ[P] fun ω => φ (H k (ω, ω)) :=
      (hξH k).mono fun ω h => by simp only [h]
    have h1 := condExp_comp_indep_eq (α := Ω) (β := ι → Ω) (mα := 𝓖) (mβ := mW) (𝓖 := 𝓖)
      (mΩ := mΩ) (P := P) (Y := id) (W := W) (h := fun q => φ (H k (q.1, q.2 k))) h𝓖 measurable_id
      hW hWind (hφ.comp (hHW k)) (hint.congr he)
    have h2 := ae_integrable_comp_indep (α := Ω) (β := ι → Ω) (mα := 𝓖) (mβ := mW) (𝓖 := 𝓖)
      (mΩ := mΩ) (P := P) (Y := id) (W := W) (h := fun q => φ (H k (q.1, q.2 k))) h𝓖 measurable_id
      hW hWind (hφ.comp (hHW k)) (hint.congr he)
    filter_upwards [(condExp_congr_ae he).trans h1, h2] with ω e1 e2
    exact ⟨e1, e2⟩
  have h2 : ∀ k, MemLp (ξ k) 2 P := fun k =>
    (hξ k).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  have hpow : ∀ k, Integrable (fun ω => |ξ k ω| ^ p) P := fun k => by
    simpa [ENNReal.toReal_ofReal hp0] using (hξ k).integrable_norm_rpow'
  have F1 := ae_all_iff.2 fun k =>
    hfreeze k (fun x => x) measurable_id ((h2 k).integrable one_le_two)
  have F2 := ae_all_iff.2 fun k =>
    hfreeze k (fun x => x ^ 2) (measurable_id.pow_const 2) (h2 k).integrable_sq
  have Fp := ae_all_iff.2 fun k =>
    hfreeze k (fun x => |x| ^ p) (by fun_prop) (hpow k)
  have Fexp : (P[fun ω => cexp ((∑ k, ξ k ω : ℝ) * I) | 𝓖]) =ᵐ[P]
      fun ω => ∫ ω', cexp ((∑ k, H k (ω, ω') : ℝ) * I) ∂P := by
    have he : (fun ω => cexp ((∑ k, ξ k ω : ℝ) * I)) =ᵐ[P]
        fun ω => cexp ((∑ k, H k (ω, ω) : ℝ) * I) :=
      hdiag.mono fun ω h => by simp only [h]
    have hmeas : Measurable[𝓖.prod mW] fun q : Ω × (ι → Ω) =>
        cexp ((∑ k, H k (q.1, q.2 k) : ℝ) * I) :=
      (by fun_prop : Continuous fun x : ℝ => cexp (x * I)).measurable.comp
        (Finset.measurable_fun_sum _ fun k _ => hHW k)
    have hint : Integrable (fun ω => cexp ((∑ k, H k (ω, ω) : ℝ) * I)) P :=
      .of_bound (hmeas.comp
        ((show Measurable[mΩ, 𝓖] id from measurable_id'' h𝓖).prodMk hW)).aestronglyMeasurable 1
        (.of_forall fun ω => (norm_exp_ofReal_mul_I _).le)
    exact (condExp_congr_ae he).trans (condExp_comp_indep_eq (α := Ω) (β := ι → Ω) (mα := 𝓖)
      (mβ := mW) (𝓖 := 𝓖) (mΩ := mΩ) (P := P) (Y := id) (W := W)
      (h := fun q => cexp ((∑ k, H k (q.1, q.2 k) : ℝ) * I)) h𝓖 measurable_id hW hWind hmeas hint)
  filter_upwards [F1, F2, Fp, Fexp, ae_all_iff.2 hmean] with ω h1 h2' hp' hexp h0
  have hsec : ∀ k, Measurable[𝓦 k] fun ω' => H k (ω, ω') := fun k =>
    (hH k).comp (@measurable_prodMk_left Ω Ω 𝓖 (𝓦 k) ω)
  have hfi : iIndepFun (fun k ω' => H k (ω, ω')) P := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le hblocks fun k => (hsec k).comap_le
  have hfm : ∀ k, MemLp (fun ω' => H k (ω, ω')) (ENNReal.ofReal p) P := by
    intro k
    have hae : AEStronglyMeasurable (fun ω' => H k (ω, ω')) P :=
      ((hsec k).mono (h𝓦 k) le_rfl).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hae (by simp; linarith) ENNReal.ofReal_ne_top).1 ?_
    simpa only [ENNReal.toReal_ofReal hp0, Real.norm_eq_abs] using (hp' k).2
  have h := norm_charFun_sum_sub_gaussian_le hp hp3 hfi hfm
    fun k => (h1 k).1.symm.trans (h0 k)
  simpa only [hexp, fun k => (h2' k).1, fun k => (hp' k).1] using h

/-- **Conditional Lyapunov bound, integrated.** In the setting of `norm_condExp_exp_sum_sub_le`,
for a `𝓖`-measurable weight `ζ` of modulus at most one,
`|E[ζ e^{i Σ ξ_k}] − E[ζ e^{−V/2}]| ≤ 2 Σ E|ξ_k|^p`, where `V := Σ E[ξ_k² | 𝓖]`. -/
theorem norm_integral_mul_exp_sum_sub_le {p : ℝ} (hp : 2 < p) (hp3 : p ≤ 3) {Ω ι : Type*}
    [Fintype ι] {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓦 : ι → MeasurableSpace Ω} {ξ : ι → Ω → ℝ} {ζ : Ω → ℂ} (h𝓖 : 𝓖 ≤ mΩ) (h𝓦 : ∀ k, 𝓦 k ≤ mΩ)
    (hind : iIndep (fun a : Option ι => a.elim 𝓖 𝓦) P)
    (hm : ∀ k, AEStronglyMeasurable[𝓖 ⊔ 𝓦 k] (ξ k) P)
    (hξ : ∀ k, MemLp (ξ k) (ENNReal.ofReal p) P) (hmean : ∀ k, P[ξ k | 𝓖] =ᵐ[P] 0)
    (hζm : StronglyMeasurable[𝓖] ζ) (hζ : ∀ᵐ ω ∂P, ‖ζ ω‖ ≤ 1) :
    ‖∫ ω, ζ ω * cexp ((∑ k, ξ k ω : ℝ) * I) ∂P -
        ∫ ω, ζ ω * (Real.exp (-(∑ k, (P[fun ω => ξ k ω ^ 2 | 𝓖]) ω) / 2) : ℂ) ∂P‖ ≤
      2 * ∑ k, ∫ ω, |ξ k ω| ^ p ∂P := by
  have hζae : AEStronglyMeasurable ζ P := (hζm.mono h𝓖).aestronglyMeasurable
  have hξm : ∀ k, AEMeasurable (ξ k) P := fun k => (hξ k).aestronglyMeasurable.aemeasurable
  have hE : Integrable (fun ω => cexp ((∑ k, ξ k ω : ℝ) * I)) P :=
    .of_bound (by fun_prop) 1 (.of_forall fun ω => (norm_exp_ofReal_mul_I _).le)
  have hζE : Integrable (fun ω => ζ ω * cexp ((∑ k, ξ k ω : ℝ) * I)) P := hE.bdd_mul hζae hζ
  have hmul : P[fun ω => ζ ω * cexp ((∑ k, ξ k ω : ℝ) * I) | 𝓖] =ᵐ[P]
      fun ω => ζ ω * (P[fun ω => cexp ((∑ k, ξ k ω : ℝ) * I) | 𝓖]) ω :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hζm hζE hE
  have hpull : ∫ ω, ζ ω * cexp ((∑ k, ξ k ω : ℝ) * I) ∂P =
      ∫ ω, ζ ω * (P[fun ω => cexp ((∑ k, ξ k ω : ℝ) * I) | 𝓖]) ω ∂P :=
    (integral_condExp h𝓖).symm.trans (integral_congr_ae hmul)
  have hV : AEStronglyMeasurable
      (fun ω => (Real.exp (-(∑ k, (P[fun ω => ξ k ω ^ 2 | 𝓖]) ω) / 2) : ℂ)) P := by
    have : ∀ k, AEMeasurable (P[fun ω => ξ k ω ^ 2 | 𝓖]) P := fun k =>
      (stronglyMeasurable_condExp.mono h𝓖).measurable.aemeasurable
    fun_prop
  have hG : Integrable (fun ω =>
      ζ ω * (Real.exp (-(∑ k, (P[fun ω => ξ k ω ^ 2 | 𝓖]) ω) / 2) : ℂ)) P := by
    refine (Integrable.of_bound hV 1 ?_).bdd_mul hζae hζ
    filter_upwards [ae_all_iff.2 fun k => condExp_nonneg (μ := P) (m := 𝓖)
      (f := fun ω => ξ k ω ^ 2) (.of_forall fun ω => sq_nonneg _)] with ω hω
    have h0 : 0 ≤ ∑ k, (P[fun ω => ξ k ω ^ 2 | 𝓖]) ω := Finset.sum_nonneg fun k _ => hω k
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    linarith
  have hR : Integrable (fun ω => 2 * ∑ k, (P[fun ω => |ξ k ω| ^ p | 𝓖]) ω) P :=
    (integrable_finsetSum _ fun k _ => integrable_condExp).const_mul 2
  have hRint : ∫ ω, 2 * ∑ k, (P[fun ω => |ξ k ω| ^ p | 𝓖]) ω ∂P =
      2 * ∑ k, ∫ ω, |ξ k ω| ^ p ∂P := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_condExp]
    simp_rw [integral_condExp h𝓖]
  have hζcE : Integrable (fun ω => ζ ω * (P[fun ω => cexp ((∑ k, ξ k ω : ℝ) * I) | 𝓖]) ω) P :=
    integrable_condExp.congr hmul
  rw [hpull, ← integral_sub hζcE hG, ← hRint]
  refine norm_integral_le_of_norm_le hR ?_
  filter_upwards [norm_condExp_exp_sum_sub_le hp hp3 h𝓖 h𝓦 hind hm hξ hmean, hζ] with ω h hz
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h

end MatrixChaos
