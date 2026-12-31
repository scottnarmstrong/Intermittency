module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Composition.Double.Coupling.Seq
import MatrixChaos.Composition.Double.Coupling.DiffStep
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Position
import MatrixChaos.Composition.Moments.Recursion
import MatrixChaos.Composition.Moments.Steps

/-! # The Jacobian against its frozen-position version

`D_k = 𝒥_k v - 𝒩_k v`, with `𝒥` the Jacobian of the Euler composition and `𝒩` the product with the
position frozen at `x`, satisfies `D_{k+1} = D_k + b A(p_k) D_k + b (A(p_k) - A(x)) 𝒩_k v`, where
`A = DΔV_k`. Both fields are centred and independent of the past, so
`E|D_N|² ≤ C (∑ δ_k) M` where `M` bounds `E g_k²` for the forcing `g_k = ρ_k |p_k - x| |𝒩_k v|`
(`sections/07-pf-composition.tex:68`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Second moment of the difference between the Jacobian and its frozen-position version: `C`
depends only on `d`, `K` and `T`. -/
theorem exists_coupleDiff_moment {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
      {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsFlowDriver P 𝓕 s₀ Λ V →
      ∀ (b : ℝ≥0 → ℝ≥0 → ℝ) (δ ρ : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) →
      (∀ k < N, 0 ≤ δ k) → (∀ k < N, 0 ≤ ρ k) → ∑ k ∈ range N, δ k ≤ T → ∀ (x v : EuclideanSpace ℝ (Fin d)) (M : ℝ),
      (∀ k < N, ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) •
          fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (K * δ k)) →
      (∀ k < N, ∀ y, ∫⁻ ω, ‖b (τ k) (τ (k + 1)) • (fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) y - fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (K * δ k * (ρ k * ‖y - x‖) ^ 2)) →
      (∀ k < N, Integrable (fun ω => (ρ k * ‖flowEuler V b ((List.range (k + 1)).map τ) ω x - x‖ *
          ‖coupleNVec V b τ x v k ω‖) ^ 2) P ∧
        ∫ ω, (ρ k * ‖flowEuler V b ((List.range (k + 1)).map τ) ω x - x‖ *
          ‖coupleNVec V b τ x v k ω‖) ^ 2 ∂P ≤ M) →
      MemLp (fun ω => fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v -
        coupleNVec V b τ x v N ω) 2 P ∧
      ∫ ω, ‖fderiv ℝ (flowEuler V b ((List.range (N + 1)).map τ) ω) x v -
        coupleNVec V b τ x v N ω‖ ^ 2 ∂P ≤ C * (∑ k ∈ range N, δ k) * M := by
  obtain ⟨C, hC, hrec⟩ := flowMoment_recursion_le_uniform
    (F := EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (G := (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) d (q := 2) le_rfl
    (K := 4 * K) (by positivity) T
  refine ⟨C, hC, fun {Ω} _ {P} _ {𝓕} {s₀} {Λ} {V} h b δ ρ N τ hτ hδ hρ hsum x v M h1 h2 hg => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := h.exists_filtration_steps hτ
  have hV : ∀ u ω, Differentiable ℝ (V u ω) := fun u ω =>
    (h.smooth u ω).differentiable (by norm_num)
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => flowEuler V b ((List.range (k + 1)).map τ) ω x with hXdef
  set J : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω => fderiv ℝ (flowEuler V b ((List.range (k + 1)).map τ) ω) x v with hJdef
  set Nv : ℕ → Ω → EuclideanSpace ℝ (Fin d) := coupleNVec V b τ x v with hNdef
  have hX : ∀ k < N, Measurable[𝓕 (τ k)] (X k) := fun k hk =>
    h.measurable_flowEuler_steps hτ x k hk.le
  have hJm : ∀ k < N, Measurable[𝓕 (τ k)] (J k) := fun k hk =>
    h.measurable_fderiv_flowEuler_steps (b := b) hτ x v k hk.le
  have hNm : ∀ k < N, Measurable[𝓕 (τ k)] (Nv k) := fun k hk =>
    h.measurable_coupleNVec hτ x v k hk.le
  have hf := fun k => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ k) (τ (k + 1))
  have hjm (k : ℕ) (p : EuclideanSpace ℝ (Fin d)) :=
    (h.stronglyMeasurable_jets _ _ (hf k) p 0).1
  have hc (k : ℕ) (ω : Ω) := (h.contDiff_increment (τ k) (τ (k + 1)) ω).continuous_fderiv
    (by norm_num)
  have hj0 (k : ℕ) (hk : k < N) (p : EuclideanSpace ℝ (Fin d)) :=
    (h.integral_jets_eq_zero (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 p).2.1
  set A : ℕ → Ω → EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun k ω y => (b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y.1,
      b (τ k) (τ (k + 1)) • (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y.1 -
        fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x)) with hAdef
  have hAm (k : ℕ) (y : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) := (((hjm k y.1).measurable.fun_const_smul
        (b (τ k) (τ (k + 1)))).prodMk
      (((hjm k y.1).sub (hjm k x)).measurable.fun_const_smul (b (τ k) (τ (k + 1)))))
  have hfield := fun k (hk : k < N) => h.measurable_indep_field (hτ k hk).1 (hτ k hk).2.1
    (hτ k hk).2.2 (A := A k) (hAm k)
  have hAc (k : ℕ) (ω : Ω) : Continuous (A k ω) :=
    (((hc k ω).comp continuous_fst).const_smul (b (τ k) (τ (k + 1)))).prodMk
      ((((hc k ω).comp continuous_fst).sub continuous_const).const_smul (b (τ k) (τ (k + 1))))
  have hZ0 : ∀ ω, J 0 ω - Nv 0 ω = 0 := fun ω => by
    simp [hJdef, hNdef, coupleNVec]
  have hgm : ∀ k < N, Measurable[𝓕 (τ k)] fun ω => ρ k * ‖X k ω - x‖ * ‖Nv k ω‖ := fun k hk =>
    couple_measurable_forcing (hX k hk) (hNm k hk) (ρ k) x
  have key := hrec P 𝒢 δ N (fun k ω => (X k ω, (J k ω - Nv k ω, Nv k ω))) A
    (fun y => y.2.1)
    (fun _ y => (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y.2.1).comp
        (ContinuousLinearMap.fst ℝ _ _) +
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) y.2.2).comp
        (ContinuousLinearMap.snd ℝ _ _))
    (fun k ω => J k ω - Nv k ω)
    (fun k ω => ρ k * ‖X k ω - x‖ * ‖Nv k ω‖) M
    hδ hsum continuous_snd.fst (fun _ _ => by fun_prop)
    (fun k hk => by
      rw [h𝒢 k hk]
      exact (hX k hk).prodMk
        (((continuous_fst.sub continuous_snd).measurable.comp ((hJm k hk).prodMk (hNm k hk))).prodMk
          (hNm k hk)))
    (fun k _ => hAc k) (fun k hk => (hfield k hk).1)
    (fun k hk => by rw [h𝒢 k hk]; exact (hfield k hk).2)
    (fun k hk y => by
      have a1 := hj0 k hk y.1
      have a2 := hj0 k hk x
      have i1 := a1.1.smul (b (τ k) (τ (k + 1)))
      have i2 := (a1.1.sub a2.1).smul (b (τ k) (τ (k + 1)))
      have hI : Integrable (fun ω => A k ω y) P := i1.prodMk i2
      refine ⟨hI, Prod.ext ?_ ?_⟩
      · have e := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d))).integral_comp_comm hI
        refine e.symm.trans ?_
        simp only [hAdef, ContinuousLinearMap.coe_fst', Prod.fst_zero, integral_smul, a1.2, smul_zero]
      · have e := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d))).integral_comp_comm hI
        refine e.symm.trans ?_
        simp only [hAdef, ContinuousLinearMap.coe_snd', Prod.snd_zero, integral_smul,
          integral_sub a1.1 a2.1, a1.2, a2.2, sub_zero, smul_zero])
    (fun _ _ _ => rfl)
    (fun k hk ω => by
      simp only [hJdef, hXdef, hNdef, fderiv_flowEuler_map_range_succ hV, mul_apply_eq_comp,
        add_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.apply_apply, coupleNVec,
        hAdef, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', map_sub, sub_apply]
      module)
    (by
      rw [show (fun ω => J 0 ω - Nv 0 ω) = fun _ => 0 from funext hZ0]
      exact MemLp.zero)
    (fun k hk => by rw [h𝒢 k hk]; exact hgm k hk)
    (fun k hk ω => by have := hρ k hk; positivity)
    (fun k hk => (hg k hk).1) (fun k hk => (hg k hk).2)
    (fun k hk m hm H hH => by
      rw [h𝒢 k hk] at hH
      obtain rfl : m = 2 := by rcases hm with h | h <;> exact h
      obtain ⟨hu, huu', hu'⟩ := hτ k hk
      have hYm : Measurable[𝓕 (τ k)] (fun ω => (X k ω, (J k ω - Nv k ω, Nv k ω))) :=
        (hX k hk).prodMk
          (((continuous_fst.sub continuous_snd).measurable.comp ((hJm k hk).prodMk
            (hNm k hk))).prodMk (hNm k hk))
      have hJ1 := h.enorm_field_bound hu huu' hu'
        (A := fun ω (y : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))) => b (τ k) (τ (k + 1)) •
            fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y.1)
        (fun y => (hjm k y.1).measurable.fun_const_smul _)
        (fun ω => ((hc k ω).comp continuous_fst).const_smul (b (τ k) (τ (k + 1)))) (m := 2)
        (w := fun _ => ENNReal.ofReal (K * δ k) * 1)
        (fun y => by rw [mul_one]; exact h1 k hk y.1) hYm
      have hJ2 := h.enorm_field_bound hu huu' hu'
        (A := fun ω (y : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))) => b (τ k) (τ (k + 1)) •
            (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y.1 -
              fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x))
        (fun y => ((hjm k y.1).sub (hjm k x)).measurable.fun_const_smul _)
        (fun ω => (((hc k ω).comp continuous_fst).sub continuous_const).const_smul
          (b (τ k) (τ (k + 1)))) (m := 2)
        (w := fun y => ENNReal.ofReal (K * δ k) * ENNReal.ofReal ((ρ k * ‖y.1 - x‖) ^ 2))
        (fun y => by
          rw [← ENNReal.ofReal_mul (mul_nonneg hK (hδ k hk))]
          exact h2 k hk y.1) hYm
      have hz₁ : Measurable[𝓕 (τ k)] (fun ω => ‖J k ω - Nv k ω‖ₑ) :=
        continuous_enorm.measurable.comp ((continuous_fst.sub continuous_snd).measurable.comp
          ((hJm k hk).prodMk (hNm k hk)))
      have hz₂ : Measurable[𝓕 (τ k)] (fun ω => ‖Nv k ω‖ₑ) :=
        continuous_enorm.measurable.comp (hNm k hk)
      have hW₂ : Measurable[𝓕 (τ k)] (fun ω => ENNReal.ofReal ((ρ k * ‖X k ω - x‖) ^ 2)) :=
        ENNReal.measurable_ofReal.comp
          (((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) =>
            (ρ k * ‖p - x‖) ^ 2)).measurable.comp (hX k hk))
      have hgW : ∀ ω, ‖ρ k * ‖X k ω - x‖ * ‖Nv k ω‖‖ₑ ^ 2 =
          ENNReal.ofReal ((ρ k * ‖X k ω - x‖) ^ 2) * ‖Nv k ω‖ₑ ^ 2 := fun ω => by
        have h0 : 0 ≤ ρ k * ‖X k ω - x‖ * ‖Nv k ω‖ := by have := hρ k hk; positivity
        rw [Real.enorm_of_nonneg h0, ← ENNReal.ofReal_pow h0,
          show (ρ k * ‖X k ω - x‖ * ‖Nv k ω‖) ^ 2 = (ρ k * ‖X k ω - x‖) ^ 2 * ‖Nv k ω‖ ^ 2 by ring,
          ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      refine (couple_lintegral_diff_step (h.le (τ k)) hK (hδ k hk)
        (a₁ := fun ω => b (τ k) (τ (k + 1)) • fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) (X k ω))
        (a₂ := fun ω => b (τ k) (τ (k + 1)) • (fderiv ℝ (fun z => V (τ (k + 1)) ω z -
          V (τ k) ω z) (X k ω) - fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x))
        (D := fun ω => J k ω - Nv k ω) (N := Nv k)
        (W := fun ω => ENNReal.ofReal ((ρ k * ‖X k ω - x‖) ^ 2)) hJ1.1 hJ2.1 hz₁ hz₂ hW₂ hH
        (fun H' hH' => hJ1.2 H' hH') (fun H' hH' => hJ2.2 H' hH')).trans
        (le_of_eq (lintegral_congr fun ω => ?_))
      beta_reduce
      rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hgW ω])
  refine ⟨by exact_mod_cast key.1, key.2.trans (le_of_eq ?_)⟩
  have e : ∫ ω, ‖J 0 ω - Nv 0 ω‖ ^ 2 ∂P = 0 := by simp [hZ0]
  rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  show C * (∫ ω, ‖J 0 ω - Nv 0 ω‖ ^ 2 ∂P + (∑ k ∈ range N, δ k) * M) = _
  rw [e, zero_add, mul_assoc]

end MatrixChaos
