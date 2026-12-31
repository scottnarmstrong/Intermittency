module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import MatrixChaos.Common.CondRecursion.Gronwall
import MatrixChaos.Composition.Moments.Freeze

/-! # The moment recursion for martingale-type Euler recursions

`Z (k+1) = Z k + Φ_k(Y_k) (A_k(Y_k))`, where `Y_k` is past-measurable and `A_k` is a centred
random field independent of the past, evaluated at (a function of) `Y_k`. Positions, differences of
positions and the directional derivatives of the Euler compositions all have this form
(`sections/07-pf-composition.tex:3`). The conditional drift vanishes by freezing, so the `L^q`
Gronwall lemma of `Common/CondRecursion` needs only the conditional moments of the increment.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace MatrixChaos

variable {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A conditional expectation is bounded by a past-measurable function which bounds the integrals
over the past events. -/
private theorem flowMoment_condExp_le [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {ξ W : Ω → ℝ}
    (hξ : Integrable ξ P) (hW : Integrable W P) (hWm : StronglyMeasurable[𝒢] W)
    (h : ∀ s, MeasurableSet[𝒢] s → ∫ ω in s, ξ ω ∂P ≤ ∫ ω in s, W ω ∂P) :
    P[ξ | 𝒢] ≤ᵐ[P] W := by
  refine ae_le_of_ae_le_trim (hm := h𝒢) ?_
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim h𝒢 stronglyMeasurable_condExp)
    (hW.trim h𝒢 hWm) fun s hs _ => ?_
  rw [← setIntegral_trim h𝒢 stronglyMeasurable_condExp hs, ← setIntegral_trim h𝒢 hWm hs,
    setIntegral_condExp h𝒢 hξ hs]
  exact h s hs

variable {d : ℕ}

/-- The conditional moment of order `m` of the increment, from its conditional bound in
`∫⁻` form. -/
private theorem flowMoment_condExp_pow_le [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {m : ℕ} {a : ℝ}
    (ha : 0 ≤ a) {Δ Z : Ω → EuclideanSpace ℝ (Fin d)} {g : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω)
    (hΔ : Integrable (fun ω => ‖Δ ω‖ ^ m) P) (hZ : Integrable (fun ω => ‖Z ω‖ ^ m) P)
    (hgi : Integrable (fun ω => g ω ^ m) P) (hZm : StronglyMeasurable[𝒢] Z)
    (hgm : Measurable[𝒢] g)
    (h : ∀ H : Ω → ℝ≥0∞, Measurable[𝒢] H → ∫⁻ ω, H ω * ‖Δ ω‖ₑ ^ m ∂P ≤
      ∫⁻ ω, H ω * (ENNReal.ofReal a * (‖Z ω‖ₑ ^ m + ‖g ω‖ₑ ^ m)) ∂P) :
    P[fun ω => ‖Δ ω‖ ^ m | 𝒢] ≤ᵐ[P] fun ω => a * (‖Z ω‖ ^ m + g ω ^ m) := by
  have hW : Integrable (fun ω => a * (‖Z ω‖ ^ m + g ω ^ m)) P := (hZ.add hgi).const_mul a
  refine flowMoment_condExp_le h𝒢 hΔ hW
    (((hZm.norm.pow m).add (hgm.pow_const m).stronglyMeasurable).const_mul a) fun s hs => ?_
  have h0 : ∀ ω, 0 ≤ a * (‖Z ω‖ ^ m + g ω ^ m) := fun ω =>
    mul_nonneg ha (add_nonneg (by positivity) (pow_nonneg (hg ω) m))
  have e1 : ∀ ω, ENNReal.ofReal (‖Δ ω‖ ^ m) = ‖Δ ω‖ₑ ^ m := fun ω => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ∀ ω, ENNReal.ofReal (a * (‖Z ω‖ ^ m + g ω ^ m)) =
      ENNReal.ofReal a * (‖Z ω‖ₑ ^ m + ‖g ω‖ₑ ^ m) := fun ω => by
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_add (by positivity) (pow_nonneg (hg ω) m),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (hg ω), ofReal_norm,
      Real.enorm_of_nonneg (hg ω)]
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg_of_ae (.of_forall h0)),
    ofReal_integral_eq_lintegral_ofReal hΔ.restrict (.of_forall fun ω => by positivity),
    ofReal_integral_eq_lintegral_ofReal hW.restrict (.of_forall h0)]
  simp only [e1, e2]
  have h1s : Measurable[𝒢] (s.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator (m := 𝒢) measurable_const hs
  have key := h (s.indicator 1) h1s
  have hind : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω, s.indicator 1 ω * f ω ∂P = ∫⁻ ω in s, f ω ∂P := fun f => by
    rw [← lintegral_indicator (h𝒢 s hs)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ s <;> simp [hω]
  rwa [hind, hind] at key

private theorem flowMoment_memLp_iff {E : Type*} [NormedAddCommGroup E] {q : ℕ} (hq : q ≠ 0)
    {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    MemLp f q P ↔ ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P < ∞ := by
  have h := eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (μ := P) (p := (q : ℝ≥0∞))
    (Nat.cast_ne_zero.2 hq) (ENNReal.natCast_ne_top q) (f := f) hf
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast] at h
  exact h

/-- **Moment recursion, with the constant before the probability space.** `Z (k+1) = Z k + Φ_k(Y_k)
(A_k(Y_k))` with `Y_k` past-measurable, `A_k` centred and independent of the past, and conditional
moments of the increment of orders `2` and `q` bounded by `K δ_k^{m/2} (|Z_k|^m + g_k^m)`. If
`E g_k^q ≤ M`, then `E|Z_N|^q ≤ C (E|Z_0|^q + (∑ δ_k)^{q/2} M)`, where `C` depends on `q`, `K` and
`T ≥ ∑ δ_k` only. -/
theorem flowMoment_recursion_le_uniform {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (δ : ℕ → ℝ) (N : ℕ) (Y : ℕ → Ω → F)
      (A : ℕ → Ω → F → G) (z : F → EuclideanSpace ℝ (Fin d))
      (Φ : ℕ → F → G →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → ℝ) (M : ℝ),
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ range N, δ k ≤ T →
      Continuous z → (∀ k < N, Continuous (Φ k)) → (∀ k < N, Measurable[𝒢 k] (Y k)) →
      (∀ k < N, ∀ ω, Continuous (A k ω)) → (∀ k < N, ∀ y, Measurable fun ω => A k ω y) →
      (∀ k < N, Indep (⨆ y, MeasurableSpace.comap (fun ω => A k ω y) inferInstance) (𝒢 k) P) →
      (∀ k < N, ∀ y, Integrable (fun ω => A k ω y) P ∧ ∫ ω, A k ω y ∂P = 0) →
      (∀ k < N, ∀ ω, Z k ω = z (Y k ω)) →
      (∀ k < N, ∀ ω, Z (k + 1) ω = Z k ω + Φ k (Y k ω) (A k ω (Y k ω))) →
      MemLp (Z 0) q P →
      (∀ k < N, Measurable[𝒢 k] (g k)) → (∀ k < N, ∀ ω, 0 ≤ g k ω) →
      (∀ k < N, Integrable (fun ω => g k ω ^ q) P) → (∀ k < N, ∫ ω, g k ω ^ q ∂P ≤ M) →
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = q → ∀ H : Ω → ℝ≥0∞, Measurable[𝒢 k] H →
        ∫⁻ ω, H ω * ‖Φ k (Y k ω) (A k ω (Y k ω))‖ₑ ^ m ∂P ≤
          ∫⁻ ω, H ω * (ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2)) *
            (‖Z k ω‖ₑ ^ m + ‖g k ω‖ₑ ^ m)) ∂P) →
      MemLp (Z N) q P ∧ ∫ ω, ‖Z N ω‖ ^ q ∂P ≤
        C * ((∫ ω, ‖Z 0 ω‖ ^ q ∂P) + (∑ k ∈ range N, δ k) ^ ((q : ℝ) / 2) * M) := by
  have hq0 : q ≠ 0 := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hq2 : (0 : ℝ) ≤ q / 2 := by positivity
  have hofq : ENNReal.ofReal (q : ℝ) = q := ENNReal.ofReal_natCast q
  obtain ⟨C, hC, hrec⟩ := integral_norm_rpow_condRecursion_le hqR K T
  refine ⟨C * (1 + K ^ ((q : ℝ) / 2) + K), by positivity, ?_⟩
  intro Ω mΩ P _ 𝒢 δ N Y A z Φ Z g M hδ hδT hz hΦ hY hAc hAm hind hA hZY hstep hZ0 hgm hg0 hgi hgM hmom
  set Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω => Φ k (Y k ω) (A k ω (Y k ω)) with hΔdef
  have hYm : ∀ k < N, Measurable (Y k) := fun k hk => (hY k hk).mono (𝒢.le k) le_rfl
  have hΔm : ∀ k < N, StronglyMeasurable (Δ k) := fun k hk => by
    have hAY : Measurable fun ω => A k ω (Y k ω) :=
      (measurable_uncurry_of_continuous_of_measurable (u := fun y ω => A k ω y) (hAc k hk)
        (hAm k hk)).comp ((hYm k hk).prodMk measurable_id)
    exact (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (((hΦ k hk).comp_stronglyMeasurable (hYm k hk).stronglyMeasurable).prodMk
        hAY.stronglyMeasurable) :)
  have hZm : ∀ k < N, StronglyMeasurable[𝒢 k] (Z k) := fun k hk => by
    rw [show Z k = fun ω => z (Y k ω) from funext (hZY k hk)]
    exact (hz.measurable.comp (hY k hk)).stronglyMeasurable
  have hgq : ∀ k < N, MemLp (g k) q P := fun k hk => by
    have hm : AEStronglyMeasurable (g k) P :=
      ((hgm k hk).mono (𝒢.le k) le_rfl).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (Nat.cast_ne_zero.2 hq0) (ENNReal.natCast_ne_top q)).1 ?_
    refine (hgi k hk).congr (.of_forall fun ω => ?_)
    simp [abs_of_nonneg (hg0 k hk ω)]
  have hΔq : ∀ k < N, MemLp (Z k) q P → MemLp (Δ k) q P := fun k hk hZk => by
    refine (flowMoment_memLp_iff hq0 (hΔm k hk).aestronglyMeasurable).2 ?_
    have h := hmom k hk q (.inr rfl) 1 measurable_const
    simp only [Pi.one_apply, one_mul] at h
    refine h.trans_lt ?_
    have h1 := (flowMoment_memLp_iff hq0 hZk.aestronglyMeasurable).1 hZk
    have h2 := (flowMoment_memLp_iff hq0 (hgq k hk).aestronglyMeasurable).1 (hgq k hk)
    have hZk' : AEMeasurable (fun ω => ‖Z k ω‖ₑ ^ q) P := hZk.aestronglyMeasurable.enorm.pow_const q
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hZk']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1, h2⟩)
  have hZq : ∀ k ≤ N, MemLp (Z k) q P := by
    intro k
    induction k with
    | zero => exact fun _ => hZ0
    | succ k ih =>
      intro hk
      have hZk := ih (Nat.le_of_succ_le hk)
      rw [show Z (k + 1) = Z k + Δ k from funext (hstep k hk)]
      exact hZk.add (hΔq k hk hZk)
  have h2q : (2 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  have hdrift : ∀ k < N, P[fun ω => ⟪Z k ω, Δ k ω⟫ | 𝒢 k] =ᵐ[P] 0 := fun k hk => by
    have e : (fun ω => ⟪Z k ω, Δ k ω⟫) =
        fun ω => ((innerSL ℝ (z (Y k ω))).comp (Φ k (Y k ω))) (A k ω (Y k ω)) := by
      funext ω
      rw [hZY k hk ω]
      rfl
    have hint : Integrable (fun ω => ⟪Z k ω, Δ k ω⟫) P := by
      have hZ2 := (hZq k hk.le).mono_exponent h2q
      have hΔ2 := (hΔq k hk (hZq k hk.le)).mono_exponent h2q
      exact (hZ2.norm.integrable_mul hΔ2.norm).mono'
        (hZ2.aestronglyMeasurable.inner hΔ2.aestronglyMeasurable)
        (.of_forall fun ω => norm_inner_le_norm (Z k ω) (Δ k ω))
    rw [e] at hint ⊢
    exact randomPoint_condExp_clm_eq_zero (𝒢.le k) (hAc k hk) (hAm k hk) (hind k hk)
      (fun y => (hA k hk y).1) (fun y => (hA k hk y).2) (hY k hk)
      (h := fun y => (innerSL ℝ (z y)).comp (Φ k y))
      (((innerSL ℝ).continuous.comp hz).clm_comp (hΦ k hk)) hint
  have hintpow : ∀ (m : ℕ), m ≠ 0 → ∀ f : Ω → EuclideanSpace ℝ (Fin d), MemLp f m P →
      Integrable (fun ω => ‖f ω‖ ^ m) P := fun m hm f hf => hf.integrable_norm_pow hm
  have hcond : ∀ k < N, ∀ m : ℕ, m = 2 ∨ m = q → P[fun ω => ‖Δ k ω‖ ^ m | 𝒢 k] ≤ᵐ[P]
      fun ω => K * δ k ^ ((m : ℝ) / 2) * (‖Z k ω‖ ^ m + g k ω ^ m) := by
    intro k hk m hm
    have hm0 : m ≠ 0 := by omega
    have hmq : (m : ℝ≥0∞) ≤ q := by exact_mod_cast (by omega : m ≤ q)
    have hgmm := (hgq k hk).mono_exponent hmq
    refine flowMoment_condExp_pow_le (𝒢.le k)
      (mul_nonneg hK (Real.rpow_nonneg (hδ k hk) _)) (hg0 k hk)
      (hintpow m hm0 _ ((hΔq k hk (hZq k hk.le)).mono_exponent hmq))
      (hintpow m hm0 _ ((hZq k hk.le).mono_exponent hmq)) ?_ (hZm k hk) (hgm k hk)
      (hmom k hk m hm)
    refine (hgmm.integrable_norm_pow hm0).congr (.of_forall fun ω => ?_)
    simp [abs_of_nonneg (hg0 k hk ω)]
  have hgsq : ∀ k < N, MemLp (fun ω => g k ω ^ 2) (ENNReal.ofReal ((q : ℝ) / 2)) P :=
    fun k hk => by
      have h := (hgq k hk).norm_rpow_div 2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
      rwa [ENNReal.ofReal_div_of_pos two_pos, hofq, ENNReal.ofReal_ofNat]
  have key := (hrec P 𝒢 δ N Z Δ (fun _ _ => 0) (fun k ω => K * δ k ^ ((q : ℝ) / 2) * g k ω ^ q)
    (fun k ω => K * δ k * g k ω ^ 2) hδ hδT hZm (hofq ▸ hZ0)
    (fun k hk => hofq ▸ hΔq k hk (hZq k hk.le)) hstep (fun _ _ _ => le_rfl)
    (fun k hk ω => mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (hδ k hk) _))
      (pow_nonneg (hg0 k hk ω) q))
    (fun k hk ω => mul_nonneg (mul_nonneg hK (hδ k hk)) (sq_nonneg _))
    (fun _ _ => MemLp.zero) (fun k hk => (hgi k hk).const_mul _)
    (fun k hk => (hgsq k hk).const_mul _)
    (fun k hk => (hdrift k hk).le.trans (.of_forall fun ω => by
      have := hδ k hk
      simp only [Pi.zero_apply, mul_zero, add_zero]
      positivity))
    (fun k hk => (hcond k hk 2 (.inl rfl)).trans (.of_forall fun ω => by
      have e : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      simp only [e, Real.rpow_one]
      exact le_of_eq (by ring)))
    (fun k hk => by
      simp only [Real.rpow_natCast]
      refine (hcond k hk q (.inr rfl)).trans (.of_forall fun ω => ?_)
      exact le_of_eq (by ring))).2
  simp only [Real.rpow_natCast ‖_‖] at key
  refine ⟨hZq N le_rfl, key.trans ?_⟩
  set L := ∑ k ∈ range N, δ k with hL
  have hL0 : 0 ≤ L := sum_nonneg fun k hk => hδ k (mem_range.1 hk)
  set I := ∫ ω, ‖Z 0 ω‖ ^ q ∂P with hI
  have hI0 : 0 ≤ I := integral_nonneg fun ω => by positivity
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hL' : L = 0 := by rw [hL, hN, sum_range_zero]
    rw [hL', hN]
    have h1 : (1 : ℝ) ≤ 1 + K ^ ((q : ℝ) / 2) + K := by
      rw [add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    simp only [sum_range_zero, Real.zero_rpow hqpos.ne', add_zero,
      Real.zero_rpow (div_ne_zero hqpos.ne' two_ne_zero), zero_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC h1) hI0
  have hM : 0 ≤ M := (integral_nonneg fun ω => pow_nonneg (hg0 0 hN ω) q).trans (hgM 0 hN)
  have hα : (∑ k ∈ range N, (∫ _ : Ω, (0 : ℝ) ^ (q : ℝ) ∂P) ^ (1 / (q : ℝ))) ^ (q : ℝ) = 0 := by
    simp only [Real.zero_rpow hqpos.ne', integral_zero,
      Real.zero_rpow (one_div_ne_zero hqpos.ne'), sum_const_zero]
  have hγ : (∑ k ∈ range N, (∫ ω, (K * δ k * g k ω ^ 2) ^ ((q : ℝ) / 2) ∂P) ^ (2 / (q : ℝ))) ^
      ((q : ℝ) / 2) ≤ K ^ ((q : ℝ) / 2) * (L ^ ((q : ℝ) / 2) * M) := by
    have hterm : ∀ k ∈ range N,
        (∫ ω, (K * δ k * g k ω ^ 2) ^ ((q : ℝ) / 2) ∂P) ^ (2 / (q : ℝ)) ≤
          K * δ k * M ^ (2 / (q : ℝ)) := by
      intro k hk
      have hk' := mem_range.1 hk
      have hKδ : 0 ≤ K * δ k := mul_nonneg hK (hδ k hk')
      have e : ∀ ω, (K * δ k * g k ω ^ 2) ^ ((q : ℝ) / 2) =
          (K * δ k) ^ ((q : ℝ) / 2) * g k ω ^ q := fun ω => by
        rw [Real.mul_rpow hKδ (sq_nonneg _), ← Real.rpow_natCast_mul (hg0 k hk' ω),
          Nat.cast_ofNat, mul_div_cancel₀ (q : ℝ) two_ne_zero, Real.rpow_natCast]
      have hInt : 0 ≤ ∫ ω, g k ω ^ q ∂P := integral_nonneg fun ω => pow_nonneg (hg0 k hk' ω) q
      simp only [e]
      rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hKδ _) hInt,
        ← Real.rpow_mul hKδ, show (q : ℝ) / 2 * (2 / q) = 1 by field_simp, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hInt (hgM k hk') (by positivity)) hKδ
    refine (Real.rpow_le_rpow (sum_nonneg fun k hk => Real.rpow_nonneg (integral_nonneg fun ω =>
      Real.rpow_nonneg (mul_nonneg (mul_nonneg hK (hδ k (mem_range.1 hk))) (sq_nonneg _)) _) _)
      (sum_le_sum hterm) hq2).trans_eq ?_
    rw [← sum_mul, ← mul_sum, ← hL, Real.mul_rpow (mul_nonneg hK hL0) (Real.rpow_nonneg hM _),
      Real.mul_rpow hK hL0, ← Real.rpow_mul hM, show 2 / (q : ℝ) * (q / 2) = 1 by field_simp,
      Real.rpow_one, mul_assoc]
  have hβ : ∑ k ∈ range N, ∫ ω, K * δ k ^ ((q : ℝ) / 2) * g k ω ^ q ∂P ≤
      K * (L ^ ((q : ℝ) / 2) * M) := by
    have hp1 : 0 ≤ (q : ℝ) / 2 - 1 := by linarith
    have hterm : ∀ k ∈ range N, ∫ ω, K * δ k ^ ((q : ℝ) / 2) * g k ω ^ q ∂P ≤
        δ k * (K * L ^ ((q : ℝ) / 2 - 1) * M) := by
      intro k hk
      have hk' := mem_range.1 hk
      have hδL : δ k ≤ L := single_le_sum (fun i hi => hδ i (mem_range.1 hi)) hk
      have hsplit : δ k ^ ((q : ℝ) / 2) = δ k * δ k ^ ((q : ℝ) / 2 - 1) := by
        conv_rhs => lhs; rw [← Real.rpow_one (δ k)]
        rw [← Real.rpow_add_of_nonneg (hδ k hk') zero_le_one hp1, add_sub_cancel]
      rw [integral_const_mul, hsplit]
      have := hδ k hk'
      calc K * (δ k * δ k ^ ((q : ℝ) / 2 - 1)) * ∫ ω, g k ω ^ q ∂P
          ≤ K * (δ k * L ^ ((q : ℝ) / 2 - 1)) * M := by
            gcongr
            · exact integral_nonneg fun ω => pow_nonneg (hg0 k hk' ω) q
            · exact hgM k hk'
        _ = _ := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_mul, ← hL]
    have hsplit : L ^ ((q : ℝ) / 2) = L * L ^ ((q : ℝ) / 2 - 1) := by
      conv_rhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add_of_nonneg hL0 zero_le_one hp1, add_sub_cancel]
    exact le_of_eq (by rw [hsplit]; ring)
  rw [hα, add_zero]
  have hX : 0 ≤ L ^ ((q : ℝ) / 2) * M := mul_nonneg (Real.rpow_nonneg hL0 _) hM
  have hKq : 0 ≤ K ^ ((q : ℝ) / 2) := Real.rpow_nonneg hK _
  have hfin : I + K ^ ((q : ℝ) / 2) * (L ^ ((q : ℝ) / 2) * M) + K * (L ^ ((q : ℝ) / 2) * M) ≤
      (1 + K ^ ((q : ℝ) / 2) + K) * (I + L ^ ((q : ℝ) / 2) * M) := by
    have h1 := mul_nonneg (add_nonneg hKq hK) hI0
    linear_combination h1 + hX
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl hγ) hβ).trans hfin) hC

/-- The moment recursion on a given probability space (the constant of
`flowMoment_recursion_le_uniform`). -/
theorem flowMoment_recursion_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (d : ℕ) {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (𝒢 : Filtration ℕ mΩ) (δ : ℕ → ℝ) (N : ℕ) (Y : ℕ → Ω → F)
      (A : ℕ → Ω → F → G) (z : F → EuclideanSpace ℝ (Fin d))
      (Φ : ℕ → F → G →L[ℝ] EuclideanSpace ℝ (Fin d))
      (Z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (g : ℕ → Ω → ℝ) (M : ℝ),
      (∀ k < N, 0 ≤ δ k) → ∑ k ∈ range N, δ k ≤ T →
      Continuous z → (∀ k < N, Continuous (Φ k)) → (∀ k < N, Measurable[𝒢 k] (Y k)) →
      (∀ k < N, ∀ ω, Continuous (A k ω)) → (∀ k < N, ∀ y, Measurable fun ω => A k ω y) →
      (∀ k < N, Indep (⨆ y, MeasurableSpace.comap (fun ω => A k ω y) inferInstance) (𝒢 k) P) →
      (∀ k < N, ∀ y, Integrable (fun ω => A k ω y) P ∧ ∫ ω, A k ω y ∂P = 0) →
      (∀ k < N, ∀ ω, Z k ω = z (Y k ω)) →
      (∀ k < N, ∀ ω, Z (k + 1) ω = Z k ω + Φ k (Y k ω) (A k ω (Y k ω))) →
      MemLp (Z 0) q P →
      (∀ k < N, Measurable[𝒢 k] (g k)) → (∀ k < N, ∀ ω, 0 ≤ g k ω) →
      (∀ k < N, Integrable (fun ω => g k ω ^ q) P) → (∀ k < N, ∫ ω, g k ω ^ q ∂P ≤ M) →
      (∀ k < N, ∀ m : ℕ, m = 2 ∨ m = q → ∀ H : Ω → ℝ≥0∞, Measurable[𝒢 k] H →
        ∫⁻ ω, H ω * ‖Φ k (Y k ω) (A k ω (Y k ω))‖ₑ ^ m ∂P ≤
          ∫⁻ ω, H ω * (ENNReal.ofReal (K * δ k ^ ((m : ℝ) / 2)) *
            (‖Z k ω‖ₑ ^ m + ‖g k ω‖ₑ ^ m)) ∂P) →
      MemLp (Z N) q P ∧ ∫ ω, ‖Z N ω‖ ^ q ∂P ≤
        C * ((∫ ω, ‖Z 0 ω‖ ^ q ∂P) + (∑ k ∈ range N, δ k) ^ ((q : ℝ) / 2) * M) := by
  obtain ⟨C, hC, h⟩ := flowMoment_recursion_le_uniform (F := F) (G := G) d hq hK T
  exact ⟨C, hC, h P⟩

end MatrixChaos
