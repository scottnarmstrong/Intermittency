module

public import MatrixChaos.Separable.Radon1.Lengths
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Separable.KernelEst.Integrability
import MatrixChaos.Separable.Mart.Fubini
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import MatrixChaos.Common.ContMart.L2.Convergence

/-! # The spatial martingale of directional lengths

Under (K2), the normalized length mass over the closed cube in Section 8, line 41,
has uniformly bounded second moments. The same argument applies to compact sets.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit mΩ in
private theorem normalizedLength_nonneg (e : Fin d → ℝ) (t : ℝ≥0)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ radonNormalizedLength σS2 σΩ2 β E e t ω x := by
  exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

private theorem martingale_normalizedLength (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Martingale (fun t ω => radonNormalizedLength σS2 σΩ2 β E e t ω x)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))) P := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  refine ⟨fun n => (measurable_radonNormalizedLength_past hE hk₁ e n x).stronglyMeasurable,
    fun s n hsn => ?_⟩
  let u := n - s
  have hn : s + u = n := add_tsub_cancel_of_le hsn
  have h := condExp_radon_length hd hS hΩ hne hk hk₁ hE he s u x
  dsimp only at h
  rw [hn] at h
  let a := β ^ 2 * tensorAExp d σS2 σΩ2 1
  change P[(fun ω => Real.exp (-(a * n)) * euclidNorm (E n ω x *ᵥ e)) | ℱ s] =ᵐ[P]
    fun ω => Real.exp (-(a * s)) * euclidNorm (E s ω x *ᵥ e)
  have hscale := condExp_smul (μ := P) (Real.exp (-(a * n)))
    (fun ω => euclidNorm (E n ω x *ᵥ e)) (ℱ s)
  refine hscale.trans ?_
  filter_upwards [h] with ω hω
  rw [Pi.smul_apply, smul_eq_mul, hω, ← mul_assoc, ← Real.exp_add]
  have htime := congrArg (fun t : ℝ≥0 => (t : ℝ)) hn
  simp only [NNReal.coe_add] at htime
  congr 2
  rw [← htime]
  ring

private theorem measurable_radon_mass_swap (hE : IsJointVersion hX β E)
    (e : Fin d → ℝ) (t : ℝ≥0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω =>
      radonNormalizedLength σS2 σΩ2 β E e t p.2 p.1) := by
  have hm := measurable_radonNormalizedLength hE e t
  have hswap := @measurable_swap (EuclideanSpace ℝ (Fin d)) Ω inferInstance mΩ
  exact (hm.comp hswap : Measurable
    (Function.uncurry (radonNormalizedLength σS2 σΩ2 β E e t) ∘ Prod.swap))

private theorem radon_mass_fubini (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (t : ℝ≥0) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω =>
      radonNormalizedLength σS2 σΩ2 β E e t p.2 p.1) (μ.prod P) := by
  let Y := radonNormalizedLength σS2 σΩ2 β E e
  have hm := measurable_radon_mass_swap hE e t
  have h (x : EuclideanSpace ℝ (Fin d)) :=
    (radon_normalizedLength_moments hd hS hΩ hne hk hk₁ hE he t x).1
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun x => (h x).1, ?_⟩
  have heq (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, ‖Y t ω x‖ ∂P = 1 := by
    refine (integral_congr_ae (.of_forall fun ω => Real.norm_of_nonneg ?_)).trans (h x).2
    exact normalizedLength_nonneg e t ω x
  change Integrable (fun x => ∫ ω, ‖Y t ω x‖ ∂P) μ
  simpa only [heq] using integrable_const (1 : ℝ) (μ := μ)

/-- The spatial mass has expectation equal to the volume of the domain. -/
theorem integral_radonLength_mass (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (t : ℝ≥0) :
    let m := fun ω => ∫ x in D, radonNormalizedLength σS2 σΩ2 β E e t ω x
    Integrable m P ∧ ∫ ω, m ω ∂P = volume.real D := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  have h := radon_mass_fubini hd hS hΩ hne hk hk₁ hE he μ t
  refine ⟨h.integral_prod_right, ?_⟩
  change (∫ ω, ∫ x, radonNormalizedLength σS2 σΩ2 β E e t ω x ∂μ ∂P) = _
  rw [← integral_integral_swap h]
  simp only [(radon_normalizedLength_moments hd hS hΩ hne hk hk₁ hE he t _).1.2,
    integral_const, smul_eq_mul, mul_one, μ, measureReal_restrict_apply_univ]

/-- The spatially integrated normalized length is a martingale. -/
theorem martingale_radonLength_mass (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk : SatisfiesK1 k₀) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    Martingale (fun t ω => ∫ x in D, radonNormalizedLength σS2 σΩ2 β E e t ω x)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))) P := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  refine sepMart_martingale_integral (μ := μ) _ (fun t => ?_) (fun t => ?_)
    (fun t => radon_mass_fubini hd hS hΩ hne hk hk₁ hE he μ t)
    (.of_forall (martingale_normalizedLength hd hS hΩ hne hk hk₁ hE he))
  · exact le_sup_right
  · exact measurable_radon_mass_swap hE e t

/-- The spatial mass has uniformly bounded second moments when `α_β < d`. -/
theorem integral_radonLength_mass_sq_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    ∃ C : ℝ, ∀ t : ℝ≥0,
      let m := fun ω => ∫ x in D, radonNormalizedLength σS2 σΩ2 β E e t ω x
      Integrable (fun ω => m ω ^ 2) P ∧ ∫ ω, m ω ^ 2 ∂P ≤ C := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  let b := β ^ 2 * tensorB d σS2
  have hb : b < d := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)) hα
    unfold tensorB tensorC
    have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    apply (div_le_iff₀ (by linarith : 0 < (d : ℝ) + 2)).mpr
    nlinarith only [mul_nonneg hS hd', mul_nonneg hΩ hd', hΩ]
  let K := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    Real.exp b * (min ‖p.1 - p.2‖ 1) ^ (-b)
  have hKint : Integrable K (μ.prod μ) := by
    have h := integrableOn_min_norm_sub_rpow_neg (by omega : 1 ≤ d) hD hb
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact h.const_mul _
  have hne_ae : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    have hp : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    exact (Measure.ae_prod_iff_ae_ae hp).2
      (.of_forall fun x => (μ.ae_ne x).mono fun _ h => Ne.symm h)
  refine ⟨∫ p, K p ∂(μ.prod μ), fun t => ?_⟩
  let Y := radonNormalizedLength σS2 σΩ2 β E e t
  let m := fun ω => ∫ x, Y ω x ∂μ
  let g (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω) :=
    Y q.2 q.1.1 * Y q.2 q.1.2
  have hf₁ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
      (q.1.1, q.2)) := measurable_fst.fst.prodMk measurable_snd
  have hf₂ : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
      (q.1.2, q.2)) := measurable_fst.snd.prodMk measurable_snd
  have hm := measurable_radon_mass_swap hE e t
  have hg₁ := hm.comp hf₁
  have hg₂ := hm.comp hf₂
  have hg : Measurable g := hg₁.mul hg₂
  have hY₀ (ω x) : 0 ≤ Y ω x := normalizedLength_nonneg e t ω x
  have hg₀ (q) : 0 ≤ g q := mul_nonneg (hY₀ _ _) (hY₀ _ _)
  let J := fun p => ∫ ω, g (p, ω) ∂P
  have hJ₀ p : 0 ≤ J p := integral_nonneg fun ω => hg₀ (p, ω)
  have hJle : J ≤ᵐ[μ.prod μ] K := hne_ae.mono fun p hp =>
    (integral_radon_length_pair_le hd hS hΩ hne hk hk₁ hE he t p.1 p.2 hp).2
  have hJint : Integrable J (μ.prod μ) :=
    hKint.mono' hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable <|
      hJle.mono fun p hp => (Real.norm_of_nonneg (hJ₀ p)).trans_le hp
  have hgint : Integrable g ((μ.prod μ).prod P) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).2 ⟨hne_ae.mono fun p hp =>
      (integral_radon_length_pair_le hd hS hΩ hne hk hk₁ hE he t p.1 p.2 hp).1, ?_⟩
    apply hJint.congr
    exact .of_forall fun p => integral_congr_ae
      (.of_forall fun ω => (Real.norm_of_nonneg (hg₀ (p, ω))).symm)
  have heq (ω : Ω) : m ω ^ 2 = ∫ p, g (p, ω) ∂(μ.prod μ) := by
    change (∫ x, Y ω x ∂μ) ^ 2 = ∫ p, Y ω p.1 * Y ω p.2 ∂(μ.prod μ)
    rw [integral_prod_mul, sq]
  change Integrable (fun ω => m ω ^ 2) P ∧ ∫ ω, m ω ^ 2 ∂P ≤ _
  simp_rw [heq]
  refine ⟨hgint.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hgint]
  exact integral_mono_ae hJint hKint hJle

/-- The limit of the spatial martingale has the volume of the domain as its mean.
It is positive with positive probability when that volume is positive. -/
theorem exists_radonLength_mass_limit (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (hα : β ^ 2 * tensorC σS2 σΩ2 < d) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hDpos : 0 < volume D) :
    ∃ L : Ω → ℝ, MemLp L 2 P ∧ (∫ ω, L ω ∂P) = volume.real D ∧ 0 < P {ω | 0 < L ω} ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∫ x in D,
        radonNormalizedLength σS2 σΩ2 β E e n ω x) atTop (𝓝 (L ω))) ∧
      Tendsto (fun t : ℝ≥0 => eLpNorm
        ((fun ω => ∫ x in D, radonNormalizedLength σS2 σΩ2 β E e t ω x) - L) 2 P)
        atTop (𝓝 0) := by
  let m := fun (t : ℝ≥0) ω => ∫ x in D, radonNormalizedLength σS2 σΩ2 β E e t ω x
  let hK := SatisfiesK2.satisfiesK1 hd hk
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hM : Martingale m ℱ P := martingale_radonLength_mass hd hS hΩ hne hK hk₁ hE he hD
  obtain ⟨C, hC⟩ := integral_radonLength_mass_sq_le hd hS hΩ hne hk hk₁ hE hα he hD
  have hLp (t : ℝ≥0) : MemLp (m t) 2 P :=
    (memLp_two_iff_integrable_sq (hM.integrable t).aestronglyMeasurable).2 (hC t).1
  obtain ⟨L, hL, hae, hlim, hce⟩ := ContMart.exists_tendsto_eLpNorm_of_martingale_L2_bdd
    hM ⟨C, fun t => (hC t).2⟩ hLp
  have hmean : ∫ ω, L ω ∂P = volume.real D := calc
    _ = ∫ ω, (P[L | ℱ 0]) ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, m 0 ω ∂P := integral_congr_ae (hce 0)
    _ = _ := (integral_radonLength_mass hd hS hΩ hne hK hk₁ hE he hD 0).2
  have hann : 0 ≤ᵐ[P] L := hae.mono fun ω hω => le_of_tendsto_of_tendsto'
    tendsto_const_nhds hω fun n => integral_nonneg fun x => normalizedLength_nonneg e n ω x
  have hsupport : 0 < P (Function.support L) := by
    apply (integral_pos_iff_support_of_nonneg_ae hann (hL.integrable one_le_two)).1
    rw [hmean, Measure.real]
    exact ENNReal.toReal_pos hDpos.ne' hD.measure_lt_top.ne
  refine ⟨L, hL, hmean, ?_, hae, hlim⟩
  have heq : Function.support L =ᵐ[P] {ω | 0 < L ω} :=
    hann.mono fun ω hω => propext (ne_iff_lt_or_gt.trans
      (or_iff_right (not_lt.mpr hω)))
  rw [← measure_congr heq]
  exact hsupport

/-- On an event of positive probability the integrated length eventually exceeds
`exp (α₁ n / 2)`. -/
theorem measure_radonLength_mass_eventually_ge_exp_pos
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hk₁ : k₀ 0 = 1)
    (hE : IsJointVersion hX β E) (hβ : β ≠ 0) (hα : β ^ 2 * tensorC σS2 σΩ2 < d)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsCompact D) (hDpos : 0 < volume D) :
    0 < P {ω | ∀ᶠ n : ℕ in atTop, Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 1 * n / 2) ≤
      ∫ x in D, euclidNorm (E n ω x *ᵥ e)} := by
  let a := β ^ 2 * tensorAExp d σS2 σΩ2 1
  let m := fun (t : ℝ≥0) ω => ∫ x in D, radonNormalizedLength σS2 σΩ2 β E e t ω x
  obtain ⟨L, _, _, hLpos, hlim, _⟩ :=
    exists_radonLength_mass_limit hd hS hΩ hne hk hk₁ hE hα he hD hDpos
  have ha : 0 < a := radon_lengthExponent_pos hd hS hΩ hne hβ
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(a * n / 2))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => a * n / 2) atTop atTop := by
      simpa only [div_eq_mul_inv, mul_right_comm a] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos ha)
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  refine hLpos.trans_le (measure_mono_ae ?_)
  filter_upwards [hlim] with ω hω hpos
  have hpos' : 0 < L ω := hpos
  have hm : ∀ᶠ n : ℕ in atTop, L ω / 2 < m n ω := hω.eventually (eventually_gt_nhds (half_lt_self hpos'))
  have hx : ∀ᶠ n : ℕ in atTop, Real.exp (-(a * n / 2)) < L ω / 2 :=
    hexp.eventually (eventually_lt_nhds (half_pos hpos'))
  filter_upwards [hm, hx] with n hn hx
  have hmass : m n ω = Real.exp (-(a * n)) * ∫ x in D, euclidNorm (E n ω x *ᵥ e) := by
    unfold m radonNormalizedLength
    simp only [NNReal.coe_natCast, integral_const_mul, a]
  have hle := mul_le_mul_of_nonneg_left (le_of_lt (hx.trans hn)) (Real.exp_pos (a * n)).le
  rw [hmass, ← Real.exp_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hle
  rw [show a * n + -(a * n / 2) = a * n / 2 by ring] at hle
  exact hle

end MatrixChaos.Separable
