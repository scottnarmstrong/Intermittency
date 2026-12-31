module

public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyExponent
import MatrixChaos.Energy.L2.Moments
import MatrixChaos.Energy.L2.Pair
import MatrixChaos.Energy.Pair.Moment
import MatrixChaos.Energy.Pair.Decorrelation
import MatrixChaos.Energy.Restart.Integrability
import MatrixChaos.Frozen.tendsto_energyM_energyLimit
import MatrixChaos.Frozen.energy_pair_bounds
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.martingale_energyM
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Kernel.K2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Martingale.Convergence

/-! # Directional second moments of the energy limit

Tonelli relates the finite-time moments to the pair kernel. Conditional expectation and
Fatou transfer the lower and upper estimates, respectively, to the limiting mass. -/

public section

open MeasureTheory Matrix Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos.Comparisons

open Energy

variable {d : ℕ}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private noncomputable def directionalDensity (E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (e : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  e ⬝ᵥ (energyDensity σS2 σΩ2 β E t ω x *ᵥ e)

omit [MeasurableSpace Ω] in
private theorem directionalDensity_nonneg (t : ℝ≥0) (e : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    0 ≤ directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) E t e x ω := by
  rw [directionalDensity, energyDensity_quadratic_eq]
  positivity

private theorem measurable_directionalDensity (hE : IsJointVersion hX β E) (t : ℝ≥0)
    (e : Fin d → ℝ) :
    Measurable (Function.uncurry
      (directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) E t e)) := by
  change Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω =>
    e ⬝ᵥ (energyDensity σS2 σΩ2 β E t p.2 p.1 *ᵥ e)
  simp_rw [energyDensity_quadratic_eq]
  exact (measurable_energyPair_quadratic σS2 σΩ2 β t e).comp ((hE.1 t).comp measurable_swap)

private theorem ae_directional_mass (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (t : ℝ≥0) (e : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal ((e ⬝ᵥ (energyM σS2 σΩ2 β E t (A.indicator 1) ω *ᵥ e)) ^ 2) =
      (∫⁻ x in A, ENNReal.ofReal
        (directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) E t e x ω)) ^ 2 := by
  let ρ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict A
  let q := directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) E t e
  filter_upwards [ae_locallyIntegrable_energyDensity hd hS hΩ hk hk1 hE t] with ω hω
  have hi (i j) : Integrable (fun x => energyDensity σS2 σΩ2 β E t ω x i j) ρ :=
    ((hω i j).integrableOn_isCompact hAb.isCompact_closure).mono_set subset_closure
  have hqω : Integrable (fun x => q x ω) ρ := by
    simp only [q, directionalDensity, dotProduct, mulVec]
    exact integrable_finsetSum _ fun i _ =>
      (integrable_finsetSum _ fun j _ => (hi i j).mul_const _).const_mul _
  have hscalar : e ⬝ᵥ (energyM σS2 σΩ2 β E t (A.indicator 1) ω *ᵥ e) =
      ∫ x, q x ω ∂ρ := by
    simp only [q, directionalDensity, dotProduct, mulVec, energyL2_energyM_apply hAm,
      integral_finsetSum _ (fun i _ =>
        (integrable_finsetSum _ fun j _ => (hi i j).mul_const _).const_mul _),
      integral_const_mul, integral_finsetSum _ (fun j _ => (hi _ j).mul_const _), integral_mul_const, ρ]
  rw [hscalar, ENNReal.ofReal_pow (integral_nonneg fun x => directionalDensity_nonneg t e x ω),
    ofReal_integral_eq_lintegral_ofReal hqω (.of_forall fun x => directionalDensity_nonneg t e x ω)]

private noncomputable def directionalPair (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (t : ℝ≥0) (e : Fin d → ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ℝ≥0∞ :=
  let q := directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β)
    (fun u ω z => sepChaos hX β u z ω) t e
  ENNReal.ofReal (∫ ω, q p.1 ω * q p.2 ω ∂P)

private theorem directionalPair_eq (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (t : ℝ≥0) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    let q := directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) E t e
    directionalPair hX β t e p =
      ∫⁻ ω, ENNReal.ofReal (q p.1 ω) * ENNReal.ofReal (q p.2 ω) ∂P := by
  let q₀ := directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β)
    (fun u ω z => sepChaos hX β u z ω) t e
  have hn (x ω) : 0 ≤ q₀ x ω := directionalDensity_nonneg t e x ω
  have hi : Integrable (fun ω => q₀ p.1 ω * q₀ p.2 ω) P :=
    (integral_energyDensity_pair_le_moment hd hS hΩ hk hk1 hX β t p.1 p.2 he).1
  unfold directionalPair
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => mul_nonneg (hn _ _) (hn _ _))]
  refine lintegral_congr_ae ?_
  filter_upwards [hE.2 t p.1, hE.2 t p.2] with ω hx hy
  rw [ENNReal.ofReal_mul (hn p.1 ω)]
  simp only [q₀, directionalDensity, energyDensity, hx, hy]

omit [IsProbabilityMeasure P] in
private theorem lintegral_directional_square {Y : Type*} [MeasurableSpace Y]
    [SFinite P] (ρ : Measure Y) [SFinite ρ] {Q : Y → Ω → ℝ≥0∞}
    (hQ : Measurable (Function.uncurry Q)) :
    Measurable (fun p : Y × Y => ∫⁻ ω, Q p.1 ω * Q p.2 ω ∂P) ∧
      (∫⁻ ω, (∫⁻ x, Q x ω ∂ρ) ^ 2 ∂P) =
        ∫⁻ p, ∫⁻ ω, Q p.1 ω * Q p.2 ω ∂P ∂ρ.prod ρ := by
  have hQQ : Measurable fun z : (Y × Y) × Ω => Q z.1.1 z.2 * Q z.1.2 z.2 :=
    (hQ.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hQ.comp (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨hQQ.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap hQQ.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hQω : Measurable fun x => Q x ω := hQ.comp measurable_prodMk_right
  rw [lintegral_prod_mul hQω.aemeasurable hQω.aemeasurable, pow_two]

private theorem directional_pair_moment (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk : SatisfiesK1 k₀) (hk1 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (t : ℝ≥0) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    Measurable (directionalPair hX β t e) ∧
      (∫⁻ ω, ENNReal.ofReal ((e ⬝ᵥ (energyM σS2 σΩ2 β E t (A.indicator 1) ω *ᵥ e)) ^ 2)
        ∂P) = ∫⁻ p, directionalPair hX β t e p ∂(volume.restrict A).prod (volume.restrict A) := by
  let Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ≥0∞ := fun x ω => ENNReal.ofReal
    (directionalDensity (σS2 := σS2) (σΩ2 := σΩ2) (β := β) E t e x ω)
  have hQ : Measurable (Function.uncurry Q) := (measurable_directionalDensity hE t e).ennreal_ofReal
  have hpair (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      directionalPair hX β t e p = ∫⁻ ω, Q p.1 ω * Q p.2 ω ∂P :=
    directionalPair_eq hd hS hΩ hk hk1 hE t he p
  let ρ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict A
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
  have HT := lintegral_directional_square (P := P) ρ hQ
  refine ⟨?_, ?_⟩
  · rw [funext hpair]
    exact HT.1
  · calc
      _ = ∫⁻ ω, (∫⁻ x, Q x ω ∂ρ) ^ 2 ∂P :=
        lintegral_congr_ae (ae_directional_mass hd hS hΩ hk hk1 hE hAm hAb t e)
      _ = ∫⁻ p, ∫⁻ ω, Q p.1 ω * Q p.2 ω ∂P ∂ρ.prod ρ := HT.2
      _ = _ := lintegral_congr fun p => (hpair p).symm

omit [IsProbabilityMeasure P] in
private theorem condExp_congr_sum {ι : Type*} [Countable ι] (s : Finset ι) {f g : ι → Ω → ℝ}
    {m : MeasurableSpace Ω} (hf : ∀ i ∈ s, Integrable (f i) P)
    (h : ∀ i, P[f i | m] =ᵐ[P] g i) :
    P[fun ω => ∑ i ∈ s, f i ω | m] =ᵐ[P] fun ω => ∑ i ∈ s, g i ω := by
  let _ := mΩ
  have he : (∑ i ∈ s, f i) = fun ω => ∑ i ∈ s, f i ω :=
    funext fun ω => Finset.sum_apply ω s f
  rw [← he]
  filter_upwards [condExp_finsetSum hf m, ae_all_iff.2 h] with ω hω hω'
  simpa only [Finset.sum_apply, hω'] using hω

omit [IsProbabilityMeasure P] in
private theorem directional_condExp {M L : Ω → Matrix (Fin d) (Fin d) ℝ}
    {m : MeasurableSpace Ω} (hL : ∀ i j, Integrable (fun ω => L ω i j) P)
    (h : ∀ i j, P[fun ω => L ω i j | m] =ᵐ[P] fun ω => M ω i j)
    (e : Fin d → ℝ) :
    P[fun ω => e ⬝ᵥ (L ω *ᵥ e) | m] =ᵐ[P] fun ω => e ⬝ᵥ (M ω *ᵥ e) := by
  let _ := mΩ
  simp only [dotProduct, mulVec]
  refine condExp_congr_sum _ (fun i _ =>
    (integrable_finsetSum _ fun j _ => (hL i j).mul_const _).const_mul _) fun i => ?_
  have hinner : P[fun ω => ∑ j, L ω i j * e j | m] =ᵐ[P]
      fun ω => ∑ j, M ω i j * e j := by
    refine condExp_congr_sum _ (fun j _ => (hL i j).mul_const _) fun j => ?_
    have he : (fun ω => L ω i j * e j) = e j • (fun ω => L ω i j) :=
      funext fun _ => mul_comm _ _
    rw [he]
    exact (condExp_smul (e j) (fun ω => L ω i j) m).trans
      ((h i j).mono fun ω hω => by simp only [Pi.smul_apply, smul_eq_mul, hω, mul_comm])
  exact (condExp_smul (e i) (fun ω => ∑ j, L ω i j * e j) m).trans
    (hinner.mono fun ω hω => by simp only [Pi.smul_apply, smul_eq_mul, hω])

omit [IsProbabilityMeasure P] in
private theorem directional_integrable {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : ∀ i j, Integrable (fun ω => L ω i j) P) (e : Fin d → ℝ) :
    Integrable (fun ω => e ⬝ᵥ (L ω *ᵥ e)) P := by
  simp only [dotProduct, mulVec]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hL i j).mul_const _).const_mul _

omit [IsProbabilityMeasure P] in
private theorem lintegral_directional_sq_le {f g : Ω → ℝ} {m : MeasurableSpace Ω}
    (hg : Integrable g P) (h : P[g | m] =ᵐ[P] f) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P := by
  let _ := mΩ
  have heq {u : Ω → ℝ} (hu : AEStronglyMeasurable u P) :
      eLpNorm u 2 P ^ 2 = ∫⁻ ω, ENNReal.ofReal (u ω ^ 2) ∂P := by
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := u) (p := 2) two_ne_zero hu
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using this
  rw [← heq (integrable_condExp.congr h).aestronglyMeasurable, ← heq hg.aestronglyMeasurable,
    ← eLpNorm_congr_ae h]
  exact pow_le_pow_left₀ zero_le (eLpNorm_condExp_le_eLpNorm _ one_le_two) 2

private theorem directional_mass_limit (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (ha : energyExponent d σS2 β < 2 * d) (hE : IsJointVersion hX β E)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hAm : MeasurableSet A) (hAb : Bornology.IsBounded A)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) (e : Fin d → ℝ) :
    let M := fun (n : ℕ) ω => e ⬝ᵥ (energyM σS2 σΩ2 β E n (A.indicator 1) ω *ᵥ e)
    let L := fun ω => e ⬝ᵥ (symRadonApply (ν ω) (dens ω) A *ᵥ e)
    Integrable L P ∧ (∀ n, Integrable (M n) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      ∀ n, (∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P := by
  let M := fun (t : ℝ≥0) ω => energyM σS2 σΩ2 β E t (A.indicator 1) ω
  let L := fun ω => symRadonApply (ν ω) (dens ω) A
  let F := augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)
  let G : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun n => F n, fun _ _ h => F.mono (Nat.cast_le.mpr h), fun n => F.le n⟩
  have hmart := (martingale_energyM hd hS hΩ (SatisfiesK2.satisfiesK1 hd hk)
    (Kernel.k2_apply_zero hk) hX hβ hE (f := A.indicator 1)
    (measurable_one.indicator hAm) ⟨1, fun x => by by_cases hx : x ∈ A <;> simp [hx]⟩
    (hAb.subset Set.support_indicator_subset)
    (Set.indicator_nonneg fun _ _ => zero_le_one)).1
  obtain ⟨q, hq, h⟩ := tendsto_energyM_energyLimit hd hS hΩ hk hX hβ ha
  obtain ⟨hLp, hlim, -⟩ := h A hAm hAb ν dens hν
  obtain ⟨hlim, hpoint⟩ := hlim E hE
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  have hi (i j) : Integrable (fun ω => L ω i j) P := (hLp i j).integrable hq1
  refine ⟨directional_integrable hi e, fun n => directional_integrable
    (fun i j => (hmart i j).integrable n) e, ?_, ?_⟩
  · filter_upwards [hpoint] with ω hω
    have hc : Continuous fun B : Matrix (Fin d) (Fin d) ℝ => e ⬝ᵥ (B *ᵥ e) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact (hc.tendsto _).comp hω
  · intro n
    have hce (i j : Fin d) : P[fun ω => L ω i j | G n] =ᵐ[P] fun ω => M n ω i j := by
      have hm : Martingale (fun (n : ℕ) ω => M n ω i j) G P :=
        ⟨fun n => (hmart i j).stronglyMeasurable n,
          fun _ _ h => (hmart i j).condExp_ae_eq (Nat.cast_le.mpr h)⟩
      have hconv := (hlim i j).comp
        (tendsto_natCast_atTop_atTop (R := ℝ≥0))
      have ht : Tendsto (fun n : ℕ => eLpNorm (fun ω => M n ω i j - L ω i j) 1 P)
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
          (fun _ => zero_le) fun _ => eLpNorm_le_eLpNorm_of_exponent_le hq1
      exact (hm.eq_condExp_of_tendsto_eLpNorm (hi i j) ht n).symm
    exact lintegral_directional_sq_le (directional_integrable hi e) (directional_condExp hi hce e)

/-- Comparison with the spatial singularity for the second moment in any unit direction.
The lower estimate uses only separations less than one. -/
theorem energyLimit_directional_moment_bounds (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) {β : ℝ} (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ha : energyExponent d σS2 β < 2 * d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (ν : Ω → Measure (EuclideanSpace ℝ (Fin d)))
        (dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsEnergyLimit hX β ν dens →
      ∀ (A : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet A → Bornology.IsBounded A →
      ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
        let L := fun ω => e ⬝ᵥ (symRadonApply (ν ω) (dens ω) A *ᵥ e)
        let ρ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict A
        let a := energyExponent d σS2 β
        Integrable L P ∧
        ENNReal.ofReal c * (∫⁻ p in {p | ‖p.1 - p.2‖ < 1},
          ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a)) ∂ρ.prod ρ) ≤
          (∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P) ∧
        (∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P) ≤
          ∫⁻ p, ENNReal.ofReal ((min ‖p.1 - p.2‖ 1) ^ (-a)) ∂ρ.prod ρ := by
  obtain ⟨c, hc, hpair⟩ := energy_pair_bounds hd hS hΩ hβ k₀
  refine ⟨c, hc, ?_⟩
  intro φ hk Ω mΩ P hP X hX ν dens hν A hAm hAb e he
  let ρ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict A
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 hAb.measure_lt_top.ne
  let a := energyExponent d σS2 β
  let L := fun ω => e ⬝ᵥ (symRadonApply (ν ω) (dens ω) A *ᵥ e)
  have hk₁ := SatisfiesK2.satisfiesK1 hd hk
  have hk₀1 := Kernel.k2_apply_zero hk
  have hσ : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  obtain ⟨E, -, hE⟩ := exists_isJointVersion_sepChaos hd hS.le hΩ hσ hk₁ hk₀1 hX β
  let M := fun (n : ℕ) ω => e ⬝ᵥ (energyM σS2 σΩ2 β E n (A.indicator 1) ω *ᵥ e)
  let J := fun n : ℕ => directionalPair hX β n e
  obtain ⟨hiL, hiM, hae, hce⟩ := directional_mass_limit hd hS hΩ hk hβ ha hE hAm hAb hν e
  have hJ (n : ℕ) : Measurable (J n) ∧
      (∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂P) = ∫⁻ p, J n p ∂ρ.prod ρ :=
    directional_pair_moment hd hS hΩ hk₁ hk₀1 hE hAm hAb n he
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hne : ∀ᵐ p ∂ρ.prod ρ, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      (.of_forall fun x => (ae_restrict_of_ae (Measure.ae_ne volume x)).mono fun _ hy => hy.symm)
  refine ⟨hiL, ?_, ?_⟩
  · have hfatou : ∫⁻ p, liminf (fun n => J n p) atTop ∂ρ.prod ρ ≤
        ∫⁻ ω, ENNReal.ofReal (L ω ^ 2) ∂P :=
      (lintegral_liminf_le fun n => (hJ n).1).trans
        (liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hJ n).2 ▸ hce n))
    have hset : MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖p.1 - p.2‖ < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    change ENNReal.ofReal c * (∫⁻ p in _, ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a)) ∂ρ.prod ρ) ≤ _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hset]
    refine (lintegral_mono_ae ?_).trans hfatou
    filter_upwards [hne] with p hp
    refine Set.indicator_apply_le' (fun hpr => ?_) fun _ => zero_le
    have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    rw [← ENNReal.ofReal_mul hc.le]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop ⌈Real.log (1 / ‖p.1 - p.2‖)⌉₊] with n hn
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc.le)).trans
      (ENNReal.ofReal_le_ofReal (hpair φ hk P X hX n e he p.1 p.2 hr hpr).2.1)
    rw [min_eq_right hn, Real.rpow_def_of_pos hr, Real.exp_le_exp]
    have hceil := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.log (1 / ‖p.1 - p.2‖)))
      (energyL2_exponent_nonneg (d := d) hS.le β)
    rw [one_div, Real.log_inv] at hceil ⊢
    dsimp only [a]
    linarith only [hceil]
  · have hpoint : ∀ᵐ ω ∂P, liminf (fun n => ENNReal.ofReal (M n ω ^ 2)) atTop =
        ENNReal.ofReal (L ω ^ 2) :=
      hae.mono fun ω hω => (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq
    rw [← lintegral_congr_ae hpoint]
    refine (lintegral_liminf_le' fun n => (hiM n).aemeasurable.pow_const 2 |>.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
    rw [(hJ n).2]
    exact lintegral_mono_ae (hne.mono fun p hp => ENNReal.ofReal_le_ofReal
      (energyL2_integral_pair_le hd hS hΩ hk hX β n he hp))

end MatrixChaos.Comparisons
