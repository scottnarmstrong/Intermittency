module

public import MatrixChaos.Ext.Statements.Expansion
import MatrixChaos.Ext.Statements.TwoMapBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! # The composition of two random maps close to the identity

Step 1 of the proof of Lemma 3.5: if `Φ ε` satisfies (H1) or (H2) and `ε⁻¹ (Y ε - id) → χ`, then
`ε⁻² ((Φ ε - id) ∘ Y ε - (Φ ε - id)) → s c₀ Dψ χ` in `L^p(P; C^0(K))`.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

variable {Ω E : Type*} [MeasurableSpace Ω]

/-- A family of random variables with bounded moments of every order. -/
private structure Tame (P : Measure Ω) (A : ℝ → Ω → ℝ≥0∞) : Prop where
  meas : ∀ᶠ ε in 𝓝[>] 0, Measurable (A ε)
  bdd : ∀ p : ℝ, 1 ≤ p → LpBdd P (𝓝[>] 0) p A

/-- A family of random variables which tends to zero in one `L^p`. -/
private structure Small (P : Measure Ω) (p : ℝ) (A : ℝ → Ω → ℝ≥0∞) : Prop where
  meas : ∀ᶠ ε in 𝓝[>] 0, Measurable (A ε)
  small : LpSmall P (𝓝[>] 0) p A

variable {P : Measure Ω} {p : ℝ} {A B : ℝ → Ω → ℝ≥0∞} {c : ℝ → ℝ≥0∞}

private theorem Tame.mul (hA : Tame P A) (hB : Tame P B) : Tame P fun ε ω => A ε ω * B ε ω :=
  ⟨by filter_upwards [hA.meas, hB.meas] with ε h1 h2 using h1.mul h2, fun p hp =>
    (hA.bdd (2 * p) (by linarith)).mul (hB.bdd (2 * p) (by linarith)) (by linarith) hA.meas hB.meas⟩

private theorem Tame.const_mul (hA : Tame P A) (hp : 1 ≤ p) (hc : Tendsto c (𝓝[>] 0) (𝓝 0)) :
    Small P p fun ε ω => c ε * A ε ω :=
  ⟨hA.meas.mono fun _ h => h.const_mul _, (hA.bdd p hp).small_const_mul (by linarith) hc hA.meas⟩

private theorem Small.mul (hA : Small P (2 * p) A) (hB : Tame P B) (hp : 1 ≤ p) :
    Small P p fun ε ω => A ε ω * B ε ω :=
  ⟨by filter_upwards [hA.meas, hB.meas] with ε h1 h2 using h1.mul h2,
    hA.small.mul_bdd (hB.bdd (2 * p) (by linarith)) (by linarith) hA.meas hB.meas⟩

private theorem Small.add (hA : Small P p A) (hB : Small P p B) (hp : 1 ≤ p) :
    Small P p fun ε ω => A ε ω + B ε ω :=
  ⟨by filter_upwards [hA.meas, hB.meas] with ε h1 h2 using h1.add h2,
    hA.small.add hB.small hp hA.meas hB.meas⟩

private theorem Small.const_mul (hA : Small P p A) (hp : 1 ≤ p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hc : ∀ᶠ ε in 𝓝[>] 0, c ε ≤ C) : Small P p fun ε ω => c ε * A ε ω :=
  ⟨hA.meas.mono fun _ h => h.const_mul _, hA.small.const_mul (by linarith) hC hc hA.meas⟩

private theorem Small.half [IsProbabilityMeasure P] (hA : Small P (2 * p) A) (hp : 1 ≤ p) :
    Small P p A := ⟨hA.meas, hA.small.of_two_mul (by linarith) hA.meas⟩

private theorem tendsto_ofReal_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    Tendsto (fun ε => ENNReal.ofReal (f ε)) (𝓝[>] 0) (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.comp hf).tendsto 0
  simp only [Function.comp_apply, h0, ENNReal.ofReal_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {D K : Set E} {s c₀ : ℝ} {ψ χ : Ω → E → E} {Φ Y : ℝ → Ω → E → E}

private theorem small_osc {V : Type*} [NormedAddCommGroup V] (hK : IsCompact K) (hp : 1 ≤ p)
    {f : Ω → E → V} (hf : IsRandomField K f) (hm : lpSize P p (fun ω => supNormOn K (f ω)) ≠ ∞) :
    Small P p fun ε ω => oscOn K (√ε) (f ω) := by
  have hp0 : 0 < p := by linarith
  refine ⟨Eventually.of_forall fun ε => hf.measurable_oscOn _, ?_⟩
  refine lpSmall_of_dominated (X := fun ω => 2 * supNormOn K (f ω)) hp0 ?_
    (Eventually.of_forall fun ε => hf.measurable_oscOn _)
    (Eventually.of_forall fun ε ω => oscOn_le _) fun ω => ?_
  · rw [lpSize_const_mul hp0 _ hf.measurable_supNormOn]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hm
  · refine tendsto_oscOn hK (hf.continuousOn ω) ?_
    have h := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds

private theorem tame_const {V : Type*} [NormedAddCommGroup V] (hK : IsCompact K) (hKD : K ⊆ D)
    {f : Ω → E → V} (hf : IsRandomField K f) (hm : HasLocalMoments P D f) :
    Tame P fun _ ω => supNormOn K (f ω) :=
  ⟨Eventually.of_forall fun _ => hf.measurable_supNormOn, fun p hp => .of_const (hm K hKD hK p hp)⟩

/-- The rescaled displacement of `Y` has bounded moments. -/
private theorem tame_displacement (hK : IsCompact K) (hKD : K ⊆ D)
    (hY : ∀ᶠ ε in 𝓝[>] 0, IsRandomSelfMap D (Y ε)) (hχ : IsRandomField D χ)
    (hχm : HasLocalMoments P D χ)
    (hYχ : ∀ p : ℝ, 1 ≤ p → LpSmall P (𝓝[>] 0) p fun ε ω =>
      supNormOn K fun x => ε⁻¹ • (Y ε ω x - x) - χ ω x) :
    Tame P fun ε ω => supNormOn K fun x => ε⁻¹ • (Y ε ω x - x) := by
  have hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsRandomField K fun ω x => ε⁻¹ • (Y ε ω x - x) :=
    hY.mono fun ε h => ((h.field.sub (.of_deterministic continuousOn_id)).const_smul _).mono hKD
  refine ⟨hf.mono fun _ h => h.measurable_supNormOn, fun p hp => ?_⟩
  refine LpBdd.mono (((hYχ p hp).bdd).add (.of_const (hχm K hKD hK p hp)) hp ?_ ?_) (by linarith)
    (Eventually.of_forall fun ε ω => ?_)
  · exact hf.mono fun _ h => (h.sub (hχ.mono hKD)).measurable_supNormOn
  · exact Eventually.of_forall fun _ => (hχ.mono hKD).measurable_supNormOn
  · refine le_trans (le_of_eq (supNormOn_congr fun x _ => ?_)) supNormOn_add_le
    exact (sub_add_cancel _ _).symm

/-- **Two maps** (Step 1 of the proof of Lemma 3.5). Let `Φ ε` and `Y ε` be random maps of the bounded open
set `D` into itself. If `Φ ε` has an expansion of first or second order with the field `ψ`, and
`ε⁻¹ (Y ε - id) → χ` in every `L^q(P; C^0(K))`, then `ε⁻² ((Φ ε - id) ∘ Y ε - (Φ ε - id)) → s c₀ Dψ χ` in
every `L^p(P; C^0(K))`. -/
theorem lpSmall_two_maps [IsProbabilityMeasure P] (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hψ : IsC1RandomField P D ψ) (hΦ : ∀ᶠ ε in 𝓝[>] 0, IsRandomSelfMap D (Φ ε))
    (hexp : ∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p →
      FirstOrderExpansion P K p s c₀ ψ Φ ∨ SecondOrderExpansion P D K p s c₀ ψ Φ)
    (hY : ∀ᶠ ε in 𝓝[>] 0, IsRandomSelfMap D (Y ε)) (hχ : IsRandomField D χ)
    (hχm : HasLocalMoments P D χ) (hK : IsCompact K) (hKD : K ⊆ D)
    (hYχ : ∀ p : ℝ, 1 ≤ p → LpSmall P (𝓝[>] 0) p fun ε ω =>
      supNormOn K fun x => ε⁻¹ • (Y ε ω x - x) - χ ω x)
    (hp : 1 ≤ p) :
    LpSmall P (𝓝[>] 0) p fun ε ω => supNormOn K fun x =>
      (ε ^ 2)⁻¹ • ((Φ ε ω (Y ε ω x) - Y ε ω x) - (Φ ε ω x - x))
        - (s * c₀) • fderiv ℝ (ψ ω) x (χ ω x) := by
  obtain ⟨r, hr, hrD⟩ := hK.exists_cthickening_subset_open hD hKD
  set K' := Metric.cthickening r K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ r → y ∈ K' := fun x hx y hy =>
    Metric.mem_cthickening_of_dist_le y x r K hx (by rwa [dist_eq_norm])
  have h2p : 1 ≤ 2 * p := by linarith
  obtain ⟨a, ρ, d, τ, H⟩ : ∃ a ρ d τ, IdExpansion P D K' (2 * p) (s * c₀) ψ Φ a ρ d τ := by
    rcases hexp K' hrD hK' (2 * p) h2p with h | h
    · exact h.exists_idExpansion hD hrD h2p hψ hΦ
    · exact h.exists_idExpansion hrD h2p hψ hΦ
  -- the building blocks
  have hQ := tame_displacement hK hKD hY hχ hχm hYχ
  have hfψ : IsRandomField K' fun ω => fderiv ℝ (ψ ω) :=
    hψ.field.fderiv_of_contDiffAt hD hrD fun ω x hx => hψ.contDiffAt hD ω (hrD hx)
  have hN := tame_const hK' hrD hfψ hψ.moments_fderiv
  have hX := tame_const hK hKD (hχ.mono hKD) hχm
  have hT (q : ℝ) (hq : 1 ≤ q) : Small P q fun ε ω =>
      supNormOn K fun x => ε⁻¹ • (Y ε ω x - x) - χ ω x :=
    ⟨hY.mono fun ε h => ((((h.field.sub (.of_deterministic continuousOn_id)).const_smul _).sub
      hχ).mono hKD).measurable_supNormOn, hYχ q hq⟩
  have hd := H.field_d.mono hrD
  have hNd : LpBdd P (𝓝[>] (0 : ℝ)) (2 * p) fun _ ω => supNormOn K' (d ω) := .of_const H.moment_d
  have hNdm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Measurable fun ω => supNormOn K' (d ω) :=
    Eventually.of_forall fun _ => hd.measurable_supNormOn
  have hρ : Small P (2 * p) fun ε ω => supNormOn K' (fderiv ℝ (ρ ε ω)) :=
    ⟨H.field_fderiv.mono fun _ h => h.measurable_supNormOn, H.small_fderiv⟩
  have hτ : Small P (2 * p) fun ε ω => supNormOn K' (τ ε ω) :=
    ⟨H.field_τ.mono fun _ h => h.measurable_supNormOn, H.small_τ⟩
  -- the deterministic factors
  have hsq : Tendsto (fun ε : ℝ => ENNReal.ofReal (2 * √ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_ofReal_zero (by fun_prop) (by simp)
  have ha : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a ε‖ₑ ≤ ‖s * c₀‖ₑ + 1 :=
    H.tendsto.enorm.eventually_le_const
      (ENNReal.lt_add_right enorm_ne_top one_ne_zero)
  have hab : Tendsto (fun ε => ‖a ε - s * c₀‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (H.tendsto.sub_const (s * c₀)).enorm
  have hC : ‖s * c₀‖ₑ + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨enorm_ne_top, ENNReal.one_ne_top⟩
  -- the displacements inside `K'`
  have near : Small P p fun ε ω => nearBound K K' ε (a ε) (s * c₀) (Y ε ω) (χ ω) (ψ ω) (ρ ε ω)
      (d ω) (τ ε ω) := by
    have t1 := ((((small_osc hK' h2p hfψ (hψ.moments_fderiv K' hrD hK' _ h2p)).add
      ((hQ.mul hN).const_mul h2p hsq) h2p).mul hQ hp).const_mul hp hC ha)
    have t2 := hρ.mul hQ hp
    have t3 : Small P p fun ε ω => ‖a ε‖ₑ * (supNormOn K' (fderiv ℝ (ψ ω)) *
        supNormOn K fun x => ε⁻¹ • (Y ε ω x - x) - χ ω x) := by
      have h := ((hT _ h2p).mul hN hp).const_mul hp hC ha
      simpa only [mul_comm (supNormOn K' (fderiv ℝ (ψ _)))] using h
    have t4 := (hN.mul hX).const_mul hp hab
    have t5 : Small P p fun ε ω => oscOn K' (√ε) (d ω) +
        ENNReal.ofReal (2 * √ε) * ((supNormOn K fun x => ε⁻¹ • (Y ε ω x - x)) * supNormOn K' (d ω)) :=
      ((small_osc hK' h2p hd H.moment_d).half hp).add
        ⟨by filter_upwards [hQ.meas, hNdm] with ε h1 h2 using (h1.mul h2).const_mul _,
          ((hQ.bdd _ h2p).mul hNd (by linarith) hQ.meas hNdm).small_const_mul (by linarith) hsq
            (by filter_upwards [hQ.meas, hNdm] with ε h1 h2 using h1.mul h2)⟩ hp
    have t6 := (hτ.half hp).const_mul (c := fun _ => 2) hp ENNReal.ofNat_ne_top
      (Eventually.of_forall fun _ => le_rfl)
    exact ((((t1.add t2 hp).add t3 hp).add t4 hp).add t5 hp).add t6 hp
  -- the large displacements
  have far : Small P p fun ε ω => farBound K K' ε r (s * c₀) (Metric.diam D) (Y ε ω) (χ ω)
      (ψ ω) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((ε ^ 2)⁻¹ * (2 * Metric.diam D) * (ε / r) ^ 3))
        (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_ofReal_zero (f := fun ε => 2 * Metric.diam D * ε / r ^ 3) (by fun_prop)
        (by simp)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : ε ≠ 0 := (mem_Ioi.1 hε).ne'
      congr 1
      field_simp
    have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (|s * c₀| * (ε / r))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_ofReal_zero (by fun_prop) (by simp)
    exact ((hQ.mul (hQ.mul hQ)).const_mul hp h1).add (((hN.mul hX).mul hQ).const_mul hp h2) hp
  refine (near.add far hp).small.mono (by linarith) ?_
  filter_upwards [self_mem_nhdsWithin, H.eq, H.differentiableAt, hΦ, hY] with ε hε h1 h2 h3 h4 ω
  have hdiam : ∀ x ∈ D, ‖Φ ε ω x - x‖ ≤ Metric.diam D := fun x hx => by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hDb (h3.mapsTo ω hx) hx
  exact supNormOn_increment_le (F := fun x => Φ ε ω x - x) (mem_Ioi.1 hε) hr hKK' (h1 ω)
    (fun x hx => hψ.differentiableAt hD ω (hrD hx)) (h2 ω)
    (fun x hx => hdiam _ (h4.mapsTo ω (hKD hx))) (fun x hx => hdiam x (hKD hx))

end MatrixChaos
