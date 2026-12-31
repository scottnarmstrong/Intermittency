module

public import MatrixChaos.Spectra.RootedBands.RootPath
import MatrixChaos.Spectra.RootedBands.Rooted

/-! # Lower limits under the rooted measure (`12-spectra.tex:179`)

Functions `K_{N,T}` of the past at `T` and of the root, whose means under the bias `w_T(x)` are
summable in `N` uniformly in large `T`, have lower limits in `T` which are eventually at most one
at almost every root. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **Fatou and Borel–Cantelli under the rooted measure** (`12-spectra.tex:179`). -/
theorem ae_rooted_eventually_liminf_le_one (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
    (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
    (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x => ENNReal.ofReal
      (variableTilt d hd (energyExponent d σS2 β) θ (fun i => bandLengths hE' hΞ i ω x) n))
    {K : ℕ → ℕ → Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hK : ∀ N T, Measurable[(bandPast hX T).prod inferInstance] (K N T)) {b : ℕ → ℝ≥0∞} {τ : ℕ → ℕ}
    (hb : ∀ N T, τ N ≤ T → ∀ x, ∫⁻ ω, ENNReal.ofReal (variableTilt d hd (energyExponent d σS2 β) θ
      (fun i => bandLengths hE' hΞ i ω x) T) * K N T (ω, x) ∂P ≤ b N) (hbs : ∑' N, b N ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N in atTop, liminf (fun T => K N T (ω, x)) atTop ≤ 1 := by
  let U (R : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
  have hU (R : ℕ) : MeasurableSet (U R) := Metric.isOpen_ball.measurableSet
  let F (R N T : ℕ) (p : Ω × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := (U R).indicator 1 p.2 * K N T p
  have hF (R N T : ℕ) : Measurable[(bandPast hX T).prod inferInstance] (F R N T) :=
    ((measurable_one.indicator (hU R)).comp
      (@measurable_snd _ _ (bandPast hX T : MeasurableSpace Ω) _)).mul (hK N T)
  have hle : ∀ T, (bandPast hX T).prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d)))
      ≤ mΩ.prod inferInstance := fun T =>
    sup_le_sup (MeasurableSpace.comap_mono ((bandPast hX).le T)) le_rfl
  have hroot (R N T : ℕ) := lintegral_rooted_eq_variableTilt hk₀1 hd hE' hΞm hΞ θ T (hσn T) (hfin T)
    (hrect T) (hσ T) (hF R N T)
  let L (R N : ℕ) (ω : Ω) : ℝ≥0∞ := ∫⁻ x, liminf (fun T => F R N T (ω, x)) atTop ∂σ ω
  let J (R N : ℕ) (ω : Ω) : ℝ≥0∞ := liminf (fun T => ∫⁻ x, F R N T (ω, x) ∂σ ω) atTop
  have hJm (R N : ℕ) : AEMeasurable (J R N) P := .liminf fun T => (hroot R N T).1
  have hLJ (R N : ℕ) (ω : Ω) : L R N ω ≤ J R N ω :=
    lintegral_liminf_le fun T => ((hF R N T).mono (hle T) le_rfl).comp measurable_prodMk_left
  have hJ (R N : ℕ) : ∫⁻ ω, J R N ω ∂P ≤ volume (U R) * b N := by
    refine (lintegral_liminf_le' fun T => (hroot R N T).1).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop (τ N)] with T hT
    rw [(hroot R N T).2, lintegral_lintegral_swap
      (((measurable_rootDensity hk₀1 hE' hΞm hΞ hd _ θ T).mul (hF R N T)).mono (hle T)
        le_rfl).aemeasurable]
    calc
      _ ≤ ∫⁻ x, (U R).indicator (fun _ => b N) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ U R
        · simpa only [F, Set.indicator_of_mem hx, Pi.one_apply, one_mul] using hb N T hT x
        · simp [F, hx]
      _ = _ := by rw [lintegral_indicator_const (hU R), mul_comm]
  have hsum (R : ℕ) : ∀ᵐ ω ∂P, ∑' N, L R N ω ≠ ∞ := by
    have h : ∫⁻ ω, ∑' N, J R N ω ∂P ≠ ∞ := by
      rw [lintegral_tsum (hJm R)]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (hJ R))
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top measure_ball_lt_top.ne hbs
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (hJm R)) h] with ω hω
    exact ((ENNReal.tsum_le_tsum fun N => hLJ R N ω).trans_lt hω).ne
  filter_upwards [ae_all_iff.2 hsum] with ω hω
  have hR (R : ℕ) : ∀ᵐ x ∂σ ω, x ∈ U R → ∀ᶠ N in atTop,
      liminf (fun T => K N T (ω, x)) atTop ≤ 1 := by
    have hm (N : ℕ) : Measurable fun x => liminf (fun T => F R N T (ω, x)) atTop :=
      .liminf fun T => ((hF R N T).mono (hle T) le_rfl).comp measurable_prodMk_left
    have h := hω R
    simp only [L] at h
    rw [← lintegral_tsum fun N => (hm N).aemeasurable] at h
    filter_upwards [ae_lt_top (Measurable.tsum hm) h] with x hx hxU
    have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    filter_upwards [ht.eventually (eventually_le_nhds one_pos)] with N hN
    simpa only [F, Set.indicator_of_mem hxU, Pi.one_apply, one_mul] using hN
  filter_upwards [ae_all_iff.2 hR] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact hx R (by simpa [U] using hR)

end MatrixChaos.Spectra
