module

public import MatrixChaos.Spectra.EndAnnuli.Fresh
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.EndAnnuli.RootedFatou
import MatrixChaos.Spectra.EndAnnuli.Separated
import MatrixChaos.Spectra.EndAnnuli.SeparatedInverse
import MatrixChaos.Spectra.RootedBands.Density
import Mathlib.MeasureTheory.Integral.Prod

/-! # The fresh mass near almost every root (`12-spectra.tex:179`)

Let `A_N` be sets with `|u| ≥ e^{-l_N}` for `u ∈ A_N`. At almost every root `x` of the random
measure of a varying tilt, and for all large `N`, the fresh mass of `x + A_N` made by the bands from
`j_N ≤ l_N` on is, for infinitely many `T`, not much larger than `|A_N|`, and not much smaller. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}

variable (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
  {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
  (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
  (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
  (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
  (hθ : ∀ i, θ i ∈ sumZero d) {e : Fin d → ℝ} (he : e ∈ sumZero d)
  {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {σn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  (hσn : ∀ n, AEMeasurable (σn n) P) (hfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn n ω))
  (hrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
    MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, σn n ω Q ∂P = P A * volume Q)
  (hσ : ∀ n, ∀ᵐ ω ∂P, σ ω = (σn n ω).withDensity fun x =>
    ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x))
  {A : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hA : ∀ N, MeasurableSet (A N))
  {j l : ℕ → ℕ} (hjl : ∀ N, j N ≤ l N) (hsep : ∀ N, ∀ u ∈ A N, Real.exp (-(l N : ℝ)) ≤ ‖u‖)

/-- The fresh mass of the translate `x + A`. -/
noncomputable abbrev freshMass (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (e : Fin d → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (j T : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ y in {y | y - x ∈ A}, ENNReal.ofReal (freshRatio hd hE' (fun _ => hR) (fun _ => e) j T ω y)

private theorem measurableSet_translate {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (x : EuclideanSpace ℝ (Fin d)) : MeasurableSet {y | y - x ∈ A} :=
  (measurable_id.sub_const x) hA

private theorem volume_translate (A : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : volume {y | y - x ∈ A} = volume A :=
  (measurePreserving_sub_right volume x).measure_preimage_equiv (f := MeasurableEquiv.subRight x) A

private theorem measurable_setLIntegral_translate {α : Type*} {m : MeasurableSpace α}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {f : α × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : α × EuclideanSpace ℝ (Fin d) => ∫⁻ y in {y | y - p.2 ∈ A}, f (p.1, y) := by
  let g (p : (α × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
    A.indicator 1 (p.2 - p.1.2) * f (p.1.1, p.2)
  have hg : Measurable g :=
    ((measurable_one.indicator hA).comp
      (measurable_snd.sub (measurable_snd.comp measurable_fst))).mul
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  convert hg.lintegral_prod_right' (ν := volume) using 1
  funext p
  rw [← lintegral_indicator (measurableSet_translate hA p.2)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y - p.2 ∈ A <;> simp [g, indicator, hy]

private theorem measurable_freshMass_past (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (e : Fin d → ℝ) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {j T : ℕ}
    (h : j ≤ T) : Measurable[(bandPast hX T).prod inferInstance]
      (Function.uncurry (freshMass hd hE' hR e A j T)) := by
  have hr := (measurable_freshRatio_past hk₀1 hd hE' measurable_const (fun _ => hR)
    (fun _ => e) h).ennreal_ofReal
  exact measurable_setLIntegral_translate hA hr

include hk₀ hΞm hσn hfin hrect hσ hjl in
/-- Ratios which are functions of the past from the time `j_N` on, with summable means at the root,
are almost surely often less than `2`. -/
private theorem ae_rooted_frequently_lt_two
    {K : ℕ → ℕ → Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hK : ∀ N T, j N ≤ T → Measurable[(bandPast hX T).prod inferInstance] (K N T)) {b : ℕ → ℝ≥0∞}
    (hb : ∀ N T, l N ≤ T → ∀ x, ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) * K N T (ω, x) ∂P ≤
      b N) (hs : ∑' N, b N ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N in atTop, ∃ᶠ T in atTop, K N T (ω, x) < 2 := by
  let K' (N T : ℕ) (p : Ω × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := if j N ≤ T then K N T p else 0
  have hK' (N T : ℕ) : Measurable[(bandPast hX T).prod inferInstance] (K' N T) := by
    by_cases h : j N ≤ T
    · simp only [K', ite_eq_left h]
      exact hK N T h
    · simp only [K', ite_eq_right h]
      exact measurable_const
  have h := ae_rooted_eventually_liminf_le_one (hk₀.apply_zero hd) hd hE' hΞm hΞ θ hσn hfin hrect hσ
    hK' (τ := l) (fun N T hT x => by
      simp only [K', ite_eq_left ((hjl N).trans hT)]
      exact hb N T hT x) hs
  filter_upwards [h] with ω hω
  filter_upwards [hω] with x hx
  filter_upwards [hx] with N hN
  refine ((frequently_lt_of_liminf_lt (by isBoundedDefault)
    (hN.trans_lt ENNReal.one_lt_two)).and_eventually (eventually_ge_atTop (j N))).mono
      fun T hT => ?_
  simpa only [K', ite_eq_left hT.2] using hT.1

include hS hΩ hk₀ hβ hv hΞm hθ he hσn hfin hrect hσ hA hjl hsep in
/-- The fresh mass is eventually not much larger than the volume. -/
theorem ae_rooted_frequently_freshMass_lt {c : ℕ → ℝ≥0∞}
    (hs : ∑' N, c N * ENNReal.ofReal (Real.exp (
      (tiltCost d hd (energyExponent d σS2 β) θ (l N) -
        tiltCost d hd (energyExponent d σS2 β) θ (j N)) +
      (tiltCost d hd (energyExponent d σS2 β) (fun _ => e) (l N) -
        tiltCost d hd (energyExponent d σS2 β) (fun _ => e) (j N)))) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N in atTop, ∃ᶠ T in atTop,
      c N * (freshMass hd hE' hR e (A N) (j N) T ω x / volume (A N)) < 2 := by
  have hk0 := hk₀.apply_zero hd
  refine ae_rooted_frequently_lt_two hd hk₀ hE' hΞm hΞ hσn hfin hrect hσ hjl
    (K := fun N T p => c N * (freshMass hd hE' hR e (A N) (j N) T p.1 p.2 / volume (A N)))
    (fun N T h => ((measurable_freshMass_past hk0 hd hE' hR e (hA N) h).div_const _).const_mul _)
    (fun N T hT x => ?_) hs
  have hjT := (hjl N).trans hT
  have hb := lintegral_rootWeight_mul_freshMass_le hd hS hΩ hk₀ hβ hv hE' hΞ hR hθ he
    (measurableSet_translate (hA N) x) (hjl N) hT fun y hy => by
      rw [norm_sub_rev]
      exact hsep N _ hy
  rw [volume_translate] at hb
  simp only [div_eq_mul_inv]
  have hr (ω : Ω) : ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) *
      (c N * (freshMass hd hE' hR e (A N) (j N) T ω x * (volume (A N))⁻¹)) =
      c N * (volume (A N))⁻¹ * (ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) *
        freshMass hd hE' hR e (A N) (j N) T ω x) := by ring
  simp only [hr]
  have hm : Measurable fun ω => ENNReal.ofReal (rootWeight hd hE' hΞ θ T ω x) *
      freshMass hd hE' hR e (A N) (j N) T ω x := by
    have h₁ := (measurable_rootWeight hk0 hd hE' hΞm hΞ θ T).ennreal_ofReal.comp
      (measurable_prodMk_right (y := x))
    have h₂ := ((measurable_freshMass_past hk0 hd hE' hR e (hA N) hjT).mono
      (sup_le_sup (MeasurableSpace.comap_mono ((bandPast hX).le T)) le_rfl) le_rfl).comp
        (measurable_prodMk_right (y := x))
    exact h₁.mul h₂
  rw [lintegral_const_mul _ hm, mul_assoc]
  gcongr
  refine (mul_le_mul_right hb _).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)

include hS hΩ hk₀ hβ hv hΞm hθ he hσn hfin hrect hσ hA hjl hsep in
/-- The fresh mass is eventually not much smaller than the volume. -/
theorem ae_rooted_frequently_inv_freshMass_lt (hA0 : ∀ N, volume (A N) ≠ 0)
    (hAt : ∀ N, volume (A N) ≠ ∞)
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {μn : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμn : ∀ n, AEMeasurable (μn n) P) (hμfin : ∀ n, ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (μn n ω))
    (hμrect : ∀ n, ∀ Q : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Q → ∀ A : Set Ω,
      MeasurableSet[bandPast hX n] A → ∫⁻ ω in A, μn n ω Q ∂P = P A * volume Q)
    (hμ : ∀ n, ∀ᵐ ω ∂P, μ ω = (μn n ω).withDensity fun x =>
      ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) (fun _ => e) n ω x))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hinv : ∀ N x, ∀ G, MeasurableSet[bandPast hX (l N)] G →
      ∫⁻ ω in G, (μn (l N) ω {y | y - x ∈ A N} / volume (A N)) ^ (-(3 : ℝ)) ∂P ≤ C * P G)
    {c : ℕ → ℝ≥0∞} (hc : ∀ N, c N ≠ ∞)
    (hs : ∑' N, c N * (C * ENNReal.ofReal (Real.exp (
      (tiltCost d hd (energyExponent d σS2 β) θ (l N) -
        tiltCost d hd (energyExponent d σS2 β) θ (j N)) +
      10 * (tiltCost d hd (energyExponent d σS2 β) (fun _ => e) (l N) -
        tiltCost d hd (energyExponent d σS2 β) (fun _ => e) (j N))))) ^ (1 / 2 : ℝ) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂σ ω, ∀ᶠ N in atTop, ∃ᶠ T in atTop,
      c N * (freshMass hd hE' hR e (A N) (j N) T ω x / volume (A N)) ^ (-(1 : ℝ)) < 2 := by
  have hk0 := hk₀.apply_zero hd
  refine ae_rooted_frequently_lt_two hd hk₀ hE' hΞm hΞ hσn hfin hrect hσ hjl (K := fun N T p =>
      c N * (freshMass hd hE' hR e (A N) (j N) T p.1 p.2 / volume (A N)) ^ (-(1 : ℝ)))
    (fun N T h => (((measurable_freshMass_past hk0 hd hE' hR e (hA N) h).div_const _).pow_const
      _).const_mul _) (fun N T hT x => ?_) hs
  let Q := {y | y - x ∈ A N}
  have hQ : MeasurableSet Q := measurableSet_translate (hA N) x
  have hw (n : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) :
      0 < rootWeight hd hE' (fun _ => hR) (fun _ => e) n ω y := variableTilt_pos hd _ _ _ n
  have hwm (n : ℕ) := measurable_rootWeight hk0 hd hE' measurable_const (fun _ => hR)
    (fun _ => e) n
  have hwω (n : ℕ) (ω : Ω) : Measurable fun y =>
      ENNReal.ofReal (rootWeight hd hE' (fun _ => hR) (fun _ => e) n ω y) :=
    ((hwm n).comp measurable_prodMk_left).ennreal_ofReal
  -- the conditional mean of the restart at `l` given the past at `T`
  have hmean (G : Set Ω) (hG : MeasurableSet[bandPast hX T] G) :
      ∫⁻ ω in G, μn (l N) ω Q ∂P = ∫⁻ ω in G, ∫⁻ y in Q, ENNReal.ofReal
        (freshRatio hd hE' (fun _ => hR) (fun _ => e) (l N) T ω y) ∂volume ∂P := by
    have hG' := (bandPast hX).le T _ hG
    have hrm := (measurable_freshRatio_past hk0 hd hE' measurable_const (fun _ => hR)
      (fun _ => e) hT).ennreal_ofReal
    have hGQ : MeasurableSet[(bandPast hX T).prod inferInstance] (G ×ˢ Q) :=
      @MeasurableSet.prod _ _ (bandPast hX T) _ _ _ hG hQ
    have hsec (τ : Measure (EuclideanSpace ℝ (Fin d)))
        (V : Ω × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω : Ω) :
        ∫⁻ y, (G ×ˢ Q).indicator V (ω, y) ∂τ =
          G.indicator (fun _ => ∫⁻ y in Q, V (ω, y) ∂τ) ω := by
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω, ← lintegral_indicator hQ]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ Q <;> simp [hω, hy, indicator]
      · simp [hω, indicator]
    have hG1 (F : Ω → ℝ≥0∞) : ∫⁻ ω, G.indicator (fun _ => F ω) ω ∂P = ∫⁻ ω in G, F ω ∂P :=
      lintegral_indicator hG' F
    have h₁ := (lintegral_restart_eq_lebesgue ((bandPast hX).le T) (hμn T) (hμfin T) (hμrect T)
      (hrm.indicator hGQ)).2
    simp only [hsec] at h₁
    refine Eq.trans ?_ ((hG1 _).symm.trans (h₁.trans (hG1 _)))
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hμ (l N), hμ T] with ω h₂ h₃
    have h₄ : μn (l N) ω = (μ ω).withDensity fun y => (ENNReal.ofReal
        (rootWeight hd hE' (fun _ => hR) (fun _ => e) (l N) ω y))⁻¹ := by
      rw [h₂]
      refine Eq.trans ?_ (withDensity_mul _ (hwω (l N) ω) (hwω (l N) ω).inv)
      refine withDensity_one.symm.trans (congrArg _ (funext fun y => ?_))
      exact (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (hw _ ω y)).ne'
        ENNReal.ofReal_ne_top).symm
    rw [h₄, h₃]
    refine (congrArg (fun τ => τ Q)
      (withDensity_mul _ (hwω T ω) (hwω (l N) ω).inv).symm).trans ?_
    rw [withDensity_apply _ hQ]
    refine lintegral_congr fun y => ?_
    rw [Function.uncurry_apply_pair, freshRatio, ENNReal.ofReal_div_of_pos (hw _ ω y)]
    rfl
  have hZ : AEMeasurable (fun ω => μn (l N) ω Q) P :=
    (Measure.measurable_coe hQ).comp_aemeasurable (hμn _)
  have hvol : volume Q = volume (A N) := volume_translate _ x
  have hb := lintegral_rootWeight_mul_inv_freshMass_le hd hS hΩ hk₀ hβ hv hE' hΞ hR hθ he hQ
    (hvol ▸ hA0 N) (hvol ▸ hAt N) (hjl N) hT (fun y hy => by
      rw [norm_sub_rev]
      exact hsep N _ hy) hZ hmean hC (fun G hG => by rw [hvol]; exact hinv N x G hG)
  rw [hvol] at hb
  simp only [mul_left_comm _ (c N)]
  rw [lintegral_const_mul' _ _ (hc N)]
  exact mul_le_mul_right hb _

end MatrixChaos.Spectra
