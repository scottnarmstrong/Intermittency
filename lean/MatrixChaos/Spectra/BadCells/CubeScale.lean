module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Spectra.RootedBands.RootTail
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Spectra.BadCells.Grid
import MatrixChaos.Spectra.BadCells.Rooted
import MatrixChaos.Spectra.BadCells.Scale
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction

/-! # The bad event of a cube at one scale (`12-spectra.tex:137-143`)

The choice of the order `s`, the comparison of the bad event with the range of the masses, and the
rooted estimate of `Rooted.lean` for the tilts and the bad set of `RootedBands`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- An order `s ∈ (1, 2]` with `s I < d` and `(s - 1) I ≤ δ/2` for all rates `I ≤ J < d`. -/
theorem badCell_exists_order {J D δ : ℝ} (hJ : 0 < J) (hJD : J < D) (hδ : 0 < δ) :
    ∃ s : ℝ, 1 < s ∧ s ≤ 2 ∧ ∀ I, 0 ≤ I → I ≤ J → s * I < D ∧ (s - 1) * I ≤ δ / 2 := by
  let u := min 1 (min ((D - J) / (2 * J)) (δ / (2 * J)))
  have hu : 0 < u := lt_min one_pos (lt_min (div_pos (sub_pos.2 hJD) (by positivity))
    (by positivity))
  have h1 : u * J ≤ (D - J) / 2 := by
    have h : u ≤ (D - J) / (2 * J) := (min_le_right _ _).trans (min_le_left _ _)
    have h' := mul_le_mul_of_nonneg_right h hJ.le
    have he : (D - J) / (2 * J) * J = (D - J) / 2 := by field_simp
    rwa [he] at h'
  have h2 : u * J ≤ δ / 2 := by
    have h : u ≤ δ / (2 * J) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := mul_le_mul_of_nonneg_right h hJ.le
    have he : δ / (2 * J) * J = δ / 2 := by field_simp
    rwa [he] at h'
  refine ⟨1 + u, by linarith, by linarith [min_le_left 1 (min ((D - J) / (2 * J)) (δ / (2 * J)))],
    fun I hI hIJ => ?_⟩
  have h3 := mul_le_mul_of_nonneg_left hIJ hu.le
  constructor
  · rw [one_add_mul]
    linarith
  · rw [add_sub_cancel_left]
    exact h3.trans h2

/-- On a compact set of tilts of rate less than `d`, together with `θ_e`, the rates are at most
some `J < d`, and the quantities which enter the constants are bounded. -/
theorem badCell_exists_tilt_bounds [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv0 : 0 < v) (hv : v < 2 * d)
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ)
    (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d, qrRate d hd v hv0 (tiltPoint d hd v θ hθ) < d) :
    ∃ J R M : ℝ, 0 < J ∧ J < d ∧ 0 ≤ M ∧
      ∀ θ ∈ insert (thetaE d) Θ, ∀ hθ : θ ∈ sumZero d,
        qrRate d hd v hv0 (tiltPoint d hd v θ hθ) ≤ J ∧ 2 * ∑ i, |θ i| ≤ R ∧ θ ⬝ᵥ θ ≤ R ∧
        |2 * tiltPoint d hd v θ hθ 0 - spectraB d v| ≤ M := by
  have hΘ' := hΘ.insert (thetaE d)
  have hθe : thetaE d ∈ sumZero d := by simpa using smul_thetaE_mem_sumZero (d := d) 1
  have hre : qrRate d hd v hv0 (tiltPoint d hd v (thetaE d) hθe) = v / 2 := by
    simpa only [tiltPoint, one_smul, one_pow, mul_one] using tiltPoint_thetaE_rate hd hv0 1
  let f (θ : Fin d → ℝ) := spectraK d hd v * (θ ⬝ᵥ θ) / 2
  have hdot : Continuous fun θ : Fin d → ℝ => θ ⬝ᵥ θ := by
    unfold dotProduct
    fun_prop
  have hf : Continuous f := (hdot.const_mul _).div_const _
  have hfe' : f (thetaE d) = v / 2 := (tiltRate_eq hv0 hd _ hθe).symm.trans hre
  obtain ⟨θm, hθm, hmax⟩ := hΘ'.exists_isMaxOn (insert_nonempty _ _) hf.continuousOn
  have hfm : f θm < d := by
    rcases hθm with rfl | h
    · rw [hfe']
      linarith
    · obtain ⟨hθ, h⟩ := hΘD _ h
      rwa [tiltRate_eq] at h
  have hfe : 0 < f θm := by
    refine lt_of_lt_of_le ?_ (hmax (mem_insert _ _))
    change 0 < f (thetaE d)
    rw [hfe']
    linarith
  obtain ⟨R₁, hR₁⟩ := hΘ'.exists_bound_of_continuousOn
    (f := fun θ : Fin d → ℝ => 2 * ∑ i, |θ i|) (by fun_prop)
  obtain ⟨R₂, hR₂⟩ := hΘ'.exists_bound_of_continuousOn hdot.continuousOn
  obtain ⟨M, hM⟩ := hΘ'.exists_bound_of_continuousOn
    (f := fun θ : Fin d → ℝ => 2 * (qrDrift d hd v 0 + spectraK d hd v * θ 0) - spectraB d v)
    (by fun_prop)
  refine ⟨f θm, max R₁ R₂, max M 0, hfe, hfm, le_max_right _ _, fun θ hθ hθ0 => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tiltRate_eq]
    exact hmax hθ
  · exact ((le_abs_self _).trans (hR₁ θ hθ)).trans (le_max_left _ _)
  · exact ((le_abs_self _).trans (hR₂ θ hθ)).trans (le_max_right _ _)
  · exact (hM θ hθ).trans (le_max_left _ _)

/-- A cube which is not bad for the range of the masses and whose triple has a small tilted mass is
not bad: the lower bound is needed for `Q` and the upper bound for `3Q` only. -/
theorem badCube_subset {μ σ : Measure (EuclideanSpace ℝ (Fin d))} {α I δ : ℝ} {hδ : 0 < δ}
    {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r} {hr1 : r ≤ 1} {k : Fin d → ℤ}
    {x y : ℝ≥0∞} (hx : ENNReal.ofReal (r ^ (α + δ)) ≤ x) (hy : y ≤ ENNReal.ofReal (r ^ (α - δ)))
    (h : IsBadCube μ σ α I δ hδ a r hr hr1 k) :
    ¬ (x ≤ μ (closedCube (a + WithLp.toLp 2 fun i => r * k i) r hr) ∧
      μ (tripleCube (a + WithLp.toLp 2 fun i => r * k i) r hr) ≤ y) ∨
    ENNReal.ofReal (r ^ ((d : ℝ) - I - δ)) <
      σ (tripleCube (a + WithLp.toLp 2 fun i => r * k i) r hr) := by
  by_contra! hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hsub := measure_mono (μ := μ) (badCell_subset_triple (a + WithLp.toLp 2 fun i => r * k i) hr)
  rcases h with h | h | h
  · exact h ⟨hx.trans h1, hsub.trans (h2.trans hy)⟩
  · exact h ⟨hx.trans (h1.trans hsub), h2.trans hy⟩
  · exact (not_lt.2 h3) h

/-- The combination of the coarse and fine bands at one scale, for a cube `Q` and its triple. -/
theorem lintegral_badCube_scale_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σS2 σΩ2 β : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hd : 2 ≤ d)
    (hk₀ : SatisfiesK2 k₀ 1 φ) (hE' : IsSmoothContVersion hX β E')
    (hv0 : 0 < energyExponent d σS2 β) {θ θe : Fin d → ℝ} (hθ : θ ∈ sumZero d)
    (hθe : θe ∈ sumZero d) {ι : Type*} [Fintype ι] {Ξ : ι → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : ∀ i, Ξ i ∈ orthogonalGroup (Fin d) ℝ) (i₀ : ι) (j : ℕ) (u : ℝ)
    {σ σn μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {τ τn : ι → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hσn : AEMeasurable σn P) (hfin : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (σn ω))
    (hrect : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → ∀ A : Set Ω,
      MeasurableSet[bandPast hX j] A → ∫⁻ ω in A, σn ω B ∂P = P A * volume B)
    (hσ : ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
      (variableTilt d hd (energyExponent d σS2 β) (fun _ => θ)
        (fun i => bandLengths hE' (fun _ => hΞ i₀) i ω x) j))
    (hτn : ∀ i, AEMeasurable (τn i) P)
    (hτrect : ∀ i, ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → ∀ A : Set Ω,
      MeasurableSet[bandPast hX j] A → ∫⁻ ω in A, τn i ω B ∂P = P A * volume B)
    (hτ : ∀ i, ∀ᵐ ω ∂P, τ i ω = (τn i ω).withDensity fun x => ENNReal.ofReal
      (tiltWeight σS2 σΩ2 β E' hd hv0 θe hθe (fun _ => Ξ i) measurable_const (fun _ => hΞ i) j ω x
        (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i) j ω x)))
    (hμ : ∀ᵐ ω ∂P, μ ω = Measure.sum fun i => τ i ω)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hσQ : ∫⁻ ω, σ ω (closedCube a r hr) ∂P ≤ volume (closedCube a r hr))
    {s : ℝ} (hs : 1 < s) {ca cb l : ℝ≥0∞} {lo hi : ℝ} (hl : l ≠ 0) (hl' : l ≠ ∞)
    (hZ : ∀ A, MeasurableSet[bandPast hX j] A →
      ∫⁻ ω in A, (σn ω (closedCube a r hr) / volume (closedCube a r hr)) ^ s ∂P ≤ ca * P A)
    (hV : ∀ A, MeasurableSet[bandPast hX j] A →
      ∫⁻ ω in A, (τn i₀ ω (closedCube a r hr) / volume (closedCube a r hr))⁻¹ ∂P ≤ cb * P A)
    (hc : ∀ᵐ ω ∂P, ∀ x ∈ closedCube a r hr,
      (ω, x) ∉ rootBadSet hd hE' (fun _ => hΞ i₀) (fun _ => θ) j u u → ∀ y ∈ tripleCube a r hr,
        tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (fun _ => Ξ i₀) measurable_const (fun _ => hΞ i₀) j ω x
            (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i₀) j ω x) ≤
          2 * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (fun _ => Ξ i₀) measurable_const (fun _ => hΞ i₀)
            j ω y (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i₀) j ω y) ∧
        lo ≤ tiltWeight σS2 σΩ2 β E' hd hv0 θe hθe (fun _ => Ξ i₀) measurable_const
            (fun _ => hΞ i₀) j ω y (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i₀) j ω y) ∧
        ∀ i, tiltWeight σS2 σΩ2 β E' hd hv0 θe hθe (fun _ => Ξ i) measurable_const
            (fun _ => hΞ i) j ω y (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i) j ω y) ≤
          hi) :
    ∫⁻ ω, {ω | ¬ (ENNReal.ofReal lo * (l⁻¹ * volume (closedCube a r hr)) ≤ μ ω (closedCube a r hr) ∧
        μ ω (tripleCube a r hr) ≤ Fintype.card ι * (ENNReal.ofReal hi *
          (l * volume (tripleCube a r hr))))}.indicator (fun ω => σ ω (closedCube a r hr)) ω ∂P ≤
      ∫⁻ ω, σ ω {x ∈ closedCube a r hr | (ω, x) ∈
          rootBadSet hd hE' (fun _ => hΞ i₀) (fun _ => θ) j u u} ∂P +
        2 * volume (closedCube a r hr) *
          (ca ^ (1 / s) * (l⁻¹ * (Fintype.card ι + cb)) ^ (1 - 1 / s)) := by
  have hk1 := hk₀.apply_zero hd
  refine lintegral_badMass_le ((bandPast hX).le j) hσn hfin hrect
    (measurable_rootDensity hk1 hE' measurable_const (fun _ => hΞ i₀) hd _ (fun _ => θ) j) hσ
    hτn hτrect hτ hμ (measurableSet_tiltCube a hr) (measurableSet_badTriple a hr)
    (badCell_subset_triple a hr) ?_ ?_ hσQ
    (measurableSet_rootBadSet hk1 hd hE' measurable_const (fun _ => hΞ i₀) (fun _ => θ) j u u)
    i₀ hs hl hl' hZ hV ?_
  · rw [energyLimit_closedCube_volume]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [volume_badTriple]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hc, tiltWeight_ae_eq_variableTilt hd hk₀ hE' hv0 hθ measurable_const
    (fun _ => hΞ i₀)] with ω hω hw x hx hxS
  have hsub := badCell_subset_triple a hr
  refine ⟨fun y hy => ?_, fun y hy => ENNReal.ofReal_le_ofReal (hω x hx hxS y (hsub hy)).2.1,
    fun i y hy => ENNReal.ofReal_le_ofReal ((hω x hx hxS y hy).2.2 i)⟩
  have h := ENNReal.ofReal_le_ofReal (hω x hx hxS y (hsub hy)).1
  rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, hw j x, hw j y] at h

/-- The fine term as the extended real of `badCell_fine_decay`. -/
theorem badCell_ofReal_fine {x y L p q : ℝ} (n : ℕ) (hx : 0 < x) (hy : 0 < y) (hL : 0 < L)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ENNReal.ofReal x ^ p * ((ENNReal.ofReal L)⁻¹ * (n + ENNReal.ofReal y)) ^ q =
      ENNReal.ofReal (x ^ p * (L⁻¹ * (n + y)) ^ q) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg n) hy.le,
    ← ENNReal.ofReal_inv_of_pos hL, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hx.le hp, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq,
    ← ENNReal.ofReal_mul (by positivity)]

/-- The sum of the error terms decays exponentially. -/
theorem badCell_exists_total_decay {Cb cb Kf Kt ε η e : ℝ} (hCb : 0 < Cb) (hcb : 0 < cb)
    (hKf : 0 < Kf) (hKt : 0 < Kt) (hε : 0 < ε) (hη : 0 < η) (he : 0 < e) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      Cb * (t + 1) * (Real.exp (-(cb * ε ^ 2 * t)) + Real.exp (-(ε * t))) +
        2 * (Kf * Real.exp (-(η * t))) + Kt * Real.exp (-t) ^ e ≤ K * Real.exp (-(c * t)) := by
  have hcε : 0 < cb * ε ^ 2 := by positivity
  let c := min (min (cb * ε ^ 2 / 2) (ε / 2)) (min η e)
  have h {x : ℝ} (hx : c ≤ x) {t : ℝ} (ht : 0 ≤ t) : Real.exp (-(x * t)) ≤ Real.exp (-(c * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hx ht))
  refine ⟨Cb * (2 / (cb * ε ^ 2) + 1) + Cb * (2 / ε + 1) + 2 * Kf + Kt, c, by positivity,
    by positivity, fun t ht => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left ((badCell_poly_decay hcε ht).trans (mul_le_mul_of_nonneg_left
    (h ((min_le_left _ _).trans (min_le_left _ _)) ht) (by positivity))) hCb.le
  have h2 := mul_le_mul_of_nonneg_left ((badCell_poly_decay hε ht).trans (mul_le_mul_of_nonneg_left
    (h ((min_le_left _ _).trans (min_le_right _ _)) ht) (by positivity))) hCb.le
  have h3 := mul_le_mul_of_nonneg_left (h ((min_le_right _ _).trans (min_le_left _ _)) ht) hKf.le
  have h4 := mul_le_mul_of_nonneg_left (h ((min_le_right _ _).trans (min_le_right _ _)) ht) hKt.le
  have h5 : Real.exp (-t) ^ e = Real.exp (-(e * t)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [h5]
  linarith

end MatrixChaos.Spectra
