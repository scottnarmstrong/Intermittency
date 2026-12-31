module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Spectra.RootedBands.RootTail
import MatrixChaos.Spectra.BadCells.Coarse
import MatrixChaos.Spectra.BadCells.CubeScale
import MatrixChaos.Spectra.BadCells.Grid
import MatrixChaos.Spectra.BadCells.Restart
import MatrixChaos.Spectra.BadCells.Scale
import MatrixChaos.Spectra.BadCells.Triple
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.RootedBands.Rooted
import MatrixChaos.Spectra.Tilt.CubeGeometry
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction
import MatrixChaos.Spectra.Version.SmoothCont

/-! # The expected mass of one cube on the bad event (`12-spectra.tex:134-143`)

`μ` is a finite sum of energies in directions, that is, of tilted measures for `θ_e` in constant
frames `Ξ i`; the frame of `σ_θ` is `Ξ i₀`. The expected mass `σ_θ(Q)` on the event that `Q` is
`(θ, δ)`-bad is at most `C r^c |Q|`, uniformly over a compact set of admissible tilts. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

universe uLaw

variable {d : ℕ}

/-- The bad event is the union of the event that a mass of `μ` is out of its range and of the event
that the triple has a large tilted mass. -/
private theorem lintegral_isBadCube_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {α I δ : ℝ} {hδ : 0 < δ}
    {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r} {hr1 : r ≤ 1} {k : Fin d → ℤ}
    {x y e₁ e₂ : ℝ≥0∞} (hx : ENNReal.ofReal (r ^ (α + δ)) ≤ x)
    (hy : y ≤ ENNReal.ofReal (r ^ (α - δ)))
    (hσ : ∀ A, MeasurableSet A → AEMeasurable (fun ω => σ ω A) P) {a' : EuclideanSpace ℝ (Fin d)}
    (ha' : a' = a + WithLp.toLp 2 fun i => r * k i)
    (h₁ : ∫⁻ ω, {ω | ¬ (x ≤ μ ω (closedCube a' r hr) ∧ μ ω (tripleCube a' r hr) ≤ y)}.indicator
      (fun ω => σ ω (closedCube a' r hr)) ω ∂P ≤ e₁)
    (h₂ : ∫⁻ ω, {ω | ENNReal.ofReal (r ^ ((d : ℝ) - I - δ)) < σ ω (tripleCube a' r hr)}.indicator
      (fun ω => σ ω (closedCube a' r hr)) ω ∂P ≤ e₂) :
    ∫⁻ ω, {ω | IsBadCube (μ ω) (σ ω) α I δ hδ a r hr hr1 k}.indicator
      (fun ω => σ ω (gridCube a r hr k)) ω ∂P ≤ e₁ + e₂ := by
  subst ha'
  let a' := a + WithLp.toLp 2 fun i => r * k i
  let B₁ := {ω | ¬ (x ≤ μ ω (closedCube a' r hr) ∧ μ ω (tripleCube a' r hr) ≤ y)}
  let B₂ := {ω | ENNReal.ofReal (r ^ ((d : ℝ) - I - δ)) < σ ω (tripleCube a' r hr)}
  let f (ω : Ω) := σ ω (closedCube a' r hr)
  have hm₂ : AEMeasurable (B₂.indicator f) P := (hσ _ (measurableSet_tiltCube a' hr)).indicator₀
    (nullMeasurableSet_lt aemeasurable_const (hσ _ (measurableSet_badTriple a' hr)))
  calc
    _ ≤ ∫⁻ ω, B₁.indicator f ω + B₂.indicator f ω ∂P := by
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ {ω | IsBadCube (μ ω) (σ ω) α I δ hδ a r hr hr1 k}
      · rw [indicator_of_mem hω]
        rcases badCube_subset (hδ := hδ) (hr1 := hr1) hx hy hω with h | h
        · exact (indicator_of_mem (s := B₁) (f := f) h).ge.trans le_self_add
        · exact (indicator_of_mem (s := B₂) (f := f) h).ge.trans le_add_self
      · rw [indicator_of_notMem hω]
        exact zero_le
    _ = ∫⁻ ω, B₁.indicator f ω ∂P + ∫⁻ ω, B₂.indicator f ω ∂P := lintegral_add_right' _ hm₂
    _ ≤ _ := add_le_add h₁ h₂

/-- The range of the masses in terms of the volumes of `Q` and `3Q`. -/
private theorem range_volume {b lo hi l N' α δ t : ℝ} {n : ℕ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hl : 0 < l) (hN : N' = n * 3 ^ d) (hα : α = d - b) (a : EuclideanSpace ℝ (Fin d))
    (hr : 0 < Real.exp (-t))
    (h : Real.exp (-t) ^ (d - b + δ) ≤ lo * (l⁻¹ * Real.exp (-(d * t))) ∧
      N' * (hi * (l * Real.exp (-(d * t)))) ≤ Real.exp (-t) ^ (d - b - δ)) :
    ENNReal.ofReal (Real.exp (-t) ^ (α + δ)) ≤ ENNReal.ofReal lo *
      ((ENNReal.ofReal l)⁻¹ * volume (closedCube a (Real.exp (-t)) hr)) ∧
    n * (ENNReal.ofReal hi * (ENNReal.ofReal l * volume (tripleCube a (Real.exp (-t)) hr))) ≤
      ENNReal.ofReal (Real.exp (-t) ^ (α - δ)) := by
  subst hN hα
  have he : Real.exp (-t) ^ d = Real.exp (-(d * t)) := by rw [← Real.exp_nat_mul, mul_neg]
  rw [energyLimit_closedCube_volume, volume_badTriple, mul_pow, he]
  constructor
  · rw [← ENNReal.ofReal_inv_of_pos hl, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hlo.le]
    exact ENNReal.ofReal_le_ofReal h.1
  · rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hhi.le, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h.2)
    ring

private theorem error_sum_le {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + 2 * y + z ≤ w) (V : ℝ≥0∞) :
    V * ENNReal.ofReal x + 2 * V * ENNReal.ofReal y + V * ENNReal.ofReal z ≤
      ENNReal.ofReal w * V := by
  calc
    _ = (ENNReal.ofReal x + 2 * ENNReal.ofReal y + ENNReal.ofReal z) * V := by ring
    _ ≤ _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add hx
        (by positivity), ← ENNReal.ofReal_add (by positivity) hz]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

/-- **The expected bad mass of one cube** (`12-spectra.tex:134-143`). -/
theorem exists_lintegral_badCube_le [NeZero d] (hd : 2 ≤ d) {σS2 σΩ2 β : ℝ} (hS : 0 < σS2)
    (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0) (k₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv0 : 0 < energyExponent d σS2 β) (hv : energyExponent d σS2 β < 2 * d)
    {ι : Type*} [Fintype ι] {Ξ : ι → Matrix (Fin d) (Fin d) ℝ}
    (hΞ : ∀ i, Ξ i ∈ orthogonalGroup (Fin d) ℝ) (i₀ : ι)
    {Θ : Set (Fin d → ℝ)} (hΘ : IsCompact Θ)
    (hΘD : ∀ θ ∈ Θ, ∃ hθ : θ ∈ sumZero d, qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ) < d)
    (hdom : ∀ θ ∈ Θ, ∀ hθ : θ ∈ sumZero d,
      let z := tiltPoint d hd (energyExponent d σS2 β) θ hθ
      topSum 1 (by omega) z - prefixSum 1 (by omega) z ≤ 1 ∧
      (∀ L ∈ sumZero d, ∀ L' ∈ sumZero d, ∀ κ : ℝ,
        (∀ (m : ℕ) (hm : m ≤ d), topSum m hm z - prefixSum m hm z ≤ 1 →
          |prefixSum m hm L - prefixSum m hm L'| ≤ κ) →
        |θ ⬝ᵥ (L - L')| ≤ (2 * ∑ i, |θ i|) * κ) ∧
      ∀ i ≠ i₀, topSum 1 (by omega) z ≤ z 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, SatisfiesK2 k₀ 1 φ →
      ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (hX : IsSepNoise P X σS2 σΩ2 k₀) (θ : Fin d → ℝ) (_ : θ ∈ Θ) (hθ : θ ∈ sumZero d)
        (σ : Ω → Measure (EuclideanSpace ℝ (Fin d))),
        IsTiltLimit hX β hd hv0 θ (fun _ => Ξ i₀) σ →
      ∀ μ : Ω → Measure (EuclideanSpace ℝ (Fin d)),
        (∀ τ : ι → Ω → Measure (EuclideanSpace ℝ (Fin d)),
          (∀ i, IsTiltLimit hX β hd hv0 (thetaE d) (fun _ => Ξ i) (τ i)) →
          ∀ᵐ ω ∂P, μ ω = Measure.sum fun i => τ i ω) →
      ∀ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hrle : r ≤ 1) (k : Fin d → ℤ),
        let z := tiltPoint d hd (energyExponent d σS2 β) θ hθ
        ∫⁻ ω, {ω | IsBadCube (μ ω) (σ ω) (qrLevel d (energyExponent d σS2 β) z)
            (qrRate d hd (energyExponent d σS2 β) hv0 z) δ hδ a r hr hrle k}.indicator
              (fun ω => σ ω (gridCube a r hr k)) ω ∂P ≤
          ENNReal.ofReal (C * r ^ c) * volume (gridCube a r hr k) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have hθe : thetaE d ∈ sumZero d := by simpa using smul_thetaE_mem_sumZero (d := d) 1
  set v := energyExponent d σS2 β
  obtain ⟨J, R, M, hJ0, hJ, hM, hb⟩ := badCell_exists_tilt_bounds hd hv0 hv hΘ hΘD
  obtain ⟨s, hs1, hs2, hs⟩ := badCell_exists_order hJ0 hJ hδ
  have hs0 : 0 < s := one_pos.trans hs1
  obtain ⟨Cs, hCs, Cp, hCp, hrestart⟩ := exists_restart_cube_moments.{uLaw} hd hS hΩ hβ k₀ hv0 hv
    hs1 hs2 (hΘ.insert (thetaE d)) (by
      intro θ hθ
      have hθ0 : θ ∈ sumZero d := by
        rcases hθ with rfl | h
        · exact hθe
        · exact (hΘD θ h).choose
      exact ⟨hθ0, (hs _ (tiltRate_nonneg hv0 hd θ hθ0) (hb θ hθ hθ0).1).1⟩)
  obtain ⟨Kf, hKf, hfine⟩ := badCell_fine_decay hCs hCp
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (show (0 : ℝ) ≤ 2 * d by positivity) hs1
  let A := Cp + (2 * d + 1) / (1 - 1 / s)
  have hA : 0 ≤ A := by
    have : 0 < 1 - 1 / s := sub_pos.2 ((div_lt_one hs0).2 hs1)
    positivity
  obtain ⟨Cd, hCd, hcoarse⟩ := exists_coarse_comparison.{uLaw} hd
  let η := min (1 / 4) (δ / (4 * (M + A + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηδ : (M + A) * η ≤ δ / 4 := by
    have h1 : η * (4 * (M + A + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  let ε := min (η / Cd) (δ / (4 * (2 + 2 * Cd)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : (2 + 2 * Cd) * ε ≤ δ / 4 := by
    have h1 : ε * (4 * (2 + 2 * Cd)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  obtain ⟨t₁, hcoarse⟩ := hcoarse η ε hη (by linarith) hε (min_le_left _ _) R
  obtain ⟨Cb, hCb, cb, hcb, hroot⟩ := exists_lintegral_rooted_rootBadSet_le.{uLaw}
    hd hS hΩ hβ k₀ hv R
  let Kt := Cs * (3 ^ d) ^ s
  have hKt : 0 < Kt := by positivity
  have he : 0 < (s - 1) * δ / 2 := by
    have := sub_pos.2 hs1
    positivity
  obtain ⟨K, c, hK, hc, hdecay⟩ := badCell_exists_total_decay hCb hcb hKf hKt hε hη he
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i₀⟩)
  let N := (Fintype.card ι : ℝ) * 3 ^ d
  let t₂ := max (max t₁ (Real.log 3)) (max 1 ((M + 2 + |Real.log N|) / (δ / 2)))
  refine ⟨K + Real.exp (c * t₂), c, by positivity, hc, ?_⟩
  intro φ hk₀ Ω _ P _ X hX θ hθΘ hθ σ hσ μ hμ a₀ r hr hrle k z
  obtain ⟨E', hE'⟩ := exists_isSmoothContVersion hd hS.le hΩ hne hk₀ hX β
  let a := a₀ + WithLp.toLp 2 fun i => r * k i
  change ∫⁻ ω, _ ∂P ≤ _ * volume (closedCube a r hr)
  obtain ⟨hmean, hmom, hσr⟩ := (hrestart φ hk₀ P X hX E' hE' θ (mem_insert_of_mem _ hθΘ) hθ
    (fun _ => Ξ i₀) measurable_const (fun _ => hΞ i₀)).2 σ hσ
  have hσQ := (hmean _ (measurableSet_tiltCube a hr)).2.le
  obtain ⟨t, rfl⟩ : ∃ t, r = Real.exp (-t) := ⟨-Real.log r, by rw [neg_neg, Real.exp_log hr]⟩
  have ht0 : 0 ≤ t := by
    have := Real.exp_le_one_iff.1 hrle
    linarith
  have hrc : Real.exp (-t) ^ c = Real.exp (-(c * t)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hrc]
  rcases lt_or_ge t t₂ with ht | ht
  · refine (lintegral_mono fun ω => indicator_le_self' (fun _ _ => zero_le) ω).trans
      (hσQ.trans ?_)
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (c * t₂) * Real.exp (-(c * t)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left ht.le hc.le])
    have h2 : 0 ≤ K * Real.exp (-(c * t)) := by positivity
    linarith
  obtain ⟨⟨htt₁, ht3⟩, ht1, htN⟩ : (t₁ ≤ t ∧ Real.log 3 ≤ t) ∧ 1 ≤ t ∧
      (M + 2 + |Real.log N|) / (δ / 2) ≤ t := by simpa only [t₂, max_le_iff] using ht
  have h3t : 3 * Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  let j := ⌊(1 - η) * t⌋₊
  obtain ⟨hjt, hju⟩ := badCell_floor_bounds hη.le (by linarith) ht0
  have hηt : 0 ≤ η * t := by positivity
  have hside : Real.exp j * Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨hIJ, hR₁, hR₂, hzM⟩ := hb θ (mem_insert_of_mem _ hθΘ) hθ
  have hI0 := tiltRate_nonneg hv0 hd θ hθ
  obtain ⟨σn, hσn, hfin, hrect, hσeq, hcm⟩ := hσr j
  have hτex (i : ι) := hrestart φ hk₀ P X hX E' hE' (thetaE d) (mem_insert _ _) hθe
    (fun _ => Ξ i) measurable_const (fun _ => hΞ i)
  choose τ hτ using fun i => (hτex i).1
  choose τn hτn _ hτrect hτeq hτm using fun i => ((hτex i).2 (τ i) (hτ i)).2.2 j
  have hσeq' : ∀ᵐ ω ∂P, σ ω = (σn ω).withDensity fun x => ENNReal.ofReal
      (variableTilt d hd v (fun _ => θ) (fun i => bandLengths hE' (fun _ => hΞ i₀) i ω x) j) := by
    filter_upwards [hσeq, tiltWeight_ae_eq_variableTilt hd hk₀ hE' hv0 hθ measurable_const
      (fun _ => hΞ i₀)] with ω h1 h2
    rw [h1]
    simp only [h2 j]
    rfl
  have hsJ : (s ^ 2 - s) * qrRate d hd v hv0 z ≤ 2 * d := by
    have h1 : s ^ 2 - s ≤ 2 := by nlinarith
    exact mul_le_mul h1 (hIJ.trans hJ.le) hI0 zero_le_two
  have hsI : 0 ≤ (s ^ 2 - s) * qrRate d hd v hv0 z := mul_nonneg (by nlinarith) hI0
  let l := Real.exp (A * (η * t))
  let b := 2 * z 0 - spectraB d v
  let lo := Real.exp (j * b - (2 * (ε * t) + 2))
  let hi := Real.exp (j * b + (2 * (ε * t) + 2 + 2 * (Cd * ε * t)))
  obtain ⟨hdom₁, hdom₂, hdom₃⟩ := hdom θ hθΘ hθ
  have hc' : ∀ᵐ ω ∂P, ∀ x ∈ closedCube a (Real.exp (-t)) hr,
      (ω, x) ∉ rootBadSet hd hE' (fun _ => hΞ i₀) (fun _ => θ) j (ε * t) (ε * t) →
      ∀ y ∈ tripleCube a (Real.exp (-t)) hr,
        tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (fun _ => Ξ i₀) measurable_const (fun _ => hΞ i₀) j ω x
            (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i₀) j ω x) ≤
          2 * tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ (fun _ => Ξ i₀) measurable_const (fun _ => hΞ i₀)
            j ω y (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i₀) j ω y) ∧
        lo ≤ tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) hθe (fun _ => Ξ i₀) measurable_const
            (fun _ => hΞ i₀) j ω y (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i₀) j ω y) ∧
        ∀ i, tiltWeight σS2 σΩ2 β E' hd hv0 (thetaE d) hθe (fun _ => Ξ i) measurable_const
            (fun _ => hΞ i) j ω y
              (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ i) j ω y) ≤ hi := by
    filter_upwards [ae_all_iff.2 fun i => hcoarse P X σS2 σΩ2 k₀ φ hS hΩ hk₀ hX β hβ hv0 hv E' hE'
      (Ξ i₀) (Ξ i) (hΞ i₀) (hΞ i) hθe] with ω hω x hx hxS y hy
    have hy' := badTriple_subset_ball (by omega) hr hx hy
    have hω (i : ι) := hω i x θ hθ t htt₁ hdom₁ (fun L hL L' hL' κ hκ =>
      (hdom₂ L hL L' hL' κ hκ).trans (mul_le_mul_of_nonneg_right hR₁
        ((abs_nonneg _).trans (hκ 1 (by omega) hdom₁)))) hxS y hy'
    have hεt : 0 ≤ ε * t := by positivity
    have hCεt : 0 ≤ Cd * ε * t := by positivity
    refine ⟨(hω i₀).1, (hω i₀).2.1, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      exact (hω i).2.2.1.trans (Real.exp_le_exp.2 (by linarith))
    · exact ((hω i).2.2.2 (hdom₃ i hi)).trans (Real.exp_le_exp.2 (by linarith))
  have hmain := lintegral_badCube_scale_le hd hk₀ hE' hv0 hθ hθe hΞ i₀ j (ε * t) hσn hfin hrect
    hσeq' hτn hτrect hτeq (hμ τ hτ) a hr hσQ hs1 (l := ENNReal.ofReal l)
    (ca := ENNReal.ofReal (Cs * Real.exp (2 * d * (η * t + 1))))
    (cb := ENNReal.ofReal (Cp * (1 + Real.exp (Cp * (η * t + 1)))))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
    (fun B hB => (hcm a _ hr hside B hB).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ((badCell_side_rpow_le hsI hju).trans (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right hsJ (by positivity)))) hCs.le)) _))
    (fun B hB => (hτm i₀ a _ hr hside B hB).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add_right (badCell_side_rpow_le hCp.le hju) _) hCp.le)) _))
    hc'
  rw [badCell_ofReal_fine _ (by positivity) (by positivity) (Real.exp_pos _) (by positivity)
    (sub_nonneg.2 ((div_le_one hs0).2 hs1.le))] at hmain
  have hmain := hmain.trans (add_le_add
    (hroot φ hk₀ P X hX E' hE' (fun _ => Ξ i₀) measurable_const (fun _ => hΞ i₀) (fun _ => θ)
      (fun _ => hθ) (fun _ => hR₂) j σ σn hσn hfin hrect hσeq' _ (measurableSet_tiltCube a hr) t ε
      (by linarith) hjt hε.le).2
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hfine (η * t) hηt)) _))
  have hlf : ∀ ω, IsLocallyFiniteMeasure (σ ω) := by
    obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hσ
    exact h
  have htriple := lintegral_badTriple_le hlf hs1 hI0 (hs _ hI0 hIJ).2 hCs hmom a hr h3t
  have hrange := badCell_range (D := d) (j := j) (t := t) (show 0 < N by positivity) hzM hη.le
    hε.le hCd.le hηδ hεδ hjt hju ht0 (by
      have := (div_le_iff₀ (by positivity)).1 htN
      linarith)
  obtain ⟨hlow, hupp⟩ := range_volume (α := qrLevel d v z) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) rfl (by simp only [qrLevel]; ring) a hr hrange
  refine (lintegral_isBadCube_le hlow hupp (fun B hB => (hmean B hB).1) rfl hmain htriple).trans ?_
  refine error_sum_le (by positivity) (by positivity) (by positivity) ?_ _
  have h2 : 0 ≤ Real.exp (c * t₂) * Real.exp (-(c * t)) := by positivity
  linarith [hdecay t ht0]

end MatrixChaos.Spectra
