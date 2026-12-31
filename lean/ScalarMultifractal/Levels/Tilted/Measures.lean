module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.Analysis.Convex.Deriv
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Spectra.Addresses.Radii
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Levels.Sets.Cumulative
import ScalarMultifractal.Levels.Sets.Realization
import ScalarMultifractal.Levels.Upper.Covering
import ScalarMultifractal.One.Blocks.DimMeasurable

/-! # Tilted measures (Proposition 7.6)

Source: `sections/07-levels.tex:164-175`. The tree of cells for the slope `t = T'_+(q)` carries a measure `ϖ` on a
compact part of `E_{μ_ξ}(t; A_*)` whose balls of small radius `r` have mass at most `r^s`, for every
`s < q t - T(q)`. There `Dim_loc(τ, ·) ≤ t`, since `μ_ξ ≤ τ`; and `{dim_loc(τ, ·) ≤ t'}` is `ϖ`-null for `t' < t`,
since its dimension is at most `q t' - T(q)` by Lemma 7.2. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal

/-- The upper local dimension decreases when the measure increases. -/
private theorem upperLocalDim_anti {d : ℕ} {ρ μ : Measure (Vec d)} (h : ρ ≤ μ) (x : Vec d) :
    upperLocalDim μ x ≤ upperLocalDim ρ x := by
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  exact EReal.div_le_div_right_of_nonpos (EReal.coe_nonpos.2 (Real.log_neg hr.1 hr.2).le)
    (ENNReal.log_le_log (h _))

/-- A Borel set of dimension less than `F` is null for a measure whose small balls centred in `Λ` have mass
at most `r^s` for every `s < F`. -/
private theorem measure_inter_eq_zero {d : ℕ} {ϖ : Measure (Vec d)} {Λ E : Set (Vec d)} {F : ℝ}
    (hΛ : MeasurableSet Λ) (hE : MeasurableSet E)
    (h : ∀ r : ℝ, r < F → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ Λ, ϖ (Metric.ball x ρ) ≤ ENNReal.ofReal ρ ^ r)
    (hdim : hausdorffDim E < F) : ϖ (E ∩ Λ) = 0 := by
  by_contra h0
  obtain ⟨r, h1, h2⟩ := EReal.exists_between_coe_real hdim
  have hne : (E ∩ Λ).Nonempty := nonempty_of_measure_ne_zero h0
  obtain ⟨r₀, hr₀, hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h r (EReal.coe_lt_coe_iff.1 h2))
  refine h1.not_ge ((le_hausdorffDim_of_ballMass_le (hE.inter hΛ) (pos_iff_ne_zero.2 h0) ?_ hr₀
    fun x hx ρ hρ ↦ hr hρ x hx.2).trans (hausdorffDim_mono Set.inter_subset_left))
  exact EReal.coe_nonneg.1 ((hausdorffDim_nonneg (hne.mono Set.inter_subset_left)).trans h1.le)

/-- `q T'_+(q) - T(q) > d - 1` if `T` is within `E` of the parabola at `q` and at `q + 1/2`, and `a`, `E` are
small. -/
private theorem lt_legendre_of_near {T : ℝ → ℝ} {S : Set ℝ} (hT : ConcaveOn ℝ S T) {d a E q : ℝ}
    (hq : 0 < q) (hqi : q ∈ interior S) (hq' : q + 1 / 2 ∈ S)
    (h1 : |T q - (d * (q - 1) - a * q * (q - 1))| ≤ E)
    (h2 : |T (q + 1 / 2) - (d * (q + 1 / 2 - 1) - a * (q + 1 / 2) * (q + 1 / 2 - 1))| ≤ E)
    (hsmall : a * (q * (q + 1 / 2)) + (4 * q + 1) * E < 1) :
    d - 1 < q * derivWithin T (Set.Ioi q) q - T q := by
  have hdiff : DifferentiableWithinAt ℝ T (Set.Ioi q) q := by
    simpa using (hT.neg.differentiableWithinAt_Ioi_of_mem_interior hqi).neg
  have h := hT.slope_le_rightDeriv (interior_subset hqi) hq' (by linarith) hdiff
  rw [slope_def_field, show q + 1 / 2 - q = 1 / 2 by ring, div_le_iff₀ (by norm_num)] at h
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  have h5 : d - 2 * a * (q - 1 / 4) - 4 * E ≤ derivWithin T (Set.Ioi q) q := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hq.le
  linarith

/-- **Proposition 7.6 (tilted measures, `07-levels.tex:164–175`).** For `1 < p₀ < 2 < P`, `γ₀` is an existential
constant of the data, `p₀` and `P` (`γ₀ ≤ γ_B`, a constant of another statement, is not restated, as in Theorem 3.7).
For every `γ ≤ γ₀` and every law, with `T` as in Theorem 3.6 (concave on `[p₀/2, P/2]`, so that the one-sided
derivatives exist at the orders below):
* `q T'_+(q) - T(q) > d - 1` for every `q ∈ (p₀/2, P/2)`;
* almost surely, for every `μ_s ∈ {τ} ∪ {μ_ξ}` with `μ_s(A_*) > 0` and every `q ∈ (p₀/2, P/2)` there is a nonzero
  finite measure `ϖ` carried by `A_*` such that, at `ϖ`-almost every `x`,
  `dim_loc(ϖ, x) ≥ q T'_+(q) - T(q)` and `T'_+(q) ≤ dim_loc(μ, x) ≤ Dim_loc(μ, x) ≤ T'_-(q)`, for `μ = μ_s` and
  for `μ = τ` with the same `ϖ`.

For `s = some ξ` the event is `{μ_ξ(A_*) > 0}` and `μ` is `μ_ξ` and `τ`; for `s = none` it is `{τ(A_*) > 0}` and `μ`
is `τ` alone. The almost sure event does not depend on `(q, ξ)`, which is stronger than the printed
assertion for a fixed pair, or for countably many pairs. -/
theorem exists_tilted_measures (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 < p0 → p0 < 2 → 2 < P → ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc p0 P, IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ConcaveOn ℝ (Set.Icc (p0 / 2) (P / 2)) T ∧
        (∀ q ∈ Set.Ioo (p0 / 2) (P / 2), (d : ℝ) - 1 < q * derivWithin T (Set.Ioi q) q - T q) ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
            0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) →
            ∀ q ∈ Set.Ioo (p0 / 2) (P / 2),
              ∃ ϖ : Measure (Vec d), IsFiniteMeasure ϖ ∧ ϖ ≠ 0 ∧ ϖ (cube 0 (-2))ᶜ = 0 ∧
                ∀ᵐ x ∂ϖ, ((q * derivWithin T (Set.Ioi q) q - T q : ℝ) : EReal) ≤ lowerLocalDim ϖ x ∧
                  ∀ s' : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, (s' = s ∨ s' = none) →
                    ((derivWithin T (Set.Ioi q) q : ℝ) : EReal) ≤ lowerLocalDim (energyMeasureOf s' (μ ω) hA) x ∧
                    lowerLocalDim (energyMeasureOf s' (μ ω) hA) x ≤
                      upperLocalDim (energyMeasureOf s' (μ ω) hA) x ∧
                    upperLocalDim (energyMeasureOf s' (μ ω) hA) x ≤ ((derivWithin T (Set.Iio q) q : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP2
  obtain ⟨q0, hq0⟩ : ∃ q0 : ℝ, q0 = (1 + p0) / 4 := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ q1 : ℝ, q1 = (P + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨γ₁, h₁, H₁⟩ := Levels.Sets.eventually_hasChildren d hd cstar hcstar κ hκ q0 q1 (by linarith)
    (by linarith) (by linarith)
  obtain ⟨γ₂, h₂, H₂⟩ := covering_levels d hd cstar hcstar κ hκ p0 P hp0 hp02 hP2
  obtain ⟨γ₃, h₃, H₃⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ₄, C, h₄, hC, H₄⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (q0 + 1 / 2) (2 * q1 + 1)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₅, h₅, -, H₅⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = P / 2 * (P / 2 + 1 / 2) + (2 * P + 1) * C + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (min γ₅ (1 / B))), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅, hle₆⟩ := hle
  obtain ⟨ξe, hval, hT, H₁⟩ := H₁ γ hγ hle₁ M hM hrot
  obtain ⟨ξc, hvalc, H₂⟩ := H₂ γ hγ hle₂ M hM hrot
  obtain ⟨ξp, hvalp, -, -, -, hnear, -⟩ := H₄ γ hγ hle₄ M hM hrot
  refine ⟨ξe, fun p hp ↦ hval p ⟨by linarith [hp.1], by linarith [hp.2]⟩, ?_⟩
  intro T
  have hTc : ConcaveOn ℝ (Set.Icc (p0 / 2) (P / 2)) T :=
    hT.subset (Set.Icc_subset_Icc (by linarith) (by linarith)) (convex_Icc _ _)
  refine ⟨hTc, fun q hq ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hE : C * γ / (blockLength κ γ : ℝ) ≤ C * γ := div_le_self (by positivity) (H₅ γ hγ hle₅).1
    have hT0 (b : ℝ) (hb : 2 * b ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1)) :
        |T b - (d * (b - 1) - 2 * γ / ((d : ℝ) + 2) * b * (b - 1))| ≤ C * γ := by
      have h1 := hnear (2 * b) hb
      rw [← (hvalp _ hb).2 _ (hval _ hb).1, abs_sub_comm] at h1
      refine (congrArg abs ?_).trans_le (h1.trans hE)
      simp only [T, growthExponent]
      field_simp
      ring
    refine lt_legendre_of_near hT (by linarith [hq.1]) ?_ ⟨by linarith [hq.1], by linarith [hq.2]⟩
      (hT0 q ⟨by linarith [hq.1], by linarith [hq.2]⟩)
      (hT0 (q + 1 / 2) ⟨by linarith [hq.1], by linarith [hq.2]⟩) ?_
    · rw [interior_Icc]
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    · have ha : 2 * γ / ((d : ℝ) + 2) ≤ γ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      have hq0 : 0 < q := by linarith [hq.1]
      have g1 : q * (q + 1 / 2) ≤ P / 2 * (P / 2 + 1 / 2) := by gcongr <;> exact hq.2.le
      have g2 : (4 * q + 1) * (C * γ) ≤ (2 * P + 1) * (C * γ) :=
        mul_le_mul_of_nonneg_right (by linarith [hq.2]) (by positivity)
      have g3 : γ * B ≤ 1 := (le_div_iff₀ hB0).1 hle₆
      calc _ ≤ γ * (P / 2 * (P / 2 + 1 / 2)) + (2 * P + 1) * (C * γ) := by gcongr
        _ = γ * B - γ := by rw [hB]; ring
        _ < 1 := by linarith
  have h := Levels.Sets.ae_exists_measure_exactLevelSet hT (by linarith) (by linarith)
    (H := (d : ℝ) + 2 + (⨆ b : Set.Ioo q0 q1, |derivWithin T (Set.Ioi (b : ℝ)) b - d|) + 1) (by linarith)
    fun K hK hKD b hb hb' η hη ↦ H₁ K hK hKD _ (lt_add_one _) b hb hb' η hη μ hμ
  filter_upwards [h, H₂ μ hμ, H₃ γ hγ hle₃ M hM hrot μ hμ] with ω a₁ ⟨hA, a₂, _⟩ ⟨_, a₃⟩
  refine ⟨hA, fun s hpos q hq ↦ ?_⟩
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := cube_sub_two_subset 0 0
  have hAo : IsOpen (cube (0 : Vec d) (-2)) := (cube_isDomain _ _).1
  have hq0' : 0 < q := by linarith [hq.1]
  have hqi : q ∈ interior (Set.Icc (p0 / 2) (P / 2)) := by rwa [interior_Icc]
  have hderiv : derivWithin T (Set.Ioi q) q ≤ derivWithin T (Set.Iio q) q := by
    simpa only [derivWithin.neg, neg_le_neg_iff] using hTc.neg.leftDeriv_le_rightDeriv_of_mem_interior hqi
  obtain ⟨ϖ, Λ, hΛ, hϖ, hsub, hball⟩ := a₁ hA s inferInstance (a₃ s).2.1 _ hAo hAD hpos q
    ⟨by linarith [hq.1], by linarith [hq.2]⟩ _ le_rfl hderiv
  set t : ℝ := derivWithin T (Set.Ioi q) q
  have hΛm := hΛ.measurableSet
  have hmass : ϖ.restrict Λ Set.univ = 1 := by rw [Measure.restrict_apply_univ, hϖ]
  refine ⟨ϖ.restrict Λ, ⟨hmass ▸ ENNReal.one_lt_top⟩, fun h0 ↦ by simp [h0] at hmass, ?_, ?_⟩
  · rw [Measure.restrict_apply hAo.measurableSet.compl]
    exact measure_mono_null (fun x hx ↦ (hx.1 (hsub hx.2).1).elim) measure_empty
  -- the sets of small lower dimension are null
  have hnull : ∀ r : ℚ, (r : ℝ) < t → ∀ s' : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, (s' = s ∨ s' = none) →
      ∀ᵐ x ∂ϖ.restrict Λ, ¬ (x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim (energyMeasureOf s' (μ ω) hA) x ≤ (r : ℝ)) := by
    intro r hr s' _
    have hm : Measurable (lowerLocalDim (energyMeasureOf s' (μ ω) hA)) :=
      ((One.Blocks.measurable_localDim (κ := fun _ : Unit ↦ energyMeasureOf s' (μ ω) hA) (fun _ ↦ inferInstance)
        measurable_const).comp (measurable_prodMk_left (x := ()))).fst
    set E : Set (Vec d) := {x | x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim (energyMeasureOf s' (μ ω) hA) x ≤ (r : ℝ)}
    have hE : MeasurableSet E := hAo.measurableSet.inter (measurableSet_le hm measurable_const)
    suffices h0 : ϖ.restrict Λ E = 0 from measure_eq_zero_iff_ae_notMem.1 h0
    rw [Measure.restrict_apply hE]
    refine measure_inter_eq_zero hΛm hE hball ((a₂ s' _ hAo hAD r q (Set.Ioo_subset_Icc_self hq)).1.trans_lt
      (EReal.coe_lt_coe_iff.2 ?_))
    have e : ξe (2 * q) = ξc (2 * q) :=
      (hvalc (2 * q) ⟨by linarith [hq.1], by linarith [hq.2]⟩).2 _
        (hval (2 * q) ⟨by linarith [hq.1], by linarith [hq.2]⟩).1
    simp only [e]
    linarith [mul_lt_mul_of_pos_left hr hq0']
  have hnull' : ∀ᵐ x ∂ϖ.restrict Λ, ∀ s' : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, (s' = s ∨ s' = none) →
      ∀ r : ℚ, (r : ℝ) < t →
        ¬ (x ∈ cube (0 : Vec d) (-2) ∧ lowerLocalDim (energyMeasureOf s' (μ ω) hA) x ≤ (r : ℝ)) := by
    have h1 (s' : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (hs' : s' = s ∨ s' = none) :=
      ae_all_iff.2 fun r : ℚ ↦ ae_all_iff.2 fun hr : (r : ℝ) < t ↦ hnull r hr s' hs'
    filter_upwards [h1 s (.inl rfl), h1 none (.inr rfl)] with x g1 g2 s' hs'
    rcases hs' with rfl | rfl
    exacts [g1, g2]
  filter_upwards [hnull', ae_restrict_mem hΛm] with x hx hxΛ
  obtain ⟨hxA, -, hxup⟩ := hsub hxΛ
  refine ⟨EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_, fun s' hs' ↦ ⟨?_, liminf_le_limsup, ?_⟩⟩
  · refine Spectra.Addresses.le_lowerLocalDim_of_eventually_ballMass_le ?_
    filter_upwards [hball r (EReal.coe_lt_coe_iff.1 hr)] with ρ hρ
    exact (Measure.restrict_apply_le _ _).trans (hρ x hxΛ)
  · refine not_lt.1 fun hlt ↦ ?_
    obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
    exact hx s' hs' r (EReal.coe_lt_coe_iff.1 h2) ⟨hxA, h1.le⟩
  · have hle : energyMeasureOf s (μ ω) hA ≤ energyMeasureOf s' (μ ω) hA := by
      rcases hs' with rfl | rfl
      · exact le_rfl
      · cases s with
        | none => exact le_rfl
        | some ξ => exact Dimension.Measures.slopeEnergyMeasure_le_traceMeasure hA ξ.2
    exact ((upperLocalDim_anti hle x).trans hxup.le).trans (EReal.coe_le_coe_iff.2 hderiv)

end ScalarMultifractal
