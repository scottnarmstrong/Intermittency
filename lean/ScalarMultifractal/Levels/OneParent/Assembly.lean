module

public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Levels.OneParent.Limit
import AnomalousScaling.Frozen.Defs.growthExponent
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Dimension.Cells
import Mathlib.Analysis.Convex.Deriv
import QuenchedIntermittency.Common.Rates.BorelCantelli
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Levels.Surfaces.Geometry

/-!
# One parent, from the relaxed statement at small viscosity

Source: `sections/07-levels.tex:85-91` and `135` (Proposition 7.5 and Step 7 of its proof). If the relaxed statement
fails with probability at most `C_A e^{-Am}` for all small viscosities, then the implication of the proposition for
the energy measure fails with probability at most `C_A e^{-Am}`; Markov's inequality gives the conditional assertion,
and the Borel-Cantelli lemma the almost sure one.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

open Parent

variable {d : ℕ}

/-- **The conditional probability of a rare event.** If `P(F) ≤ C e^{-a}`, then the conditional probability of
`F` given `𝒢` is at most `e^{-a/2}` outside an event of `𝒢` of probability at most `C e^{-a/2}`. (If `𝒢` is not
contained in the `σ`-field of the space, the conditional expectation is zero by definition.) -/
theorem exists_condExp_indicator_le {Ω : Type*} [m₀ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Set Ω} (hF : MeasurableSet F) {C a : ℝ} (hC : 0 ≤ C) (h : P F ≤ ENNReal.ofReal (C * Real.exp (-a)))
    (𝒢 : MeasurableSpace Ω) :
    ∃ Γ : Set Ω, MeasurableSet[𝒢] Γ ∧ P Γ ≤ ENNReal.ofReal (C * Real.exp (-(a / 2))) ∧
      ∀ᵐ ω ∂P, ω ∉ Γ → condExp 𝒢 P (F.indicator fun _ ↦ (1 : ℝ)) ω ≤ Real.exp (-(a / 2)) := by
  by_cases h𝒢 : 𝒢 ≤ m₀
  swap
  · refine ⟨∅, MeasurableSet.empty, by simp, .of_forall fun ω _ ↦ ?_⟩
    rw [condExp_of_not_le h𝒢]
    exact (Real.exp_pos _).le
  set f : Ω → ℝ := condExp 𝒢 P (F.indicator fun _ ↦ (1 : ℝ)) with hf
  have hf0 : 0 ≤ᵐ[P] f := condExp_nonneg (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hfm : Measurable[𝒢] f := stronglyMeasurable_condExp.measurable
  refine ⟨{ω | Real.exp (-(a / 2)) ≤ f ω}, hfm measurableSet_Ici, ?_,
    .of_forall fun ω hω ↦ (not_le.1 hω).le⟩
  have h1 := mul_meas_ge_le_integral_of_nonneg hf0 integrable_condExp (Real.exp (-(a / 2)))
  rw [hf, integral_condExp h𝒢, integral_indicator_const _ hF, smul_eq_mul, mul_one] at h1
  have h2 : P.real F ≤ C * Real.exp (-a) := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((h1.trans h2).trans_eq ?_) (Real.exp_pos (-(a / 2))))
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

/-- **The Legendre transform is positive.** If `T(x) = d(x - 1) - e(x)` is concave on `[l, r]` and `|e| ≤ E`
is small, then `b T'(b) - T(b) > 0`. -/
private theorem legendre_pos {T : ℝ → ℝ} {l r b D E : ℝ} (hT : ConcaveOn ℝ (Set.Icc l r) T) (hl : 0 < l)
    (hb : b ∈ Set.Icc l r) (hbr : b + 1 / 2 ≤ r) (hd : DifferentiableAt ℝ T b)
    (hE : ∀ x ∈ Set.Icc l r, |T x - D * (x - 1)| ≤ E) (hED : (4 * r + 1) * E < D) :
    0 < b * deriv T b - T b := by
  have hr : r ∈ Set.Icc l r := ⟨hb.1.trans hb.2, le_rfl⟩
  have hb0 : 0 < b := hl.trans_le hb.1
  have h1 := hT.slope_le_deriv hb hr (by linarith) hd
  rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
  have h2 := abs_le.1 (hE b hb)
  have h3 := abs_le.1 (hE r hr)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE b hb)
  have h4 : D * (r - b) - 2 * E ≤ deriv T b * (r - b) := by linarith [h3.1, h2.2]
  have h5 : D - 4 * E ≤ deriv T b := by
    refine le_of_mul_le_mul_right ?_ (show 0 < r - b by linarith)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h5 hb0.le, mul_le_mul_of_nonneg_right hb.2 hE0, h2.2]

/-- The large cubes at the lattice points of a compact set lie in the unit cube. -/
theorem exists_cube_subset {K : Set (Vec d)} (hK : IsCompact K) (hKD : K ⊆ cube 0 0) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K → cube (latticePt (-(m : ℤ)) y) (4 - (m : ℤ)) ⊆ cube 0 0 := by
  obtain ⟨n₀, hn₀⟩ := Cells.exists_scale_closure_cube_subset hK (cube_isDomain (0 : Vec d) 0).1 hKD 4
  refine ⟨(-n₀).toNat, fun m hm y hy ↦ ?_⟩
  have h := hn₀ _ (show -(m : ℤ) ≤ n₀ by omega) _ ⟨latticePt (-(m : ℤ)) y, subset_closure (by
    rw [Dimension.cube_eq_ball]
    exact Metric.mem_ball_self (by positivity)), hy⟩
  rw [show (4 : ℤ) - m = -(m : ℤ) + (4 : ℕ) by push_cast; ring]
  exact subset_closure.trans h

/-- **Proposition 7.5, from the relaxed statement.** The hypothesis `hrel` bounds the probability that the relaxed
statement of Step 1 fails, at all small viscosities. -/
theorem one_parent_of_relaxed (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hrel : haveI : NeZero d := ⟨by omega⟩
      ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξe : ℝ → ℝ, (∀ p ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1), IsInviscidExponent M p (ξe p)) →
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ H : ℝ, ∀ b ∈ Set.Ioo q0 q1, DifferentiableAt ℝ T b → 0 < b * deriv T b - T b →
        ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 < A → ∃ CA : ℝ, 0 < CA ∧ ∃ m0 : ℕ,
          ∀ m : ℕ, m0 ≤ m → ∀ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K →
            ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
              M.P.toMeasure {ω | ¬ RelaxedStatement { M with nu := ν.1, nu_pos := ν.2 } H
                (b * deriv T b - T b) (deriv T b) η (tolerance η (b * deriv T b - T b) b)
                (latticePt (-(m : ℤ)) y) m ω} ≤ ENNReal.ofReal (CA * Real.exp (-(A * m)))) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        ConcaveOn ℝ (Set.Icc ((q0 + 1 / 2) / 2) ((2 * q1 + 1) / 2)) T ∧
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ H : ℝ, (d : ℝ) + 2 + (⨆ b : Set.Ioo q0 q1, |derivWithin T (Set.Ioi (b : ℝ)) b - d|) < H →
        ∀ b ∈ Set.Ioo q0 q1, DifferentiableAt ℝ T b →
        ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 < A →
        ∃ CA : ℝ, 0 < CA ∧ ∃ m0 : ℕ,
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          let good : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Prop := fun m y ω ↦
            ∀ e : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
              Eligible H (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) y) m →
              HasChildren (energyCellMass e (μ ω)) (latticePt (-(m : ℤ)) y) m
                (b * deriv T b - T b - η) (deriv T b) η (doublingConst d)
          (∀ m : ℕ, m0 ≤ m → ∀ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K →
            MeasurableSet {ω | ¬ good m y ω} ∧
            M.P.toMeasure {ω | ¬ good m y ω} ≤ ENNReal.ofReal (CA * Real.exp (-(A * m))) ∧
            ∀ G : {G : MeasurableSpace (ℤ → ShellField d) //
                G ≤ (inferInstance : MeasurableSpace (ℤ → ShellField d))},
              ∃ Γ : Set (ℤ → ShellField d), MeasurableSet[G.1] Γ ∧
                M.P.toMeasure Γ ≤ ENNReal.ofReal (CA * Real.exp (-(A * m / 2))) ∧
                ∀ᵐ ω ∂M.P.toMeasure, ω ∉ Γ →
                  condExp G.1 M.P.toMeasure ({ω | ¬ good m y ω}.indicator fun _ ↦ (1 : ℝ)) ω ≤
                    Real.exp (-(A * m / 2))) ∧
          (d * Real.log 3 < A → ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℕ in atTop, ∀ y : Fin d → ℤ,
            latticePt (-(m : ℤ)) y ∈ K → good m y ω) := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 h0 h01 h1
  obtain ⟨γ₁, hγ₁, H₁⟩ := hrel q0 q1 h0 h01 h1
  obtain ⟨γ₂, C, hγ₂, hC, H₂⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (q0 + 1 / 2)
    (2 * q1 + 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₃, hγ₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  obtain ⟨γ₄, hγ₄, H₄⟩ := measure_not_children_le d hd cstar hcstar
  set r : ℝ := (2 * q1 + 1) / 2 with hr
  set E : ℝ := C + 2 * r * (2 * r + d) + r with hE
  have hr0 : 0 < r := by simp only [hr]; linarith
  have hE0 : 0 < E := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ (1 / ((4 * r + 1) * E))))), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ := hle
  obtain ⟨ξe, hval, -, -, hconv, hA', -⟩ := H₂ γ hγ hle₂ M hM hrot
  refine ⟨ξe, hval, ?_⟩
  intro T
  have hTc : ConcaveOn ℝ (Set.Icc ((q0 + 1 / 2) / 2) r) T := by
    have h2 : ConvexOn ℝ (Set.Icc ((q0 + 1 / 2) / 2) r) fun b ↦ ξe (2 * b) := by
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h := hconv.2 (x := 2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y := 2 * y)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ ha hb hab
      simp only [smul_eq_mul] at h ⊢
      rwa [show 2 * (a * x + b * y) = a * (2 * x) + b * (2 * y) by ring]
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := h2.2 hx hy ha hb hab
    simp only [smul_eq_mul, T] at h ⊢
    obtain rfl : b = 1 - a := by linarith
    linarith
  refine ⟨hTc, fun K hK hKD H _ b hb hb' ↦ ?_⟩
  have hnear (x : ℝ) (hx : x ∈ Set.Icc ((q0 + 1 / 2) / 2) r) : |T x - d * (x - 1)| ≤ E * γ := by
    have h2 := hA' (2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hh : (1 : ℝ) ≤ blockLength κ γ := (H₃ γ hγ hle₃).1
    have h3 : C * γ / blockLength κ γ ≤ C * γ := div_le_self (by positivity) hh
    have h4 : γ * growthExponent d (2 * x) ≤ γ * (2 * r * (2 * r + d)) := by
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      rw [growthExponent]
      refine (div_le_self (by positivity) (by linarith)).trans ?_
      gcongr <;> exact hx.2
    have h5 : 0 ≤ γ * growthExponent d (2 * x) := by rw [growthExponent]; positivity
    have h6 : γ * x ≤ γ * r := mul_le_mul_of_nonneg_left hx.2 hγ.le
    have h7 : 0 ≤ γ * x := by positivity
    have h8 : T x - d * (x - 1) = -(ξe (2 * x) - γ * growthExponent d (2 * x)) -
      γ * growthExponent d (2 * x) + γ * x := by simp only [T]; ring
    rw [h8, hE]
    rw [abs_le] at h2 ⊢
    constructor <;> nlinarith [h2.1, h2.2]
  have hs : 0 < b * deriv T b - T b := by
    refine legendre_pos hTc (by linarith) ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith [hb.2]) hb' hnear ?_
    have := (le_div_iff₀ (by positivity)).1 hle₅
    nlinarith
  intro η hη A hA
  obtain ⟨CA, hCA, m₁, H₁⟩ := H₁ γ hγ hle₁ M hM hrot ξe (fun p hp ↦ (hval p hp).1) K hK hKD H b hb hb' hs η hη A hA
  obtain ⟨m₂, hm₂⟩ := exists_cube_subset hK hKD
  refine ⟨CA, hCA, max m₁ m₂, fun μ hμ ↦ ?_⟩
  intro good
  have hgood (m : ℕ) (hm : max m₁ m₂ ≤ m) (y : Fin d → ℤ) (hy : latticePt (-(m : ℤ)) y ∈ K) :
      M.P.toMeasure {ω | ¬ good m y ω} ≤ ENNReal.ofReal (CA * Real.exp (-(A * m))) := by
    have hcD := hm₂ m ((le_max_right _ _).trans hm) y hy
    refine le_trans (measure_mono ?_) (H₄ γ hγ hle₄ M hM hrot μ hμ H _ _ η _ _ m _ hcD
      (H₁ m ((le_max_left _ _).trans hm) y hy))
    exact fun ω hω h ↦ hω fun e he ↦ (h e he).of_relaxed hη hs (by linarith [hb.1])
  refine ⟨fun m hm y hy ↦ ?_, fun hAd ↦ ?_⟩
  · have hmeas : MeasurableSet {ω | ¬ good m y ω} := measurableSet_not_children hμ.2.1 _ m H _ _ η _
    refine ⟨hmeas, hgood m hm y hy, fun G ↦ ?_⟩
    exact exists_condExp_indicator_le M.P.toMeasure hmeas hCA.le (hgood m hm y hy) G.1
  · have key : ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℕ in atTop,
        ω ∉ {ω | ∃ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K ∧ ¬ good m y ω} := by
      refine Common.qicommon_ae_eventually_notMem_exp M.P.toMeasure (sub_pos.2 hAd) (3 ^ d * CA) ?_
      filter_upwards [eventually_ge_atTop (max m₁ m₂), eventually_ge_atTop 1] with m hm hm1
      obtain ⟨F, hF, hcard⟩ := Surfaces.exists_finset_latticePt (0 : Vec d) (-(m : ℤ)) (s := 1)
        (by simpa only [zpow_add₀ (three_ne_zero (α := ℝ)), zpow_one, mul_comm] using
          zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : -(m : ℤ) + 1 ≤ 0))
      classical
      calc _ ≤ M.P.toMeasure (⋃ y ∈ F.filter fun y ↦ latticePt (-(m : ℤ)) y ∈ K, {ω | ¬ good m y ω}) := by
            refine measure_mono fun ω ⟨y, hy, hbad⟩ ↦ Set.mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hF y ?_, hy⟩, hbad⟩
            have hy' := hKD hy
            rw [Dimension.cube_eq_ball, zpow_zero, Metric.mem_ball, dist_eq_norm] at hy'
            linarith
        _ ≤ ∑ y ∈ F.filter fun y ↦ latticePt (-(m : ℤ)) y ∈ K, ENNReal.ofReal (CA * Real.exp (-(A * m))) :=
            (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y hy ↦
              hgood m hm y (Finset.mem_filter.1 hy).2)
        _ ≤ ENNReal.ofReal (F.card * (CA * Real.exp (-(A * m)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            gcongr
            exact Finset.filter_subset _ _
        _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
      have h3 : (3 * 1 / (3 : ℝ) ^ (-(m : ℤ))) ^ d = 3 ^ d * Real.exp (d * Real.log 3 * m) := by
        rw [zpow_neg, zpow_natCast, mul_one, div_inv_eq_mul, mul_pow, ← pow_mul,
          show (d : ℝ) * Real.log 3 * m = ((m * d : ℕ) : ℝ) * Real.log 3 by push_cast; ring, Real.exp_nat_mul,
          Real.exp_log (by norm_num)]
      rw [h3, show -(A - d * Real.log 3) * (m : ℝ) = d * Real.log 3 * m + -(A * m) by ring, Real.exp_add]
      ring
    filter_upwards [key] with ω hω
    filter_upwards [hω] with m hm y hy
    by_contra hbad
    exact hm ⟨y, hy, hbad⟩

end ScalarMultifractal.Levels.OneParent
