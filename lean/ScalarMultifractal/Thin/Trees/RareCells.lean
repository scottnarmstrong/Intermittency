module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Existence.UnitVec
import ScalarMultifractal.Dimension.Lower.Exponent
import ScalarMultifractal.Dimension.Lower.TraceMoment
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Thin.Envelope.Rates

/-! # The energy on rare cells (Lemma 9.9, Step 4)

Source: `sections/09-thin.tex:110`. Cells `P` of scale `-2 - k` of `A_*` which are exceptional with a
probability exponentially small in `k` carry, in mean, an energy `τ` which tends to zero, if `γ` is small
depending on the rate. In place of the pathwise regularity estimate of the source, the moment
`𝔼 ∑_P τ(P)^q` with `q - 1 = h^{-1/2}/2` is used: its exponent `μ_q` is at most `Cγ(q - 1)`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.Thin.Block
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- `m ≤ s + s^{1-q} m^q`. -/
private theorem le_add_rpow {q : ℝ} (hq : 1 < q) {s : ℝ} (hs : 0 < s) (m : ℝ≥0∞) :
    m ≤ ENNReal.ofReal s + ENNReal.ofReal (s ^ (1 - q)) * m ^ q := by
  obtain h | h := le_total m (ENNReal.ofReal s)
  · exact h.trans le_self_add
  refine le_trans ?_ le_add_self
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have h1 : ENNReal.ofReal s ^ (q - 1) ≤ m ^ (q - 1) := ENNReal.rpow_le_rpow h (sub_pos.2 hq).le
  calc m = ENNReal.ofReal (s ^ (1 - q)) * (m * ENNReal.ofReal s ^ (q - 1)) := by
        rw [mul_left_comm, ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hs, show 1 - q + (q - 1) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
    _ ≤ ENNReal.ofReal (s ^ (1 - q)) * (m * m ^ (q - 1)) := by gcongr
    _ = _ := by
        congr 1
        obtain rfl | hm := eq_or_ne m 0
        · rw [zero_mul, ENNReal.zero_rpow_of_pos (by linarith)]
        obtain rfl | hm' := eq_or_ne m ⊤
        · rw [ENNReal.top_rpow_of_pos (sub_pos.2 hq), ENNReal.top_mul_top, ENNReal.top_rpow_of_pos (by linarith)]
        nth_rewrite 1 [← ENNReal.rpow_one m]
        rw [← ENNReal.rpow_add _ _ hm hm', add_sub_cancel]

/-- The moments of order `q > 1` close to one of the masses of the cells of `A_*`. -/
private theorem exists_moment_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∃ q : ℝ, 1 < q ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
        ∫⁻ ω, ∑ y ∈ cellFin d (-((k : ℤ) + 2)) (-2), ENNReal.ofReal (Matrix.trace
          (μ ω (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))))) ^ q ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-((d - δ) * (q - 1) * ((k : ℝ) + 2)))) := by
  have hκ : (2 : ℝ) / 3 < 3 / 4 ∧ (3 : ℝ) / 4 < 1 := by norm_num
  obtain ⟨γ₁, c₁, h₁, hc₁, H₁⟩ := Dimension.Lower.trace_moment_interior d hd cstar hcstar (3 / 4) hκ
  obtain ⟨γ₂, c₂, C₂, h₂, hc₂, hC₂, H₂⟩ := Dimension.Lower.exists_dissipationExponents d hd cstar hcstar (3 / 4) hκ
  obtain ⟨γ₃, h₃, -, H₃⟩ := exconv_blockLength_threshold hκ.1 1 (c := (min c₁ c₂ / 4) ^ 2) (by positivity)
  refine ⟨min (min γ₁ γ₂) (min γ₃ (δ / (4 + 4 * C₂))), by positivity, fun γ hγ hle ↦ ?_⟩
  have g₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g₄ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hh1, hh2⟩ := H₃ γ hγ (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  set h : ℝ := ((blockLength (3 / 4) γ : ℤ) : ℝ) with hh
  have hh0 : 0 < h := one_pos.trans_le hh1
  have hγh : 0 < γ * h := mul_pos hγ hh0
  have hpow (c : ℝ) (hc : 0 < c) (hc' : min c₁ c₂ ≤ c) : 4 ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    have h5 : Real.sqrt (γ * h) ≤ min c₁ c₂ / 4 := Real.sqrt_le_iff.2 ⟨by positivity, hh2⟩
    rw [Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hγh)]
    linarith
  set e : ℝ := h ^ (-(1 / 2 : ℝ)) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh1 (by norm_num)
  set q : ℝ := 1 + e / 2 with hq
  have hq1 : 1 < q := by rw [hq]; linarith
  have hq2 : q ≤ 2 := by rw [hq]; linarith
  refine ⟨q, hq1, fun M hM hrot μ hμ ↦ ?_⟩
  obtain ⟨-, H₂⟩ := H₂ γ hγ g₂
  obtain ⟨μe, -, -, -, -, hμe, -, hlim⟩ := H₂ M hM hrot
  have hp₁ : q ≤ c₁ * (γ * h) ^ (-(1 / 2 : ℝ)) / 2 := by linarith [hpow c₁ hc₁ (min_le_left _ _)]
  have hp₂ : q ≤ c₂ * (γ * h) ^ (-(1 / 2 : ℝ)) / 2 := by linarith [hpow c₂ hc₂ (min_le_right _ _)]
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ g₁ 2 le_rfl q hq1 hp₁
  obtain ⟨e', he'⟩ := exexist_unit_vec d (by omega)
  have hlim := hlim q ⟨hq1.le, hp₂⟩ e' he'
  -- the exponent `μ_q` is small
  have hμq : μe q ≤ δ / 2 * (q - 1) - (q - 1) * γ := by
    refine (hμe q hq1 le_rfl).trans ?_
    have h5 : 2 * γ * q * (q - 1) / (d + 2) ≤ γ * (q - 1) := by
      rw [div_le_iff₀ (by positivity)]
      have h6 : 0 ≤ γ * (q - 1) := mul_nonneg hγ.le (by linarith)
      have h7 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have h6 : 2 * C₂ * γ * (q - 1) * e ≤ 2 * C₂ * γ * (q - 1) :=
      mul_le_of_le_one_right (by have := sub_pos.2 hq1; positivity) he1
    have h7 : γ * (4 + 4 * C₂) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at g₄
    have h8 := mul_le_mul_of_nonneg_right h7 (sub_pos.2 hq1).le
    linarith
  have hε : 0 < (q - 1) * γ := mul_pos (sub_pos.2 hq1) hγ
  have hδq : 0 < δ / 2 * (q - 1) := mul_pos (half_pos hδ) (sub_pos.2 hq1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlim.eventually (eventually_le_nhds (lt_add_of_pos_right _ hε)),
    Envelope.eventually_const_mul_poly_le 1 (24 * q) hδq, eventually_ge_atTop 7] with k hk hpoly hk7
  rw [one_mul] at hpoly
  obtain ⟨-, hS, hF⟩ := H₁ M hM hrot μ hμ e' he' (k + 2) (by omega)
  have hN : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
  have hNr : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; rfl
  simp only [hN, hNr] at hS hF
  set S := inviscidStructureFn M e' (2 * q) ((k : ℤ) + 2) (by omega) with hSdef
  have hSle : S ≤ ENNReal.ofReal ((3 : ℝ) ^ ((μe q + γ * q + (q - 1) * γ) * ((k : ℝ) + 2))) := by
    rw [← ENNReal.ofReal_toReal hS.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain h0 | h0 := (ENNReal.toReal_nonneg (a := S)).eq_or_lt'
    · rw [h0]; positivity
    rw [div_le_iff₀ (by positivity)] at hk
    exact (Real.logb_le_iff_le_rpow (by norm_num) h0).1 hk
  refine le_trans (lintegral_mono fun ω ↦ ?_) (hF.trans ((mul_le_mul_right hSle _).trans ?_))
  · let T : Set (Fin d → ℤ) := {y | y ∈ cellIndex d (-((k : ℤ) + 2)) 0 ∧
      (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ∩
        Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(((2 : ℕ) : ℤ) + 1)))).Nonempty}
    have hT : T.Finite := (finite_cellIndex d _ 0).subset fun _ h ↦ h.1
    refine le_trans ?_ (finsum_mem_eq_finite_toFinset_sum _ hT).ge
    refine Finset.sum_le_sum_of_subset fun y hy ↦ (Set.Finite.mem_toFinset _).2 ?_
    have hy' : latticePt (-((k : ℤ) + 2)) y ∈ cube (0 : Vec d) (-2) := by
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd]
      exact mem_cellFin.1 hy
    have hy2 := mem_cube_iff_norm_sub_lt.1 hy'
    refine ⟨?_, _, mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity), ?_⟩
    · have h5 : latticePt (-((k : ℤ) + 2)) y ∈ cube (0 : Vec d) 0 := by
        rw [mem_cube_iff_norm_sub_lt]
        exact hy2.trans (by norm_num)
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero, zero_vadd] at h5
      exact h5
    · rw [Metric.mem_closedBall, dist_eq_norm]
      refine hy2.le.trans ?_
      norm_num
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ C * (3 : ℝ) ^ (δ / 2 * (q - 1) * ((k : ℝ) + 2)) *
          (3 : ℝ) ^ (-((d * (q - 1) + γ * q) * ((k : ℝ) + 2))) *
          (3 : ℝ) ^ ((μe q + γ * q + (q - 1) * γ) * ((k : ℝ) + 2)) := by gcongr
      _ = C * (3 : ℝ) ^ ((δ / 2 * (q - 1) - d * (q - 1) + μe q + (q - 1) * γ) * ((k : ℝ) + 2)) := by
          rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 2
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hC.le
          rw [← neg_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith

/-- **The energy on rare cells.** -/
theorem exists_lintegral_rare_cells_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {c : ℝ} (hc : 0 < c) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ C₀ ε : ℝ, 0 < C₀ → 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ Bad : (Fin d → ℤ) → Set (ℤ → ShellField d),
        (∀ y, MeasurableSet (Bad y)) →
        ∑ y ∈ cellFin d (-((k : ℤ) + 2)) (-2), M.P.toMeasure (Bad y) ≤
          ENNReal.ofReal (C₀ * (3 : ℝ) ^ ((d - c) * ((k : ℝ) + 2))) →
        ∫⁻ ω, ∑ y ∈ cellFin d (-((k : ℤ) + 2)) (-2), (Bad y).indicator (fun ω ↦ ENNReal.ofReal
          (Matrix.trace (μ ω (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)))))) ω
          ∂M.P.toMeasure ≤ ENNReal.ofReal ε := by
  obtain ⟨γ0, h0, H⟩ := exists_moment_rate d hd cstar hcstar (δ := c / 4) (by positivity)
  refine ⟨γ0, h0, fun γ hγ hle ↦ ?_⟩
  obtain ⟨q, hq, H⟩ := H γ hγ hle
  intro M hM hrot μ hμ C₀ ε hC₀ hε
  obtain ⟨C, hC, H⟩ := H M hM hrot μ hμ
  have hq0 : 0 < q - 1 := sub_pos.2 hq
  -- the two exponential rates
  have hdecay (A a : ℝ) (hA : 0 < A) (ha : 0 < a) :
      ∀ᶠ k : ℕ in atTop, A * (3 : ℝ) ^ (-(a * ((k : ℝ) + 2))) ≤ ε / 2 := by
    have h1 : Tendsto (fun N : ℕ ↦ A * (3 : ℝ) ^ (-(a * ((N : ℝ) + 2)))) atTop (𝓝 (A * 0)) := by
      refine Tendsto.const_mul _ ((tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp ?_)
      exact tendsto_neg_atTop_atBot.comp ((tendsto_atTop_add_const_right _ 2
        tendsto_natCast_atTop_atTop).const_mul_atTop ha)
    rw [mul_zero] at h1
    exact h1.eventually (eventually_le_nhds (half_pos hε))
  filter_upwards [H, hdecay C₀ (c / 2) hC₀ (half_pos hc), hdecay C (c / 4 * (q - 1)) hC (by positivity)]
    with k hk hk₁ hk₂ Bad hBad hsum
  set n : ℤ := -((k : ℤ) + 2) with hn
  set N : ℝ := (k : ℝ) + 2 with hN
  set s : ℝ := (3 : ℝ) ^ (-((d - c / 2) * N)) with hs
  have hs0 : 0 < s := by positivity
  let m (y : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ := ENNReal.ofReal (Matrix.trace (μ ω (cube (latticePt n y) n)))
  have hm (y : Fin d → ℤ) : Measurable (m y) :=
    Pressure.Energy.measurable_energyCellMass hμ.2.1 none (measurableSet_cube _ _)
  have hpt (ω : ℤ → ShellField d) : ∑ y ∈ cellFin d n (-2), (Bad y).indicator (m y) ω ≤
      ENNReal.ofReal s * ∑ y ∈ cellFin d n (-2), (Bad y).indicator 1 ω +
        ENNReal.ofReal (s ^ (1 - q)) * ∑ y ∈ cellFin d n (-2), m y ω ^ q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : ω ∈ Bad y
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      exact le_add_rpow hq hs0 _
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  have hmB : Measurable fun ω ↦ ∑ y ∈ cellFin d n (-2), (Bad y).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω :=
    Finset.measurable_fun_sum _ fun y _ ↦ measurable_one.indicator (hBad y)
  rw [lintegral_add_left (hmB.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun y _ ↦
    measurable_one.indicator (hBad y)]
  simp only [lintegral_indicator_one (hBad _)]
  refine (add_le_add (mul_le_mul_right hsum _) (mul_le_mul_right hk _)).trans ?_
  rw [← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₁ : s * (C₀ * (3 : ℝ) ^ ((d - c) * N)) = C₀ * (3 : ℝ) ^ (-(c / 2 * N)) := by
    rw [hs, mul_left_comm, ← Real.rpow_add (by norm_num)]
    congr 2
    ring
  have e₂ : s ^ (1 - q) * (C * (3 : ℝ) ^ (-((d - c / 4) * (q - 1) * N))) =
      C * (3 : ℝ) ^ (-(c / 4 * (q - 1) * N)) := by
    rw [hs, ← Real.rpow_mul (by norm_num), mul_left_comm, ← Real.rpow_add (by norm_num)]
    congr 2
    ring
  rw [e₁, e₂]
  linarith

end ScalarMultifractal.Thin.Trees
