module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Block.Remainders.Columns
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Dimension.Upper.Average
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.OrderOne.Validity.Main
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.Energy.Lower

/-!
# The averages of the masses do not decay fast

Source: `sections/08-points.tex:43` (Step 2 of the proof of Proposition 8.1: the coarse lower bound). By Hölder's
inequality between the orders `q`, `1` and `2` and the almost sure limit of `N⁻¹ log₃ E_N(2)`, which is at most `Cγ`,
the averages `E_N(q)` are larger than `3^{-N/4}` for large `N`, almost surely where `μ(A_*) > 0`; and this event has
positive probability.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- Hölder's inequality between the orders `q`, `1` and `2`, for null faces. -/
private theorem density_rpow_le {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {n : ℤ} (hn : n ≤ -2) :
    (m (cube 0 (-2)) / volume (cube (0 : Vec d) (-2))) ^ (2 - q) ≤ cellDensityAvg m q hq 0 (-2) n hn *
      cellDensityAvg m 2 two_pos 0 (-2) n hn ^ (1 - q) := by
  have h2 : 0 < 2 - q := by linarith
  have h1 := Cells.cellDensityAvg_one m 0 (-2) n hn fun Q hQ ↦ by
    obtain ⟨v, rfl, -⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
    exact hfr n v
  rw [TwoLevel.latticePt_zero] at h1
  have h := Dimension.Upper.average_rpow_mul_rpow_le (cubeCells (d := d) 0 (-2) n hn) (fun Q ↦ (m Q / volume Q) ^ q)
    (fun Q ↦ (m Q / volume Q) ^ (2 : ℝ)) (a := 1 / (2 - q)) (b := (1 - q) / (2 - q)) (by positivity)
    (div_nonneg (by linarith) h2.le) (by field_simp; ring)
  have e (Q : Set (Vec d)) : ((m Q / volume Q) ^ q) ^ (1 / (2 - q)) * ((m Q / volume Q) ^ (2 : ℝ)) ^ ((1 - q) / (2 - q)) =
      (m Q / volume Q) ^ (1 : ℝ) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
      (mul_nonneg two_pos.le (div_nonneg (by linarith) h2.le))]
    congr 1
    field_simp
    ring
  simp only [e] at h
  have h' : m (cube 0 (-2)) / volume (cube (0 : Vec d) (-2)) ≤ cellDensityAvg m q hq 0 (-2) n hn ^ (1 / (2 - q)) *
      cellDensityAvg m 2 two_pos 0 (-2) n hn ^ ((1 - q) / (2 - q)) := h1.symm.trans_le h
  refine (ENNReal.rpow_le_rpow h' h2.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h2.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ h2.ne', ENNReal.rpow_one, div_mul_cancel₀ _ h2.ne']

/-- A limit of the logarithmic rates below `1/8` gives an upper bound. -/
private theorem eventually_le_of_rate {f : ℕ → ℝ≥0∞} {s : ℝ} (hs : s < 1 / 8)
    (h : Tendsto (fun N : ℕ ↦ ENNReal.log (f N) * ((((((N + 2 : ℕ) : ℝ)) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop
      (𝓝 (s : EReal))) : ∀ᶠ N : ℕ in atTop, f N ≤ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 8)) := by
  filter_upwards [h.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 hs))] with N hN
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc : 0 < ((N + 2 : ℕ) : ℝ) * Real.log 3 := by positivity
  rw [← ENNReal.log_le_log_iff, ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num)]
  have h1 := mul_le_mul_of_nonneg_right hN.le (EReal.coe_nonneg.2 hc.le)
  rw [mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, mul_one, ← EReal.coe_mul] at h1
  refine h1.trans_eq (congrArg _ ?_)
  push_cast
  ring

/-- The lower bound of `E_N(q)` for one measure. -/
private theorem tendsto_of_rate {m : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), m (frontier (cube (latticePt n z) n)) = 0) {q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hs : s < 1 / 8) (hpos : 0 < m (cube 0 (-2)))
    (h : Tendsto (fun N : ℕ ↦ partitionExponent m 2 (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
      two_ne_zero (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
        (𝓝 (((d : ℝ) * (2 - 1) - s : ℝ) : EReal))) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) *
      cellDensityAvg m q hq 0 (-2) (-((N : ℤ) + 2)) (by omega)) atTop (𝓝 ⊤) := by
  have hrate : Tendsto (fun N : ℕ ↦ ENNReal.log (cellDensityAvg m 2 two_pos 0 (-2) (-((N : ℤ) + 2)) (by omega)) *
      ((((((N + 2 : ℕ) : ℝ)) * Real.log 3)⁻¹ : ℝ) : EReal)) atTop (𝓝 (s : EReal)) := by
    have h2 : Tendsto (fun N : ℕ ↦ (((d : ℝ) * (2 - 1) - d * ((-2 : ℤ) : ℝ) / ((N + 2 : ℕ) : ℝ) : ℝ) : EReal)) atTop
        (𝓝 (((d : ℝ) * (2 - 1) - 0 : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
    have h3 : Tendsto (fun N : ℕ ↦ (((d : ℝ) * (2 - 1) - d * ((-2 : ℤ) : ℝ) / ((N + 2 : ℕ) : ℝ) : ℝ) : EReal) -
        partitionExponent m 2 (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega)
          two_ne_zero (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
        (𝓝 ((((d : ℝ) * (2 - 1) - 0 : ℝ) : EReal) - (((d : ℝ) * (2 - 1) - s : ℝ) : EReal))) :=
      (EReal.continuousAt_add (p := ((_ : EReal), (_ : EReal))) (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))).tendsto.comp
      (h2.prodMk_nhds ((continuous_neg.tendsto _).comp h))
    rw [← EReal.coe_sub, show (d : ℝ) * (2 - 1) - 0 - (d * (2 - 1) - s) = s by ring] at h3
    exact h3.congr fun N ↦ (Cells.log_cellDensityAvg m 2 two_pos 0 (-2) (N + 2) (by omega) (by omega)).symm
  set y := m (cube 0 (-2)) / volume (cube (0 : Vec d) (-2)) with hy
  have hy0 : y ^ (2 - q) ≠ 0 := by
    have : y ≠ 0 := (ENNReal.div_pos hpos.ne' (volume_cube_lt_top _ _).ne).ne'
    simp [ENNReal.rpow_eq_zero_iff, this, show ¬ 2 - q < 0 by linarith]
  have h8 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 8)) * y ^ (2 - q)) atTop (𝓝 ⊤) := by
    have h0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 8))) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_nhds_top.2 ((tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
        ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)))
    have := ENNReal.Tendsto.mul_const (b := y ^ (2 - q)) h0 (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hy0] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h8 tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ le_top)
  filter_upwards [eventually_le_of_rate hs hrate] with N hN
  set x : ℝ := (N : ℝ) + 2
  have hx : 0 ≤ x := by positivity
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((3 : ℝ) ^ (x / 8)) :=
    ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by norm_num) (by positivity))
  calc ENNReal.ofReal ((3 : ℝ) ^ (x / 8)) * y ^ (2 - q)
      ≤ ENNReal.ofReal ((3 : ℝ) ^ (x / 8)) * (cellDensityAvg m q hq 0 (-2) (-((N : ℤ) + 2)) (by omega) *
          ENNReal.ofReal ((3 : ℝ) ^ (x / 8))) := by
        gcongr
        refine (density_rpow_le hfr hq hq1 (by omega)).trans (mul_le_mul' le_rfl ?_)
        refine (ENNReal.rpow_le_rpow hN (by linarith)).trans ?_
        exact (ENNReal.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans_eq (ENNReal.rpow_one _)
    _ = _ := by
        rw [mul_comm (cellDensityAvg _ _ _ _ _ _ _), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add (by norm_num)]
        congr 4
        ring

/-- The bound `C γ / h` is at most `C γ`. -/
private theorem div_blockLength_le {κ γ C : ℝ} (hκ : 0 < κ) (h : 0 ≤ C * γ) : C * γ / blockLength κ γ ≤ C * γ := by
  have h0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (by positivity)
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, Int.cast_zero, div_zero]
    exact h
  · exact div_le_self h (by exact_mod_cast h1)

/-- **The averages of the masses do not decay fast**, and `μ(A_*) > 0` with positive probability. -/
theorem exists_lower_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        M.P.toMeasure {ω | 0 < energyCellMass s (μ ω) (cube 0 (-2))} ≠ 0 ∧
        ∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) (cube 0 (-2)) → ∀ (q : ℝ) (hq : 0 < q), q ≤ 1 →
          Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) + 2) / 4)) *
            cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) (-((N : ℤ) + 2)) (by omega)) atTop (𝓝 ⊤) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, C, h1, hC, H1⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (3 / 2) 5 (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨γ2, h2, H2⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ3, c, h3, hc, H3⟩ := Pressure.Energy.exists_le_mean_energy d hd cstar hcstar 2
  obtain ⟨γ4, h4, H4⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  set R : ℝ := |growthExponent d 4| + C with hR
  have hR0 : 0 < R := by positivity
  refine ⟨min (min γ1 γ2) (min (min γ3 γ4) (1 / (16 * R))), by positivity, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, ⟨hle3, hle4⟩, hle5⟩ := hle
  obtain ⟨ξe, -, -, -, -, hA, -, H1⟩ := H1 γ hγ hle1 M hM hrot
  have hp4 : (4 : ℝ) ∈ Set.Icc (3 / 2 : ℝ) 5 := by constructor <;> norm_num
  have hs : ξe 4 - γ * (4 / 2) < 1 / 8 := by
    have e1 := (abs_le.1 ((hA 4 hp4).trans (div_blockLength_le (by linarith [hκ.1]) (by positivity)))).2
    have e2 : γ * growthExponent d 4 ≤ γ * |growthExponent d 4| := by gcongr; exact le_abs_self _
    have e3 : γ * R ≤ 1 / 16 := by
      calc γ * R ≤ 1 / (16 * R) * R := by gcongr
        _ = 1 / 16 := by field_simp
    have e4 : γ * R = γ * |growthExponent d 4| + C * γ := by rw [hR]; ring
    linarith
  constructor
  · -- positivity
    intro h0
    obtain ⟨e', he'⟩ : ∃ e' : Vec d, Book.Ch02.vecNorm e' = 1 := ⟨Pi.single 0 1, bkrem_vecNorm_single 0⟩
    have hS := ((H4 γ hγ hle4 M hM hrot e' he' 2 two_pos).2 2 le_rfl).2.1
    have h := H3 γ hγ hle3 M hM hrot μ hμ s e' he' 2 (by norm_num) le_rfl 2 le_rfl
    have hpos := (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hS.ne').trans_le h
    refine hpos.ne' ?_
    rw [lintegral_eq_zero_iff' ?_]
    · filter_upwards [H2 γ hγ hle2 M hM hrot μ hμ, measure_eq_zero_iff_ae_notMem.1 h0] with ω hF hω
      obtain ⟨hA, hF⟩ := hF
      have h1 : energyMeasureOf s (μ ω) hA (cube 0 (-2)) = 0 := by
        rw [energyMeasureOf_apply s hA (measurableSet_cube _ _)]
        simpa using hω
      have h2 := Cells.cellDensityAvg_one (energyMeasureOf s (μ ω) hA) 0 (-2) (-2) le_rfl fun Q hQ ↦ by
        obtain ⟨v, rfl, -⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
        exact (hF s).2.1 _ v
      rw [TwoLevel.latticePt_zero, h1, ENNReal.zero_div, Cells.cellDensityAvg_energyMeasureOf] at h2
      simp only [show (2 : ℝ) / 2 = 1 by norm_num]
      exact h2
    · exact (Pressure.Energy.lintegral_cellDensityAvg hμ.2.1 M.P.toMeasure s (by norm_num) _ (by norm_num)).1.aemeasurable
  · filter_upwards [H1 μ hμ |>.2, H2 γ hγ hle2 M hM hrot μ hμ] with ω h1 h2 hpos q hq hq1
    obtain ⟨hA, hD, hT, -⟩ := h1
    obtain ⟨hA', hF⟩ := h2
    rw [← energyMeasureOf_apply s hA (measurableSet_cube _ _)] at hpos
    have := isFiniteMeasure_energyMeasureOf s _ hA
    simp only [← Cells.cellDensityAvg_energyMeasureOf s hA]
    refine tendsto_of_rate (hF s).2.1 hq hq1 hs hpos ?_
    have e2 : (4 : ℝ) / 2 = 2 := by norm_num
    cases s with
    | none =>
      have := hT 4 hp4 hpos
      simp only [e2] at this ⊢
      exact this
    | some ξ =>
      have := (hD 4 hp4 ξ.1 ξ.2 hpos).1
      simp only [e2] at this ⊢
      exact this

end ScalarMultifractal.Points
