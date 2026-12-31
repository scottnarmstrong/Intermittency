module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Conventions.Real
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Dimension.Upper.LocalDim
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Levels.Upper.RateCompact
import ScalarMultifractal.Typical.Slopes

/-! # The upper local dimensions at typical points (proof of Theorem 3.15, Step 3)

Source: `sections/10-typical.tex:44`. For `s > T'_-(1)` there is `q < 1` with `s(1 - q) + T(q) > 0`. The upper rate of
Lemma 7.1 at the order `q`, on the closure of a cell `I` with closure in `D`, is a rate for the averages `E_N(q)` on `I`;
the light cell argument of `Dimension/Upper/LocalDim` then gives `Dim_loc(μ, x) ≤ s` almost everywhere on `I`, and the
cells `I` exhaust `D`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open ScalarMultifractal.Oscillation.Recursion
open scoped ENNReal NNReal

namespace ScalarMultifractal

namespace Typical

variable {d : ℕ}

/-- The sum over the cells of `I ⊆ D` is at most the sum over the cells of `D` which meet the closure of `I`. -/
private theorem sum_cubeCells_le (f : Set (Vec d) → ℝ≥0∞) {z : Fin d → ℤ} {k : ℤ} {N : ℕ} (h : -(N : ℤ) ≤ k)
    (hI : cube (latticePt k z) k ⊆ cube 0 0) :
    ∑ Q ∈ cubeCells z k (-(N : ℤ)) h, f Q ≤
      ∑ y ∈ (finite_cellsNear N (closure (cube (latticePt k z) k))).toFinset,
        f (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) := by
  classical
  rw [← Finset.sum_image (f := f) (Cells.cube_latticePt_injective _).injOn]
  refine Finset.sum_le_sum_of_subset fun Q hQ ↦ ?_
  obtain ⟨w, rfl, hw⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
  have hc := Cells.latticePt_mem_cube (-(N : ℤ)) w
  exact Finset.mem_image.2 ⟨w, (Set.Finite.mem_toFinset _).2
    ⟨Increments.mem_cellIndex_iff_latticePt.2 (hI (hw hc)), _, hc, subset_closure (hw hc)⟩, rfl⟩

/-- The rate of the averages on `I` from the rate of the sums. -/
private theorem eventually_cellDensityAvg_le {ρ : Measure (Vec d)} {q τ ε : ℝ} (hq : 0 < q) (hε : 0 < ε) {n0 : ℤ}
    {z : Fin d → ℤ} (hI : cube (latticePt (-n0) z) (-n0) ⊆ cube 0 0) (hn : 0 ≤ n0)
    (h : ∀ᶠ N : ℕ in atTop, ∑ y ∈ (finite_cellsNear N (closure (cube (latticePt (-n0) z) (-n0)))).toFinset,
      ρ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ q ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * (τ - ε))))) :
    ∀ᶠ k : ℕ in atTop, cellDensityAvg ρ q hq z (-n0) (-(n0 + k)) (by omega) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(d * (1 - q) + τ - 2 * ε) * ((n0 : ℝ) + k))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hN : Tendsto (fun k : ℕ ↦ m + k) atTop atTop := tendsto_atTop_mono (fun k ↦ Nat.le_add_left k m) tendsto_id
  filter_upwards [hN.eventually h,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop ((d : ℝ) * m)] with k hk hk'
  have e : -((m : ℤ) + k) = -((m + k : ℕ) : ℤ) := by push_cast; ring
  simp only [e]
  rw [Cells.cellDensityAvg_eq]
  refine (mul_le_mul_right ((sum_cubeCells_le (fun Q ↦ ρ Q ^ q) _ hI).trans hk) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  push_cast
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) m)]

/-- **Step 3**: the upper local dimensions of `τ` and of all `μ_ξ` are almost everywhere at most `d - μ'_-(1)`, on one
event. -/
theorem exists_upper_at_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξe : ℝ → ℝ,
      (∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), IsInviscidExponent M p (ξe p)) → ξe 2 = γ →
      ∀ mminus : ℝ, HasDerivWithinAt (fun q ↦ ξe (2 * q) - γ * q) mminus (Set.Iio 1) 1 →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ x ∂energyMeasureOf s (μ ω) hA,
            upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ (((d : ℝ) - mminus : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := Levels.Upper.exists_ae_sum_energyMeasureOf_le d hd cstar hcstar κ hκ (3 / 2) (5 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ξe hξ h2 m hm μ hμ ↦ ?_⟩
  obtain ⟨ξe', hξ', -, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  -- orders `q < 1` close to one
  have horder (j : ℕ) : ∃ q : ℝ, 3 / 4 < q ∧ q < 1 ∧
      0 < ((d : ℝ) - m + 1 / ((j : ℝ) + 1)) * (1 - q) + (d * (q - 1) - (ξe' (2 * q) - γ * q)) := by
    have hj : m - 1 / ((j : ℝ) + 1) < m := sub_lt_self _ (by positivity)
    obtain ⟨q, hq, hq1⟩ := ((((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio).1 hm).eventually
      (lt_mem_nhds hj)).and (Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num))).exists
    refine ⟨q, hq1.1, hq1.2, ?_⟩
    rw [slope_def_field, mul_one, h2, mul_one, sub_self, sub_zero, lt_div_iff_of_neg (sub_neg.2 hq1.2),
      (hξ' (2 * q) ⟨by linarith [hq1.1], by linarith [hq1.2]⟩).2 _
        (hξ (2 * q) ⟨by linarith [hq1.1], by linarith [hq1.2]⟩)] at hq
    linarith
  choose q hq hq1 hqT using horder
  let ε (j : ℕ) : ℝ := (((d : ℝ) - m + 1 / ((j : ℝ) + 1)) * (1 - q j) + (d * (q j - 1) - (ξe' (2 * q j) - γ * q j))) / 3
  have hε (j : ℕ) : 0 < ε j := div_pos (hqT j) three_pos
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ (j : ℕ) (n0 : ℤ) (z : Fin d → ℤ),
      closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 → ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
        ∀ᶠ N : ℕ in atTop, ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∑ y ∈ (finite_cellsNear N (closure (cube (latticePt (-n0) z) (-n0)))).toFinset,
            energyMeasureOf s (μ ω) hA (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ q j ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-((N : ℝ) * ((d * (q j - 1) - (ξe' (2 * q j) - γ * q j)) - ε j)))) := by
    refine ae_all_iff.2 fun j ↦ ae_all_iff.2 fun n0 ↦ ae_all_iff.2 fun z ↦ ?_
    by_cases hc : closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0
    · filter_upwards [H₁ μ hμ _ (cube_isDomain _ _).2.1.isCompact_closure hc (q j)
        ⟨by linarith [hq j], by linarith [hq1 j]⟩ (ε j) (hε j)] with ω hω _ using hω
    · exact ae_of_all _ fun _ h ↦ absurd h hc
  filter_upwards [hall, H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω hω ⟨hA, hf⟩
  refine ⟨hA, fun s ↦ ?_⟩
  obtain ⟨hD, hfr, -⟩ := hf s
  have hj (j : ℕ) : ∀ᵐ x ∂energyMeasureOf s (μ ω) hA,
      upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ (((d : ℝ) - m + 1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
    refine Dimension.Upper.ae_of_forall_cell hD hfr fun n0 z hc ↦ ?_
    have hI := subset_closure.trans hc
    refine Dimension.Upper.ae_upperLocalDim_le_of_cellDensityAvg hfr (by linarith [hq j]) (hq1 j) n0 z ?_
      (eventually_cellDensityAvg_le (by linarith [hq j]) (hε j) hI (neg_nonpos.1 (FirstOrder.foGood_scale_le hI))
        ((hω j n0 z hc hA).mono fun N hN ↦ hN s))
    have := hε j
    simp only [ε] at this ⊢
    linarith
  have hlim : Tendsto (fun j : ℕ ↦ (((d : ℝ) - m + 1 / ((j : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (((d : ℝ) - m : ℝ) : EReal)) := by
    have := (tendsto_const_nhds (x := (d : ℝ) - m)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at this
    exact EReal.tendsto_coe.2 this
  filter_upwards [ae_all_iff.2 hj] with x hx using ge_of_tendsto' hlim hx

end Typical

open Typical

/-- Step 3 of the proof of Theorem 3.15 (light cells, `10-typical.tex:44`): with the threshold of Theorem 3.15, almost
surely, for `μ = τ` and every `μ = μ_ξ` (one event), `Dim_loc(μ, x) ≤ T'_−(1) = d − μ'_−(1)` at `μ`-almost every
`x ∈ D̄`, with `ξ_2 = γ` and the left derivatives of `μ_q`, `T` at `1`. Uses Lemma 7.1 (`e.lv.upper`) at `p₀ = 3/2`,
`P = 5/2`. -/
theorem typical_upper_local (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γtyp : ℝ, 0 < γtyp ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γtyp →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let μe : ℝ → ℝ := fun q ↦ ξe (2 * q) - γ * q
        let T : ℝ → ℝ := fun q ↦ (d : ℝ) * (q - 1) - μe q
        ξe 2 = γ ∧
        ∃ mminus : ℝ,
          HasDerivWithinAt μe mminus (Set.Iio 1) 1 ∧
          HasDerivWithinAt T ((d : ℝ) - mminus) (Set.Iio 1) 1 ∧
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ x ∂energyMeasureOf s (μ ω) hA, x ∈ closure (cube 0 0) →
            upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ ((d : ℝ) - mminus : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, C, h₁, hC, H₁⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (3 / 2) (5 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨γ₂, h₂, H₂⟩ := exists_lower_at_one d hd cstar hcstar κ hκ
  obtain ⟨γ₃, h₃, H₃⟩ := exists_upper_at_one d hd cstar hcstar κ hκ
  obtain ⟨γ₄, h₄, -, H₄⟩ := exconv_blockLength_threshold hκ.1 16 one_pos
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (1 / (2 + 2 * C))), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅⟩ := hle
  obtain ⟨ξe, hval, -, -, hconv, hbound, hdiss, -⟩ := H₁ γ hγ hle₁ M hM hrot
  obtain ⟨-, -, mm, -, hm, -, hT, -⟩ := exists_slopes_at_one d hγ (H₄ γ hγ hle₄).1 hC hle₅ hconv hbound
  have hξ2 := (H₂ γ hγ hle₂ M hM hrot ξe fun q hq ↦ (hdiss q ⟨by linarith [hq.1], by linarith [hq.2]⟩).1).1
  refine ⟨ξe, hval, hξ2, mm, hm, hT, fun μ hμ ↦ ?_⟩
  filter_upwards [H₃ γ hγ hle₃ M hM hrot ξe (fun p hp ↦ (hval p hp).1) hξ2 mm hm μ hμ] with ω ⟨hA, h⟩
  exact ⟨hA, fun s ↦ (h s).mono fun x hx _ ↦ hx⟩

end ScalarMultifractal
