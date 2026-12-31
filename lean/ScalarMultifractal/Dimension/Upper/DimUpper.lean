module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import MatrixChaos.Frozen.local_and_global_dimensions
import MatrixChaos.Spectra.ExactDimension.Restriction
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Measures.Matrix
import ScalarMultifractal.Dimension.Upper.LocalDim
import ScalarMultifractal.Dimension.Upper.Moment
import ScalarMultifractal.Dimension.Upper.Rate
import ScalarMultifractal.Dimension.Upper.ZeroViscosity

/-! # Theorem 3.3 of *The multifractal structure*: the upper bound for the dimension of the dissipation

Source: `sections/05-dimension.tex:287-309`. The conclusion of Theorem 3.3 is derived from the bound (e.dm.frac.nu) of
Lemma 5.7 at `ν = 0`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

variable {d : ℕ}

/-- A set of packing dimension less than `d` is Lebesgue-null. -/
private theorem volume_eq_zero_of_packingDim_lt {E : Set (Vec d)} (h : packingDim E < (d : EReal)) : volume E = 0 := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  have h1 : hausdorffDim E < (d : EReal) := (hausdorffDim_le_packingDim E).trans_lt h
  rw [hausdorffDim, ite_eq_right hE.ne_empty] at h1
  have h2 : dimH E < ((d : NNReal) : ℝ≥0∞) := by
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact h1.trans_eq (by rw [ENNReal.coe_natCast]; rfl)
  have h3 := hausdorffMeasure_of_dimH_lt h2
  have h4 : (Measure.hausdorffMeasure ((d : NNReal) : ℝ) : Measure (Vec d)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin d)
    simpa using this
  rwa [h4] at h3

/-- **Theorem 3.3(b) for one realization**: a bound for the upper local dimension of `τ` passes to `μ_tr` and to every
`μ_ξ`, gives a carrier of small packing dimension, and makes `τ` singular. -/
theorem upper_dimensions_of_ae_le [NeZero d] {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hτ : traceMeasure A hA ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθd : θ < d)
    (h : ∀ᵐ x ∂traceMeasure A hA, upperLocalDim (traceMeasure A hA) x ≤ θ) :
    (∀ᵐ x ∂traceMeasure A hA, upperLocalDim (traceMeasure A hA) x ≤ θ) ∧
    (∀ᵐ x ∂centralTraceMeasure A hA, upperLocalDim (centralTraceMeasure A hA) x ≤ θ) ∧
    (∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ A,
      upperLocalDim (slopeEnergyMeasure ξ A) x ≤ θ) ∧
    (∃ E : Set (Vec d), MeasurableSet E ∧ traceMeasure A hA Eᶜ = 0 ∧ packingDim E ≤ θ) ∧
    traceMeasure A hA ⟂ₘ volume := by
  have hdom {ρ : Measure (Vec d)} (hρ : ρ ≤ traceMeasure A hA) : ∀ᵐ x ∂ρ, upperLocalDim ρ x ≤ θ := by
    filter_upwards [Measures.ae_localDim_eq_of_le hρ, (Measure.absolutelyContinuous_of_le hρ).ae_le h] with x h1 h2
    rwa [h1.2]
  obtain ⟨E, hE, hE0, hEp⟩ := (local_and_global_dimensions hτ hθ).2 h
  refine ⟨h, hdom Measure.restrict_le_self, fun ξ hξ ↦ hdom (Measures.slopeEnergyMeasure_le_traceMeasure hA hξ),
    ⟨E, hE, hE0, hEp⟩, Eᶜ, hE.compl, hE0, ?_⟩
  rw [compl_compl]
  exact volume_eq_zero_of_packingDim_lt (hEp.trans_lt (by exact_mod_cast hθd))

/-- **The upper limits at all orders `q' ∈ [q, 1)` at once** from the rate at the order `q`, for one realization. -/
private theorem limsup_log_cellDensityAvg_le {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), traceMeasure A hA (frontier (cube (latticePt n z) n)) = 0) {q α : ℝ}
    (hq : 0 < q) (n0 : ℤ) (z : Fin d → ℤ)
    (h : ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (A Q))) q hq z (-n0)
      (-(n0 + k)) (by omega) ≤ ENNReal.ofReal ((3 : ℝ) ^ ((-(α * (1 - q)) + u) * ((n0 : ℝ) + k))))
    (q' : ℝ) (hq' : 0 < q') (hqq : q ≤ q') (hq1 : q' < 1) :
    limsup (fun k : ℕ ↦ ENNReal.log (cellDensityAvg (traceMeasure A hA) q' hq' z (-n0) (-(n0 + k)) (by omega)) *
      ((((n0 : ℝ) + k) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((-(α * (1 - q')) : ℝ) : EReal) := by
  have h30 : (0 : ℝ) < 3 := by norm_num
  have hq0 : 0 < 1 - q := by linarith
  refine limsup_log_mul_inv_le fun u hu ↦ ?_
  set a : ℝ := (1 - q') / (1 - q)
  have ha : 0 < a := div_pos (by linarith) hq0
  have ha1 : a ≤ 1 := (div_le_one hq0).2 (by linarith)
  have hb : 0 ≤ (q' - q) / (1 - q) := div_nonneg (by linarith) hq0.le
  -- the power of the density of the cube is absorbed in the rate
  set y : ℝ≥0∞ := (ENNReal.ofReal (Matrix.trace (A (cube (latticePt (-n0) z) (-n0)))) /
    volume (cube (latticePt (-n0) z) (-n0))) ^ ((q' - q) / (1 - q))
  have hy : y ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hb
    (ENNReal.div_lt_top ENNReal.ofReal_ne_top (volume_cube_pos _ _).ne').ne
  have hT : Tendsto (fun k : ℕ ↦ (3 : ℝ) ^ (u / 2 * ((n0 : ℝ) + k))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      ((tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
  filter_upwards [h (u / 2) (by positivity), hT.eventually_ge_atTop y.toReal, eventually_ge_atTop ⌈-(n0 : ℝ)⌉₊] with k hk hky hkn
  have hkn' : 0 ≤ (n0 : ℝ) + k := by linarith [(Nat.le_ceil (-(n0 : ℝ))).trans (Nat.cast_le.2 hkn)]
  have hy' : y ≤ ENNReal.ofReal ((3 : ℝ) ^ (u / 2 * ((n0 : ℝ) + k))) := (ENNReal.le_ofReal_iff_toReal_le hy (by positivity)).2 hky
  have e : cellDensityAvg (traceMeasure A hA) q' hq' z (-n0) (-(n0 + k)) (by omega) =
      cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (A Q))) q' hq' z (-n0) (-(n0 + k)) (by omega) :=
    Cells.cellDensityAvg_energyMeasureOf none hA q' hq' z _ _ _
  rw [e]
  refine (cellDensityAvg_traceMeasure_interpolate hA hfr hq hq' hqq hq1 z (by omega)).trans
    ((mul_le_mul' (ENNReal.rpow_le_rpow hk ha.le) hy').trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha.le, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul h30.le,
    ← Real.rpow_add h30]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h1 : (1 - q) * a = 1 - q' := mul_div_cancel₀ _ hq0.ne'
  calc _ = (-(α * ((1 - q) * a)) + u / 2 * a + u / 2) * ((n0 : ℝ) + k) := by ring
    _ ≤ (-(α * (1 - q')) + u) * ((n0 : ℝ) + k) := by
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ hkn'
      nlinarith

/-- **Theorem 3.3 of *The multifractal structure*** from the block fractional moment (e.dm.frac.nu) of Lemma 5.7 at
`ν = 0`. -/
theorem dim_upper_of_block_fractional_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hblock : ∀ q : ℝ, ∀ hq : 0 < q, q < 1 → ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∃ C Λ : ℝ, ∃ b : ℕ, ∃ γ1 : ℝ, 0 < C ∧ 1 ≤ Λ ∧ 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ → ∀ K : ℕ, 10 ≤ K →
        ∫⁻ ω, cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0)
          (-(n0 + (K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2) : ℕ))) (by omega) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C / (volume (cube (latticePt (-n0) z) (-n0))).toReal) ^ q *
          (2 * Real.exp (-((1 - ε / 5) * (2 * Λ / (d + 2) * q * (1 - q)) * ((K : ℝ) - 2))) +
            16 * Real.exp (-(2 * (1 - q) * Λ * K))))) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      let q : ℝ := 1 - ε / (10 * (2 * d + 1))
      let α1 : ℝ := 2 * γ / (d + 2) * (1 - 2 * ε / 5)
      let θ : ℝ := d - 2 * γ / (d + 2) * (1 - ε)
      (∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
        ∀ q' : ℝ, ∀ hq'0 : 0 < q', q ≤ q' → q' < 1 → ∃ C1 : ℝ, 0 < C1 ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ k : ℕ,
          let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
            cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q' hq'0 z (-n0)
              (-(n0 + k)) (by omega)
          AEMeasurable F M.P.toMeasure ∧
            ∫⁻ ω, F ω ∂M.P.toMeasure ≤
              ENNReal.ofReal (C1 * (3 : ℝ) ^ (-(α1 * (1 - q') * ((n0 : ℝ) + k))))) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        (∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            ∀ q' : ℝ, ∀ hq'0 : 0 < q', q ≤ q' → q' < 1 →
            limsup (fun k : ℕ ↦ ENNReal.log (cellDensityAvg (traceMeasure (μ ω) hA) q' hq'0 z (-n0)
                (-(n0 + k)) (by omega)) * ((((n0 : ℝ) + k) * Real.log 3)⁻¹ : ℝ))
              atTop ≤ ((-(α1 * (1 - q')) : ℝ) : EReal)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          (∀ᵐ x ∂traceMeasure (μ ω) hA, upperLocalDim (traceMeasure (μ ω) hA) x ≤ θ) ∧
          (∀ᵐ x ∂centralTraceMeasure (μ ω) hA,
            upperLocalDim (centralTraceMeasure (μ ω) hA) x ≤ θ) ∧
          (∀ (ξ : Vec d) (_hξ : Book.Ch02.vecNorm ξ = 1), ∀ᵐ x ∂slopeEnergyMeasure ξ (μ ω),
            upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x ≤ θ) ∧
          (∃ E : Set (Vec d), MeasurableSet E ∧ traceMeasure (μ ω) hA Eᶜ = 0 ∧ packingDim E ≤ θ) ∧
          traceMeasure (μ ω) hA ⟂ₘ volume := by
  have : NeZero d := ⟨by omega⟩
  intro ε hε hε4
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hεq : 0 < ε / (10 * (2 * (d : ℝ) + 1)) := by positivity
  have hq : 0 < 1 - ε / (10 * (2 * (d : ℝ) + 1)) := by
    have : ε / (10 * (2 * (d : ℝ) + 1)) ≤ ε := div_le_self hε.le (by linarith)
    linarith
  have hq1 : 1 - ε / (10 * (2 * (d : ℝ) + 1)) < 1 := by linarith
  obtain ⟨γa, hγa, Ha⟩ := exists_lintegral_cellDensityAvg_trace_rate d hd cstar hcstar hε hε4 hq rfl
    (hblock _ hq hq1 ε hε hε4)
  obtain ⟨γb, hγb, Hb⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min 1 (min γa γb), by positivity, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hγ1, hγ2, hγ3⟩ : γ ≤ 1 ∧ γ ≤ γa ∧ γ ≤ γb := by simpa only [le_min_iff] using hle
  intro q α1 θ
  have hmeas {M : ABKModel d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
      (n0 : ℤ) (z : Fin d → ℤ) (q' : ℝ) (hq' : 0 < q') (k : ℕ) : AEMeasurable (fun ω ↦
        cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q' hq' z (-n0) (-(n0 + k)) (by omega))
        M.P.toMeasure := (measurable_cellDensityAvg_trace hμ.2.1 hq' z _ _ _).aemeasurable
  refine ⟨fun n0 z hD q' hq' hqq hq1' ↦ ?_, fun M hM hrot μ hμ ↦ ?_⟩
  · obtain ⟨C1, hC1, H⟩ := Ha γ hγ hγ2 n0 z hD q' hq' hqq hq1'
    exact ⟨C1, hC1, fun M hM hrot μ hμ k ↦ ⟨hmeas hμ n0 z q' hq' k, H M hM hrot μ hμ k⟩⟩
  -- the almost sure rate at the order `q`
  have hae (n0 : ℤ) (z : Fin d → ℤ) (hD : closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0) :
      ∀ᵐ ω ∂M.P.toMeasure, ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop,
        cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0) (-(n0 + k)) (by omega) ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((-(α1 * (1 - q)) + u) * ((n0 : ℝ) + k))) := by
    obtain ⟨C1, -, H⟩ := Ha γ hγ hγ2 n0 z hD q hq le_rfl hq1
    refine ae_eventually_le_rpow_of_lintegral_le (hmeas hμ n0 z q hq) (C := C1) fun k ↦ ?_
    rw [neg_mul]
    exact H M hM hrot μ hμ k
  refine ⟨fun n0 z hD ↦ ?_, ?_⟩
  · filter_upwards [hae n0 z hD, Hb γ hγ hγ3 M hM hrot μ hμ] with ω hω ⟨hA, hf⟩
    exact ⟨hA, limsup_log_cellDensityAvg_le hA (hf none).2.1 hq n0 z hω⟩
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
      ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop,
        cellDensityAvg (fun Q ↦ ENNReal.ofReal (Matrix.trace (μ ω Q))) q hq z (-n0) (-(n0 + k)) (by omega) ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((-(α1 * (1 - q)) + u) * ((n0 : ℝ) + k))) :=
    ae_all_iff.2 fun n0 ↦ ae_all_iff.2 fun z ↦ by
      by_cases hc : closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0
      · filter_upwards [hae n0 z hc] with x hx _ using hx
      · exact Eventually.of_forall fun x hx ↦ absurd hx hc
  have hg : 0 < 2 * γ / ((d : ℝ) + 2) := by positivity
  have hg1 : 2 * γ / ((d : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hθ : 0 ≤ θ := by
    have : 2 * γ / ((d : ℝ) + 2) * (1 - ε) ≤ 1 * 1 := by gcongr <;> linarith
    simp only [θ]
    linarith
  have hθd : θ < d := sub_lt_self _ (mul_pos hg (by linarith))
  have hq0 : 0 < 1 - q := by linarith
  filter_upwards [hall, Hb γ hγ hγ3 M hM hrot μ hμ] with ω hω ⟨hA, hf⟩
  obtain ⟨hD, hfr, hpos⟩ := hf none
  refine ⟨hA, upper_dimensions_of_ae_le hA (fun h ↦ hpos.ne' ?_) hθ hθd
    (ae_of_forall_cell hD hfr fun n0 z hc ↦ ?_)⟩
  · change traceMeasure (μ ω) hA _ = 0
    rw [h, Measure.coe_zero, Pi.zero_apply]
  -- half of the gap between `α₁` and `d - θ`
  have hgap : 0 < (α1 - (d - θ)) * (1 - q) := by
    refine mul_pos ?_ hq0
    have : α1 - (d - θ) = 2 * γ / (d + 2) * (3 * ε / 5) := by simp only [α1, θ]; ring
    rw [this]
    positivity
  refine ae_upperLocalDim_le_of_cellDensityAvg hfr hq hq1 (β := α1 * (1 - q) - (α1 - (d - θ)) * (1 - q) / 2) n0 z
    (by linarith) ?_
  filter_upwards [hω n0 z hc _ (half_pos hgap)] with k hk
  rw [show -(α1 * (1 - q) - (α1 - (d - θ)) * (1 - q) / 2) = -(α1 * (1 - q)) + (α1 - (d - θ)) * (1 - q) / 2 by ring]
  exact (Cells.cellDensityAvg_energyMeasureOf none hA q hq z _ _ _).trans_le hk

end ScalarMultifractal.Dimension.Upper
