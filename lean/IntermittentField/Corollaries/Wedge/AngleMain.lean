module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Corollaries.Wedge.AngleCont
import IntermittentField.Corollaries.Wedge.Cutoff
import IntermittentField.Corollaries.Wedge.Mixture
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Continuous mapping for the angle between `Ae₁` and `Ae₂` (Corollary 3.8(c), `06:135`)

If the laws of the cells `(B_Q, ·)`, averaged over `Q`, converge weakly to the law of `Y` and `Y.1 e₁ ≠ 0`,
`Y.1 e₂ ≠ 0` a.s., then `Φ ∘ ang (B e₁, B e₂)` converges as well, for a bounded continuous `Φ`: the function is
continuous on the open set `{B e₁ ≠ 0, B e₂ ≠ 0}`, of full limit measure. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Corollaries.Wedge

variable {d : ℕ}

/-- The cutoff at height `1/(k+1)`: `0` below `1/(k+1)`, `1` above `2/(k+1)`. -/
private noncomputable def cut (k : ℕ) (s : ℝ) : ℝ := min 1 (max 0 ((k + 1) * s - 1))

private theorem continuous_cut (k : ℕ) : Continuous (cut k) := by unfold cut; fun_prop

private theorem cut_mem (k : ℕ) (s : ℝ) : 0 ≤ cut k s ∧ cut k s ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem cut_eq_zero {k : ℕ} {s : ℝ} (h : s < 1 / (k + 1)) : cut k s = 0 := by
  have : ((k : ℝ) + 1) * s - 1 ≤ 0 := by
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  simp [cut, max_eq_left this]

private theorem tendsto_cut {s : ℝ} (hs : 0 < s) : Tendsto (fun k ↦ cut k s) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * s - 1) atTop atTop := by
    refine tendsto_atTop_add_const_right _ _ ?_
    exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_ge_atTop 1] with k hk
  simp [cut, max_eq_right (zero_le_one.trans hk), min_eq_left hk]

/-- The smaller of the lengths of `A e₁` and `A e₂`. -/
private noncomputable def lowLen (e₁ e₂ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  min ‖(WithLp.toLp 2 (A *ᵥ e₁) : EuclideanSpace ℝ (Fin d))‖ ‖(WithLp.toLp 2 (A *ᵥ e₂) : EuclideanSpace ℝ (Fin d))‖

private theorem continuous_lowLen (e₁ e₂ : Fin d → ℝ) : Continuous (lowLen e₁ e₂) := by
  have hc : ∀ e : Fin d → ℝ, Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (WithLp.toLp 2 (A *ᵥ e) : EuclideanSpace ℝ (Fin d)) := fun e ↦ by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    change Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ ∑ j, A i j * e j
    fun_prop
  exact ((hc e₁).norm).min (hc e₂).norm

private theorem lowLen_pos_iff (e₁ e₂ : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 < lowLen e₁ e₂ A ↔ A *ᵥ e₁ ≠ 0 ∧ A *ᵥ e₂ ≠ 0 := by
  simp [lowLen, lt_min_iff, norm_pos_iff]

variable {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : ℕ → Measure Ω}
  [∀ N, IsProbabilityMeasure (μ N)] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]

/-- Weak convergence of cell-averaged laws passes to `Φ ∘ ang (B e₁, B e₂)`. -/
theorem tendsto_cellAvg_comp_ang {S : ℕ → Set (Fin d → ℤ)} (hS : ∀ N, (S N).Finite)
    {X : ℕ → (Fin d → ℤ) → Ω → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ N, ∀ y ∈ S N, AEMeasurable (X N y) (μ N))
    {Y : Ω₀ → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ} (hY : AEMeasurable Y P₀)
    (hlim : ∀ f : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ ω, AnomalousScaling.cellAvg (S N) (fun y ↦ f (X N y ω)) ∂μ N) atTop
        (𝓝 (∫ ω, f (Y ω) ∂P₀)))
    {e₁ e₂ : Fin d → ℝ} (hY0 : ∀ᵐ ω ∂P₀, (Y ω).1 *ᵥ e₁ ≠ 0 ∧ (Y ω).1 *ᵥ e₂ ≠ 0)
    {θ₀ : ℝ} {ang : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} (h0 : ∀ u v, (u = 0 ∨ v = 0) → ang u v = θ₀)
    (h1 : ∀ u v, u ≠ 0 → v ≠ 0 → ang u v =
      InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v))
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ θ, |Φ θ| ≤ C) :
    Tendsto (fun N ↦ ∫ ω, AnomalousScaling.cellAvg (S N)
        (fun y ↦ Φ (ang ((X N y ω).1 *ᵥ e₁) ((X N y ω).1 *ᵥ e₂))) ∂μ N) atTop
      (𝓝 (∫ ω, Φ (ang ((Y ω).1 *ᵥ e₁) ((Y ω).1 *ᵥ e₂)) ∂P₀)) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  choose νs hfin hrep using fun N ↦ exists_cellMixture (hS N) (hX N)
  have := hfin
  let ν := P₀.map Y
  have hν : ∀ f : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) →ᵇ ℝ,
      Tendsto (fun N ↦ ∫ z, f z ∂νs N) atTop (𝓝 (∫ z, f z ∂ν)) := fun f ↦ by
    rw [integral_map hY f.continuous.aestronglyMeasurable]
    refine (hlim f).congr fun N ↦ hrep N f f.continuous.measurable ⟨‖f‖, fun z ↦ ?_⟩
    simpa using f.norm_coe_le_norm z
  let u : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun z ↦ Φ (ang (z.1 *ᵥ e₁) (z.1 *ᵥ e₂))
  have hu : Measurable u := (measurable_comp_ang h0 h1 hΦ).comp measurable_fst
  have hUo : IsOpen {z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ |
      0 < lowLen e₁ e₂ z.1} := isOpen_lt continuous_const ((continuous_lowLen e₁ e₂).comp continuous_fst)
  have hν0 : ∀ᵐ z ∂ν, 0 < lowLen e₁ e₂ z.1 :=
    (ae_map_iff hY hUo.measurableSet).2 (hY0.mono fun ω h ↦ (lowLen_pos_iff e₁ e₂ _).2 h)
  have hcu : ∀ z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ, 0 < lowLen e₁ e₂ z.1 →
      ContinuousAt u z := fun z hz ↦ by
    have := (continuousOn_comp_ang (e₁ := e₁) (e₂ := e₂) h1 hΦ).continuousAt
      ((isOpen_mulVec_ne_zero e₁ e₂).mem_nhds ((lowLen_pos_iff e₁ e₂ _).1 hz))
    exact this.comp (f := Prod.fst) continuous_fst.continuousAt
  have key := tendsto_integral_of_cutoff hν hu hC0 (fun z ↦ hC _)
    (fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ↦ cut k (lowLen e₁ e₂ z.1))
      ((continuous_cut k).comp ((continuous_lowLen e₁ e₂).comp continuous_fst)) 1
      fun z ↦ by simpa [abs_of_nonneg (cut_mem k _).1] using (cut_mem k _).2)
    (fun k z ↦ cut_mem k _) (fun k ↦ ?_)
    (U := {z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ | 0 < lowLen e₁ e₂ z.1}) hν0
    (fun z hz ↦ tendsto_cut hz)
  · rw [integral_map hY hu.aestronglyMeasurable] at key
    refine key.congr fun N ↦ (hrep N u hu ⟨C, fun z ↦ hC _⟩).symm ▸ rfl
  · refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : 0 < lowLen e₁ e₂ z.1
    · exact (((continuous_cut k).comp ((continuous_lowLen e₁ e₂).comp continuous_fst)).continuousAt).mul
        (hcu z hz)
    · have hz0 : lowLen e₁ e₂ z.1 < 1 / (k + 1) := by
        have : lowLen e₁ e₂ z.1 ≤ 0 := not_lt.1 hz
        exact this.trans_lt (by positivity)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt ((continuous_lowLen e₁ e₂).comp continuous_fst)
        continuous_const).mem_nhds hz0] with z' hz'
      show (0 : ℝ) = cut k (lowLen e₁ e₂ z'.1) * u z'
      rw [cut_eq_zero (show lowLen e₁ e₂ z'.1 < 1 / (k + 1) from hz'), zero_mul]

end IntermittentField.Corollaries.Wedge
