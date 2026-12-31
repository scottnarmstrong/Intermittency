module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Points.Similarity.Expectation
import ScalarMultifractal.Points.Similarity.GoodEvents
import ScalarMultifractal.Points.Similarity.LowerRate
import ScalarMultifractal.Points.Similarity.Realization
import ScalarMultifractal.Points.Similarity.Validity
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Moment

/-!
# Refined similarity (Proposition 8.1)

Source: `sections/08-points.tex:26-57`. The averages `G_N(p)` of the gradients of the cell averages and `J_N(p)` of the
increments, `p = 2q ∈ (0, 1]`, are comparable with `3^{γqN} E_N(q)`, up to a power of `N`, in one realization and in mean.

The proof follows the source for one direction and one scale: the two cell inequalities, the telescoping bound of the
oscillation of a cell by the gradients of the subcubes, and the absorption of the tail with `k` of order `log N`. It
differs in four points. The boundary cells are estimated by the masses, not by the Hölder seminorm; the lower bound for
`J_N` uses the means of `u` over the subcubes, not random points; `J_N` is treated at `ν = 0`, from the same cell
inequalities as `G_N`; and the coarse scale is `N - k`, so that `G_N` is not compared with `G_{N'}`. The error of the boundary cells is absorbed by the lower bound `E_N ≥ 3^{-N/4}`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

namespace Points

variable {d : ℕ}

/-- The bound of the averages is measurable, with a finite second moment. -/
private theorem massBound_valid {ι : Type} [Fintype ι] (e : ι → {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {P : Measure (ℤ → ShellField d)} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) {q : ℝ} (hq : 0 < q)
    (hB : ∀ i, ∫⁻ ω, (energyCellMass (some (e i)) (μ ω) (cube 0 0) / volume (cube (0 : Vec d) 0)) ^ (2 * q) ∂P ≠ ⊤) :
    Measurable (fun ω ↦ massBound e q (μ ω)) ∧ ∫⁻ ω, massBound e q (μ ω) ^ (2 : ℝ) ∂P ≠ ⊤ := by
  have hm (i : ι) (r : ℝ) : Measurable fun ω ↦
      (energyCellMass (some (e i)) (μ ω) (cube 0 0) / volume (cube (0 : Vec d) 0)) ^ r :=
    ((Pressure.Energy.measurable_energyCellMass hμ (some (e i)) (measurableSet_cube 0 0)).div_const _).pow_const r
  refine ⟨(Finset.measurable_fun_sum _ fun i _ ↦ hm i q).const_mul _, ?_⟩
  set K : ℝ≥0∞ := (1 + (volume (cube (0 : Vec d) (-2)))⁻¹ ^ q) * volume (cube (0 : Vec d) 0) ^ q
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.inv_ne_top.2 (volume_cube_pos _ _).ne')⟩)
    (ENNReal.rpow_ne_top_of_nonneg hq.le (volume_cube_lt_top _ _).ne)
  set K' : ℝ≥0∞ := K ^ (2 : ℝ) * (Finset.univ : Finset ι).card ^ ((2 : ℝ) - 1)
  have hK' : K' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun ω ↦ K' * ∑ i, (energyCellMass (some (e i)) (μ ω) (cube 0 0) /
    volume (cube (0 : Vec d) 0)) ^ (2 * q)) fun ω ↦ ?_)
  · rw [lintegral_const_mul' _ _ hK', lintegral_finsetSum _ fun i _ ↦ hm i _]
    exact ENNReal.mul_ne_top hK' (ENNReal.sum_ne_top.2 fun i _ ↦ hB i)
  · simp only [massBound]
    rw [ENNReal.mul_rpow_of_nonneg _ _ two_pos.le, mul_assoc]
    refine mul_le_mul' le_rfl ((ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ (by norm_num)).trans_eq ?_)
    simp only [← ENNReal.rpow_mul, mul_comm q 2]

end Points

/-- Proposition 8.1 (refined similarity in one realization, `08-points.tex:26–33`; proof `08-points.tex:35–57`). `γ₁`
is an existential constant of the data (`γ₁ ≤ γ_A` is not restated). For every `γ ≤ γ₁` and every `p = 2q ∈ (0, 1]`
there is `L` (data, `p`, `γ`) such that for every law, every energy measure and `μ = τ` or `μ = μ_ξ` for a fixed unit
`ξ`, with `E_N`, `G_N`, `J_N` of (e.setting.EGJ) at depth `N ≥ 2` (here `N + 2`, `N ∈ ℕ`), the three integrands being
a.e. measurable with finite means: almost surely on `{μ(A_*) > 0}`, for all large `N`,
`(N + 3)^{−L} 3^{γqN} E_N(q) ≤ G_N(p) ≤ (N + 3)^L 3^{γqN} E_N(q)`, and the same with `J_N(p)`; and the same
inequalities hold for the expectations, for all large `N`.
The masses are the cell masses `energyCellMass` (the event `μ(A_*) > 0` is that of the cell mass). -/
theorem refined_similarity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ1 : ℝ, 0 < γ1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ1 →
      ∀ p : ℝ, ∀ hp : 0 < p, p ≤ 1 → ∃ L : ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        let q : ℝ := p / 2
        let E : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          cellDensityAvg (energyCellMass s (μ ω)) q (by positivity) 0 (-2) (-((N : ℤ) + 2)) (by omega)
        let G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          cellGradientAvg s p hp ((N : ℤ) + 2) (by omega) ω
        let J : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          cellIncrementAvg s p hp ((N : ℤ) + 2) (by omega) ω
        let lo : ℕ → ℝ≥0∞ → ℝ≥0∞ := fun N x ↦
          ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ (-L) * (3 : ℝ) ^ (γ * q * ((N : ℝ) + 2))) * x
        let hi : ℕ → ℝ≥0∞ → ℝ≥0∞ := fun N x ↦
          ENNReal.ofReal (((N : ℝ) + 2 + 3) ^ L * (3 : ℝ) ^ (γ * q * ((N : ℝ) + 2))) * x
        (∀ N : ℕ, AEMeasurable (E N) M.P.toMeasure ∧ AEMeasurable (G N) M.P.toMeasure ∧
          AEMeasurable (J N) M.P.toMeasure ∧
          (∫⁻ ω, E N ω ∂M.P.toMeasure) < ⊤ ∧ (∫⁻ ω, G N ω ∂M.P.toMeasure) < ⊤ ∧
          (∫⁻ ω, J N ω ∂M.P.toMeasure) < ⊤) ∧
        (∀ᵐ ω ∂M.P.toMeasure, 0 < energyCellMass s (μ ω) (cube 0 (-2)) →
          ∀ᶠ N : ℕ in atTop, lo N (E N ω) ≤ G N ω ∧ G N ω ≤ hi N (E N ω) ∧
            lo N (E N ω) ≤ J N ω ∧ J N ω ≤ hi N (E N ω)) ∧
        ∀ᶠ N : ℕ in atTop,
          lo N (∫⁻ ω, E N ω ∂M.P.toMeasure) ≤ ∫⁻ ω, G N ω ∂M.P.toMeasure ∧
          ∫⁻ ω, G N ω ∂M.P.toMeasure ≤ hi N (∫⁻ ω, E N ω ∂M.P.toMeasure) ∧
          lo N (∫⁻ ω, E N ω ∂M.P.toMeasure) ≤ ∫⁻ ω, J N ω ∂M.P.toMeasure ∧
          ∫⁻ ω, J N ω ∂M.P.toMeasure ≤ hi N (∫⁻ ω, E N ω ∂M.P.toMeasure) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A₀, C₁, γ₁, hA₀, hC₁, hγ₁, H₁⟩ := Points.exists_bad_events d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := Points.exists_lower_rate d hd cstar hcstar κ hκ
  obtain ⟨C₃, γ₃, hC₃, hγ₃, H₃⟩ := Points.exists_averages_valid d hd cstar hcstar
  obtain ⟨γ₄, hγ₄, H₄⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, H₅⟩ := Pressure.Energy.exists_energyCellMass_moment_le d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, H₆⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ₇, hγ₇, H₇⟩ := Pressure.Energy.exists_lintegral_cellDensityAvg_le d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (min γ₅ γ₆) (min γ₇ (1 / 4))), by positivity,
    fun γ hγ hle p hp hp1 ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hle1, hle2⟩, hle3, hle4⟩, ⟨hle5, hle6⟩, hle7, hle8⟩ := hle
  obtain ⟨L, N₁, hL, H⟩ := Points.exists_comparison d hp hp1 hA₀
  refine ⟨L + 1, fun M hM hrot μ hμ s ↦ ?_⟩
  intro q E G J lo hi
  obtain ⟨ι, hι, e, H⟩ := H s
  obtain ⟨B, hB, hgood⟩ := H₁ γ hγ hle1 M hM hrot μ hμ
  obtain ⟨hY, hlow⟩ := H₂ γ hγ hle2 M hM hrot μ hμ s
  obtain ⟨hmeas, hbound⟩ := H₃ γ hγ hle3 M hM hrot s p hp hp1
  obtain ⟨B₅, hB₅, H₅⟩ := H₅ γ hγ hle5 (2 * (p / 2)) (by positivity)
  obtain ⟨α, -, H₆⟩ := H₆ γ hγ hle6
  obtain ⟨B₇, hB₇, H₇⟩ := H₇ γ hγ hle7 (p / 2) (half_pos hp)
  obtain ⟨hT, hT2⟩ := Points.massBound_valid (P := M.P.toMeasure) e hμ.2.1 (half_pos hp) fun i ↦
    ((H₅ M hM hrot μ hμ (some (e i)) 0 0 subset_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₅)).ne
  have hE (N : ℕ) := H₇ M hM hrot μ hμ s (-((N : ℤ) + 2)) (by omega)
  -- the comparisons in one realization
  have hreal : ∀ᵐ ω ∂M.P.toMeasure, ∀ N : ℕ, E N ω ≤ Points.massBound e (p / 2) (μ ω) ∧
      (max N₁ 3 ≤ N → ω ∉ B (N + 2) → ∀ X : ℝ≥0∞, (X = G N ω ∨ X = J N ω) →
        X ≤ ENNReal.ofReal (d * ((N : ℝ) + 2 + 3) ^ L) * (ENNReal.ofReal ((3 : ℝ) ^ (γ * (p / 2) * ((N : ℝ) + 2))) * E N ω +
          ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2)))) * Points.massBound e (p / 2) (μ ω)) ∧
        ENNReal.ofReal ((3 : ℝ) ^ (γ * (p / 2) * ((N : ℝ) + 2))) * E N ω ≤ ENNReal.ofReal (d * ((N : ℝ) + 2 + 3) ^ L) *
          (X + ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 8 * ((N : ℝ) + 2)))) * Points.massBound e (p / 2) (μ ω))) := by
    filter_upwards [hgood, H₄ γ hγ hle4 M hM hrot μ hμ, (H₆ M hM hrot).2] with ω h1 h2 h3 N
    obtain ⟨hA, hF⟩ := h2
    have h := H hA (h3 0) (fun s ↦ ⟨(hF s).1, (hF s).2.1⟩) (N + 2) (by omega) (by omega)
    refine ⟨h.1, fun hN hb X hX ↦ ?_⟩
    have h' := h.2 hγ.le hle8 (by omega) (h1 (N + 2) (by omega) hb) X hX
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h'
  have key {X : ℕ → (ℤ → ShellField d) → ℝ≥0∞} (hX : (∀ N ω, X N ω = G N ω) ∨ ∀ N ω, X N ω = J N ω) :=
    Points.comparison_of_good_events (P := M.P.toMeasure) (E := E) (X := X)
      (T := fun ω ↦ Points.massBound e (p / 2) (μ ω)) (B := fun N ↦ B (N + 2))
      (Y := {ω | 0 < energyCellMass s (μ ω) (cube 0 (-2))}) (a := γ * (p / 2)) (C := C₁ + C₃) (D := d) (L := L)
      (N₀ := max N₁ 3) (by positivity) (by nlinarith) (by positivity) (by exact_mod_cast (by omega : 1 ≤ d)) hL
      (fun N ↦ (hE N).1.aemeasurable) hT.aemeasurable hT2
      (fun N ↦ (hB (N + 2)).trans (ENNReal.ofReal_le_ofReal (by
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
      (hreal.mono fun ω h N _ ↦ (h N).1)
      (hbound.mono fun ω h N _ ↦ by
        have h' := h ((N : ℤ) + 2) (by omega)
        have hle : ENNReal.ofReal (C₃ * (3 : ℝ) ^ (((N : ℤ) + 2 : ℤ) : ℝ)) ≤
            ENNReal.ofReal ((C₁ + C₃) * (3 : ℝ) ^ ((N : ℝ) + 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rcases hX with hX | hX
        · exact (hX N ω).trans_le (h'.1.trans hle)
        · exact (hX N ω).trans_le (h'.2.trans hle))
      (hreal.mono fun ω h N hN hb ↦ (h N).2 hN hb (X N ω) (hX.imp (fun h ↦ h N ω) fun h ↦ h N ω))
      hY (hlow.mono fun ω h hω ↦ h hω (p / 2) (half_pos hp) (by linarith))
  obtain ⟨G1, G2⟩ := key (X := G) (Or.inl fun _ _ ↦ rfl)
  obtain ⟨J1, J2⟩ := key (X := J) (Or.inr fun _ _ ↦ rfl)
  refine ⟨fun N ↦ ?_, ?_, ?_⟩
  · have hfin {F : (ℤ → ShellField d) → ℝ≥0∞}
        (h : ∀ᵐ ω ∂M.P.toMeasure, F ω ≤ ENNReal.ofReal (C₃ * (3 : ℝ) ^ (((N : ℤ) + 2 : ℤ) : ℝ))) :
        ∫⁻ ω, F ω ∂M.P.toMeasure < ⊤ := by
      refine (lintegral_mono_ae h).trans_lt ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    exact ⟨(hE N).1.aemeasurable, (hmeas _ (by omega)).1, (hmeas _ (by omega)).2,
      (hE N).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₇),
      hfin (hbound.mono fun ω h ↦ (h _ (by omega)).1), hfin (hbound.mono fun ω h ↦ (h _ (by omega)).2)⟩
  · filter_upwards [G1, J1] with ω g j hω
    filter_upwards [g hω, j hω] with N g j
    exact ⟨g.1, g.2, j.1, j.2⟩
  · filter_upwards [G2, J2] with N g j
    exact ⟨g.1, g.2, j.1, j.2⟩

end

end ScalarMultifractal
