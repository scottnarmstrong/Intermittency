module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.bK
import IntermittentField.Zero.Dissipation.Ident
import IntermittentField.Zero.Dissipation.PairBounds
import IntermittentField.Zero.Dissipation.TwoSided
import IntermittentField.Zero.Dissipation.Scaled
import IntermittentField.Corollaries.DissPair.Count
import IntermittentField.Genealogy.Translated.Cell
import IntermittentField.Genealogy.Split.Basic
import AnomalousScaling.Model.Core.Facts

/-! # Proof of `IntermittentField.tendsto_dissipation_pair_inviscid`

Corollary 3.9(b) at `ν = 0` (`sections/09-zero.tex:10`): the pair limit
`E ⨍_P (μ_e ⊗ μ_e)(A(P))/|A(P)| → e^{4bλ}` for `μ_e` the total variation of `e·𝓜_{γ,m} e`. The box sandwich for
`μ_e` (`zdiss_pair_bounds`, using the a.s. positivity and null faces of `𝓜`), the density identification
`zdiss_density_eq`, the box property at `ν = 0` (`zdiss_box0`) and the abstract two-sided bound `zdiss_two_sided`
give the limit by `zdiss_tendsto_of_two_sided`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_dissipation_pair_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (Mγ : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
    (hMγ : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    let μe : ℕ → (ℤ → ShellField d) → Measure (Vec d) := fun N ω ↦
      SignedMeasure.totalVariation ((Mγ N ω).mapRange
        ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
          (AddMonoidHom.mulRight (Matrix.vecMulVec e e)))
        (continuous_id.mul continuous_const).matrix_trace)
    let A : ℕ → (Fin d → ℤ) → Set (Vec d × Vec d) := fun N y ↦
      {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        ((μe N ω).prod (μe N ω) (A N y)).toReal / (volume (A N y)).toReal) ∂(M N).P.toMeasure)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (4 * MatrixChaos.bK d 1 * lam)))) := by
  intro μe A
  have hNZ : NeZero d := ⟨by omega⟩
  classical
  obtain ⟨γA, hγA, hprop⟩ := zdiss_scaled_properties d hd cstar hcstar
  obtain ⟨C, hC0, hC⟩ := dpair_card_high_le (d := d) (by omega)
  set Es := Real.exp (4 * MatrixChaos.bK d 1 * lam) with hEs
  have hEs0 : 0 < Es := Real.exp_pos _
  show Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
      ((zdissMu (Mγ N ω) e).prod (zdissMu (Mγ N ω) e)
        (dpairA (latticePt (n N) y.1) (n N))).toReal /
        (volume (dpairA (latticePt (n N) y.1) (n N))).toReal) ∂(M N).P.toMeasure)
      atTop (𝓝 (ENNReal.ofReal Es))
  refine zdiss_tendsto_of_two_sided (C := C) hEs0 fun j hj2 hCj ε hε hεE ↦ ?_
  have hγle : ∀ᶠ N in atTop, γ N ≤ γA := hγ0.eventually (ge_mem_nhds hγA)
  have hbox0 := zdiss_box0 d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn Mγ hMγ lam hlam hlim
    e he j hε
  -- the density of `μ_e` on the children
  let Xb : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun N y b ω ↦
    (zdissMu (Mγ N ω) e (dpairQ (latticePt (n N) y) (n N - j) b)).toReal / ((3 : ℝ) ^ (n N - j)) ^ d
  have hXb0 : ∀ N y b ω, 0 ≤ Xb N y b ω := fun N y b ω ↦ div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hXeq : ∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - j) (n N),
      ∀ᵐ ω ∂(M N).P.toMeasure, Xb N y b ω = zdissX0 (n N - j) (Mγ N) e (dpairIota j y b) ω := by
    filter_upwards [hMγ, hγle] with N hMN hle y hy b hb
    obtain ⟨hpsd, -⟩ := hprop (γ N) (hγ N) hle (M N) (hM N) (hRot N) (m N) (Mγ N) hMN
    filter_upwards [hpsd] with ω hω
    unfold zdissX0
    rw [latticePt_dpairIota j rfl y b]
    exact zdiss_density_eq (Mγ N ω) e hω _ _
  have hmem : ∀ N, ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - j) (n N),
      dpairQ (latticePt (n N) y) (n N - j) b ⊆ cube 0 (m N) := fun N y hy b hb ↦ by
    have h1 : dpairIota j y b ∈ cellIndex d (n N - j) (m N - 2) := dpair_iota_mem j rfl (hn N) hy hb
    have h2 : cube (latticePt (n N - j) (dpairIota j y b)) (n N - j) ⊆ cube 0 (m N) :=
      (gncells_cube_sub (by have := hn N; omega) h1).trans (gnsplit_cube_mono (by omega))
    rwa [latticePt_dpairIota j rfl y b] at h2
  have hmemI : ∀ N, ∀ b ∈ dpairIdx d (n N) (n N - j), b ∈ cellIndex d (n N - j) (n N) := fun N b hb ↦ by
    simpa [dpairIdx] using hb
  have hmemH : ∀ N, ∀ p ∈ dpairHigh d (n N) (n N - j), p.1 ∈ cellIndex d (n N - j) (n N) ∧
      p.2 ∈ cellIndex d (n N - j) (n N) := fun N p hp ↦ by
    have := (Finset.mem_filter.1 hp).1
    rw [Finset.mem_product] at this
    exact ⟨hmemI N _ this.1, hmemI N _ this.2⟩
  have hκ : 0 ≤ C / (3 : ℝ) ^ j := by positivity
  have hLpos := fun N ↦ (hC j (n N) hj2 hCj).1
  have hcard := fun N ↦ (hC j (n N) hj2 hCj).2
  refine zdiss_two_sided (P := fun N ↦ (M N).P.toMeasure)
    (I := fun N ↦ cellIndex d (n N) (m N - 2)) (fun N ↦ finite_cellIndex d _ _)
    (L := fun N ↦ dpairLow d (n N) (n N - j)) (H := fun N ↦ dpairHigh d (n N) (n N - j))
    (X := fun N p y ω ↦ Xb N y p.1 ω * Xb N y p.2 ω)
    (r := fun N y ω ↦ ((zdissMu (Mγ N ω) e).prod (zdissMu (Mγ N ω) e)
        (dpairA (latticePt (n N) y) (n N))).toReal / (volume (dpairA (latticePt (n N) y) (n N))).toReal)
    hκ hε hεE hLpos (fun N ↦ dpairLow_subset_high _ _) hcard
    (fun N p y ω ↦ mul_nonneg (hXb0 _ _ _ _) (hXb0 _ _ _ _)) ?_ ?_
  · filter_upwards [hbox0, hXeq] with N hB hX p hp
    obtain ⟨hp1, hp2⟩ := hmemH N p hp
    obtain ⟨hI, hA⟩ := hB p.1 hp1 p.2 hp2
    have hae : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ᵐ ω ∂(M N).P.toMeasure,
        Xb N y p.1 ω * Xb N y p.2 ω = zdissX0 (n N - j) (Mγ N) e (dpairIota j y p.1) ω *
          zdissX0 (n N - j) (Mγ N) e (dpairIota j y p.2) ω := fun y hy ↦ by
      filter_upwards [hX y hy _ hp1, hX y hy _ hp2] with ω h1 h2
      rw [h1, h2]
    refine ⟨fun y hy ↦ (hI y hy).congr (by filter_upwards [hae y hy] with ω h; exact h.symm), ?_⟩
    have key : (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ ∫ ω, Xb N y.1 p.1 ω * Xb N y.1 p.2 ω
        ∂(M N).P.toMeasure) = cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ ∫ ω,
          zdissX0 (n N - j) (Mγ N) e (dpairIota j y.1 p.1) ω *
            zdissX0 (n N - j) (Mγ N) e (dpairIota j y.1 p.2) ω ∂(M N).P.toMeasure := by
      congr 1
      funext y
      exact integral_congr_ae (hae y.1 y.2)
    rw [key]
    exact hA
  · filter_upwards [hMγ, hγle] with N hMN hle
    obtain ⟨hpsd, hfr⟩ := hprop (γ N) (hγ N) hle (M N) (hM N) (hRot N) (m N) (Mγ N) hMN
    have hS := finite_cellIndex d (n N) (m N - 2)
    have hnull : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ dpairIdx d (n N) (n N - j),
        ∀ᵐ ω ∂(M N).P.toMeasure,
        zdissMu (Mγ N ω) e (frontier (dpairQ (latticePt (n N) y) (n N - j) b)) = 0 := by
      intro y hy b hb
      filter_upwards [hpsd, hfr (latticePt (n N) y + latticePt (n N - j) b) (n N - j)
        (hmem N y hy b (hmemI N b hb))] with ω h1 h2
      have h2' : Mγ N ω (frontier (dpairQ (latticePt (n N) y) (n N - j) b)) = 0 := h2
      rw [zdiss_totalVariation_apply _ e h1 isClosed_frontier.measurableSet, h2']
      simp [vecDot, matVecMul]
    rw [ae_ball_iff hS.countable]
    intro y hy
    have : ∀ᵐ ω ∂(M N).P.toMeasure, ∀ b ∈ dpairIdx d (n N) (n N - j),
        zdissMu (Mγ N ω) e (frontier (dpairQ (latticePt (n N) y) (n N - j) b)) = 0 :=
      (ae_ball_iff (dpairIdx d (n N) (n N - j)).countable_toSet).2 (hnull y hy)
    filter_upwards [this] with ω hω
    exact zdiss_pair_bounds (latticePt (n N) y) (by have := hn N; omega) (zdissMu (Mγ N ω) e)
      (fun b hb ↦ hω b hb) (hLpos N)

end

end IntermittentField.Provider
