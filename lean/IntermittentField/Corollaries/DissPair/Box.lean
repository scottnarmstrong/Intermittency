module

public import IntermittentField.Corollaries.DissPair.Nest
public import IntermittentField.Corollaries.DissPair.Lin

/-! # The second moments of products of two child energies of a cell -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- For fixed `N₀`: `⨍_P E[X_a X_{a'}] → e^{4bλ}` uniformly over the children `a, a'` of `P`. -/
theorem dpair_box (d : ℕ)
    (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ᶠ N in atTop, ∀ a ∈ cellIndex d (n N - N₀) (n N), ∀ a' ∈ cellIndex d (n N - N₀) (n N),
      (∀ y ∈ cellIndex d (n N) (m N - 2),
        Integrable (fun ω ↦ dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y a) ω *
          dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y a') ω) (M N).P.toMeasure) ∧
      |cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a) ω *
            dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a') ω ∂(M N).P.toMeasure) -
        Real.exp (4 * MatrixChaos.bK d 1 * lam)| ≤ ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨-, hW⟩ := dpair_cell_moment d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam
    hlam hlim e he
  obtain ⟨ev, ht⟩ := dpair_nested d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam
    hlim e N₀
  set Es := Real.exp (4 * MatrixChaos.bK d 1 * lam) with hEs
  have hEs0 : 0 < Es := Real.exp_pos _
  set θ := ε / (6 * (Es + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hβ : Tendsto (fun N ↦ (3 : ℝ) ^ (d * N₀) * cellAvg (cellIndex d (n N - N₀) (m N - 2))
      fun y ↦ ∫ ω, (dpairX (M N) (m N) (n N - N₀) e y.1 ω -
        dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y.1) ω) ^ 2
          ∂(M N).P.toMeasure) atTop (𝓝 0) := by
    simpa using ht.const_mul ((3 : ℝ) ^ (d * N₀))
  have hG := (hβ.const_mul (θ + 1 / (2 * θ)  + 1 / (2 * θ))).add (hW.const_mul (3 * θ / 2))
  have hlt : (θ + 1 / (2 * θ) + 1 / (2 * θ)) * 0 + 3 * θ / 2 * Es < ε / 2 := by
    have : 3 * θ / 2 * Es = ε / 4 * (Es / (Es + 1)) := by
      rw [hθ]; field_simp; ring
    rw [mul_zero, zero_add, this]
    have : Es / (Es + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hWe := hW.eventually (Metric.ball_mem_nhds Es (half_pos hε))
  filter_upwards [ev, hG.eventually_lt_const hlt, hWe] with N hev hGN hWN
  intro a ha a' ha'
  have hι : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - N₀) (n N),
      dpairIota N₀ y b ∈ cellIndex d (n N - N₀) (m N - 2) := fun y hy b hb ↦
    dpair_iota_mem N₀ rfl (hn N) hy hb
  have hfact : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ b ∈ cellIndex d (n N - N₀) (n N),
      Integrable (fun ω ↦ dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y b) ω ^ 2)
        (M N).P.toMeasure ∧
      Integrable (fun ω ↦ dpairW (M N) (m N) (n N) lam e y ω ^ 2) (M N).P.toMeasure ∧
      AEMeasurable (dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y b)) (M N).P.toMeasure ∧
      AEMeasurable (dpairW (M N) (m N) (n N) lam e y) (M N).P.toMeasure := by
    intro y hy b hb
    have := hev _ (hι y hy b hb)
    rw [dpair_parent_iota N₀ (n N) y b hb] at this
    exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2⟩
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · exact dpair_integrable_mul (hfact y hy a ha).2.2.1 (hfact y hy a' ha').2.2.1
      (hfact y hy a ha).1 (hfact y hy a' ha').1
  have hS := finite_cellIndex d (n N) (m N - 2)
  set φ : (Fin d → ℤ) → ℝ := fun y ↦ ∫ ω, (dpairX (M N) (m N) (n N - N₀) e y ω -
    dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y) ω) ^ 2 ∂(M N).P.toMeasure with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hpa : ∀ b ∈ cellIndex d (n N - N₀) (n N),
      cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω, (dpairX (M N) (m N) (n N - N₀) e
        (dpairIota N₀ y.1 b) ω - dpairW (M N) (m N) (n N) lam e y.1 ω) ^ 2
          ∂(M N).P.toMeasure) ≤
      (3 : ℝ) ^ (d * N₀) * cellAvg (cellIndex d (n N - N₀) (m N - 2)) (fun y ↦ φ y.1) := by
    intro b hb
    have := dpair_cellAvg_iota_le (k := m N - 2) N₀ rfl (hn N) hb φ hφ0
    refine le_trans (le_of_eq ?_) this
    congr 1
    funext y
    simp only [hφ, dpair_parent_iota N₀ (n N) y.1 b hb]
  have hpt : ∀ y : cellIndex d (n N) (m N - 2),
      |(∫ ω, dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a) ω *
          dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a') ω ∂(M N).P.toMeasure) -
        ∫ ω, dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2 ∂(M N).P.toMeasure| ≤
      1 / (2 * θ) * ∫ ω, (dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a) ω -
        dpairW (M N) (m N) (n N) lam e y.1 ω) ^ 2 ∂(M N).P.toMeasure +
      (θ + 1 / (2 * θ)) * ∫ ω, (dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a') ω -
        dpairW (M N) (m N) (n N) lam e y.1 ω) ^ 2 ∂(M N).P.toMeasure +
      3 * θ / 2 * ∫ ω, dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2 ∂(M N).P.toMeasure := fun y ↦
    dpair_mul_sub_bound (hfact y.1 y.2 a ha).2.2.1 (hfact y.1 y.2 a' ha').2.2.1
      (hfact y.1 y.2 a ha).2.2.2 (hfact y.1 y.2 a ha).1 (hfact y.1 y.2 a' ha').1
      (hfact y.1 y.2 a ha).2.1 hθ0
  have hAvg := dpair_cellAvg_abs_le hS hpt
  rw [dpair_cellAvg_sub hS] at hAvg
  have h1 := hpa a ha
  have h2 := hpa a' ha'
  have hc1 : 0 ≤ 1 / (2 * θ) := by positivity
  have hc2 : 0 ≤ θ + 1 / (2 * θ) := by positivity
  have hD := Metric.mem_ball.1 hWN
  rw [Real.dist_eq] at hD
  have hlt' := abs_lt.1 hD
  calc _ = |(cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a) ω *
            dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y.1 a') ω ∂(M N).P.toMeasure) -
        cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2 ∂(M N).P.toMeasure)) +
        (cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2 ∂(M N).P.toMeasure) - Es)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by
        have : |cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω,
          dpairW (M N) (m N) (n N) lam e y.1 ω ^ 2 ∂(M N).P.toMeasure) - Es| ≤ ε / 2 :=
          (abs_lt.2 hlt').le
        nlinarith [mul_le_mul_of_nonneg_left h1 hc1, mul_le_mul_of_nonneg_left h2 hc2])

end

end IntermittentField
