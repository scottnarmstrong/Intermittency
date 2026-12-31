module

public import IntermittentField.Corollaries.DissPair.Box
public import IntermittentField.Corollaries.DissPair.XNonneg
import IntermittentField.Corollaries.DissPair.Count
import IntermittentField.Genealogy.Descent.Average

/-! # The two-sided bound on the pair integral for fixed `N₀` -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- For `N₀` large and `ε` small the pair integral is, eventually, within the factor
`1 + C 3^{-N₀}` and the error `ε` of `e^{4bλ}`. -/
theorem dpair_two_sided (d : ℕ)
    (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (N₀ : ℕ) (k : ℤ), 2 ≤ N₀ → C ≤ (3 : ℝ) ^ N₀ → 0 < (dpairLow d k (k - N₀)).card ∧
      ((dpairHigh d k (k - N₀)).card : ℝ) ≤
        (1 + C / (3 : ℝ) ^ N₀) * (dpairLow d k (k - N₀)).card)
    {N₀ : ℕ} (hN₀ : 2 ≤ N₀) (hCN : C ≤ (3 : ℝ) ^ N₀) {ε : ℝ} (hε : 0 < ε)
    (hεE : ε ≤ Real.exp (4 * MatrixChaos.bK d 1 * lam)) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ᶠ N in atTop,
      ENNReal.ofReal ((Real.exp (4 * MatrixChaos.bK d 1 * lam) - ε) / (1 + C / (3 : ℝ) ^ N₀)) ≤
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
          (∫ z in dpairA (latticePt (n N) y.1) (n N), dpairF (M N) (m N) e ω z.1 *
            dpairF (M N) (m N) e ω z.2) / (volume (dpairA (latticePt (n N) y.1) (n N))).toReal)
          ∂(M N).P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
          (∫ z in dpairA (latticePt (n N) y.1) (n N), dpairF (M N) (m N) e ω z.1 *
            dpairF (M N) (m N) e ω z.2) / (volume (dpairA (latticePt (n N) y.1) (n N))).toReal)
          ∂(M N).P.toMeasure ≤
        ENNReal.ofReal ((1 + C / (3 : ℝ) ^ N₀) * (Real.exp (4 * MatrixChaos.bK d 1 * lam) + ε)) := by
  have : NeZero d := ⟨by omega⟩
  set Es := Real.exp (4 * MatrixChaos.bK d 1 * lam) with hEs
  filter_upwards [dpair_box d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim
    e he N₀ hε] with N hbox
  obtain ⟨hL, hH⟩ := hC N₀ (n N) hN₀ hCN
  have hnN := hn N
  have hS := finite_cellIndex d (n N) (m N - 2)
  set μ := (M N).P.toMeasure with hμ
  set L := dpairLow d (n N) (n N - N₀) with hLdef
  set H := dpairHigh d (n N) (n N - N₀) with hHdef
  set X : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun p y ω ↦
    dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y p.1) ω *
      dpairX (M N) (m N) (n N - N₀) e (dpairIota N₀ y p.2) ω with hX
  have hmemIdx : ∀ a, a ∈ dpairIdx d (n N) (n N - N₀) ↔ a ∈ cellIndex d (n N - N₀) (n N) :=
    fun a ↦ (finite_cellIndex d (n N - N₀) (n N)).mem_toFinset
  have hsub : ∀ s : Finset ((Fin d → ℤ) × (Fin d → ℤ)),
      s ⊆ dpairIdx d (n N) (n N - N₀) ×ˢ dpairIdx d (n N) (n N - N₀) →
      ∀ p ∈ s, p.1 ∈ cellIndex d (n N - N₀) (n N) ∧ p.2 ∈ cellIndex d (n N - N₀) (n N) := by
    intro s hs p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 (hs hp)
    exact ⟨(hmemIdx _).1 h1, (hmemIdx _).1 h2⟩
  have hLs : L ⊆ dpairIdx d (n N) (n N - N₀) ×ˢ dpairIdx d (n N) (n N - N₀) :=
    Finset.filter_subset _ _
  have hHs : H ⊆ dpairIdx d (n N) (n N - N₀) ×ˢ dpairIdx d (n N) (n N - N₀) :=
    Finset.filter_subset _ _
  have hnn : ∀ s, s ⊆ dpairIdx d (n N) (n N - N₀) ×ˢ dpairIdx d (n N) (n N - N₀) →
      ∀ p ∈ s, ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ ω, 0 ≤ X p y ω := by
    intro s hs p hp y hy ω
    obtain ⟨h1, h2⟩ := hsub s hs p hp
    exact mul_nonneg (dpairX_nonneg _ _ e ω (by omega) (dpair_iota_mem N₀ rfl (hn N) hy h1))
      (dpairX_nonneg _ _ e ω (by omega) (dpair_iota_mem N₀ rfl (hn N) hy h2))
  have hval : ∀ s, s ⊆ dpairIdx d (n N) (n N - N₀) ×ˢ dpairIdx d (n N) (n N - N₀) →
      ∀ c : ℝ, 0 < c →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        (∑ p ∈ s, X p y.1 ω) / c) ∂μ =
      ENNReal.ofReal ((∑ p ∈ s, cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        ∫ ω, X p y.1 ω ∂μ) / c) := by
    intro s hs c hc
    have hint : ∀ y : cellIndex d (n N) (m N - 2),
        Integrable (fun ω ↦ (∑ p ∈ s, X p y.1 ω) / c) μ := fun y ↦
      (integrable_finsetSum _ fun p hp ↦ (hbox _ (hsub s hs p hp).1 _ (hsub s hs p hp).2).1 y.1 y.2).div_const c
    rw [dpair_lintegral_cellAvg hS (fun y ω ↦ (∑ p ∈ s, X p y.1 ω) / c) hint
      (fun y ω ↦ div_nonneg (Finset.sum_nonneg fun p hp ↦ hnn s hs p hp y.1 y.2 ω) hc.le)]
    congr 1
    have : ∀ y : cellIndex d (n N) (m N - 2), ∫ ω, (∑ p ∈ s, X p y.1 ω) / c ∂μ =
        (∑ p ∈ s, ∫ ω, X p y.1 ω ∂μ) / c := fun y ↦ by
      rw [integral_div, integral_finsetSum _ fun p hp ↦
        (hbox _ (hsub s hs p hp).1 _ (hsub s hs p hp).2).1 y.1 y.2]
    simp_rw [this]
    exact dpair_cellAvg_finset_sum hS s (fun p y ↦ ∫ ω, X p y.1 ω ∂μ) c
  have hbd : ∀ p ∈ L ∪ H, |cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω, X p y.1 ω ∂μ) -
      Es| ≤ ε := by
    intro p hp
    have hp' : p ∈ dpairIdx d (n N) (n N - N₀) ×ˢ dpairIdx d (n N) (n N - N₀) := by
      rcases Finset.mem_union.1 hp with h | h
      · exact hLs h
      · exact hHs h
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp'
    exact (hbox _ ((hmemIdx _).1 h1) _ ((hmemIdx _).1 h2)).2
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL
  have hHL : L.card ≤ H.card := Finset.card_le_card (dpairLow_subset_high (d := d) (n N) (n N - N₀))
  have hHpos : (0 : ℝ) < H.card := lt_of_lt_of_le hLpos (by exact_mod_cast hHL)
  have hκ : 0 ≤ C / (3 : ℝ) ^ N₀ := by positivity
  have hEs0 : 0 < Es := Real.exp_pos _
  have hlow : ∀ y ∈ cellIndex d (n N) (m N - 2), ∀ ω,
      (∑ p ∈ L, X p y ω) / H.card ≤ (∫ z in dpairA (latticePt (n N) y) (n N),
        dpairF (M N) (m N) e ω z.1 * dpairF (M N) (m N) e ω z.2) /
          (volume (dpairA (latticePt (n N) y) (n N))).toReal ∧
      (∫ z in dpairA (latticePt (n N) y) (n N), dpairF (M N) (m N) e ω z.1 *
        dpairF (M N) (m N) e ω z.2) / (volume (dpairA (latticePt (n N) y) (n N))).toReal ≤
        (∑ p ∈ H, X p y ω) / L.card := fun y hy ω ↦
    dpair_cell_bounds (M N) (m N) e ω N₀ hnN hy hL
  have hsumL : (L.card : ℝ) * (Es - ε) ≤ ∑ p ∈ L, cellAvg (cellIndex d (n N) (m N - 2))
      fun y ↦ ∫ ω, X p y.1 ω ∂μ := by
    calc (L.card : ℝ) * (Es - ε) = ∑ _p ∈ L, (Es - ε) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun p hp ↦ by
        have := (abs_le.1 (hbd p (Finset.mem_union_left _ hp))).1
        linarith
  have hsumH : ∑ p ∈ H, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ ∫ ω, X p y.1 ω ∂μ) ≤
      (H.card : ℝ) * (Es + ε) := by
    calc _ ≤ ∑ _p ∈ H, (Es + ε) := Finset.sum_le_sum fun p hp ↦ by
          have := (abs_le.1 (hbd p (Finset.mem_union_right _ hp))).2
          linarith
      _ = _ := by simp; ring
  constructor
  · calc ENNReal.ofReal ((Es - ε) / (1 + C / (3 : ℝ) ^ N₀)) ≤ ENNReal.ofReal
          ((∑ p ∈ L, cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦ ∫ ω, X p y.1 ω ∂μ) /
            H.card) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_div_iff₀ (by positivity) hHpos]
          have h1 : (Es - ε) * H.card ≤ (Es - ε) * ((1 + C / (3 : ℝ) ^ N₀) * L.card) :=
            mul_le_mul_of_nonneg_left hH (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left hsumL (by positivity : (0 : ℝ) ≤ 1 + C / (3 : ℝ) ^ N₀)]
      _ = _ := (hval L hLs _ hHpos).symm
      _ ≤ _ := lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
          (gndesc_cellAvg_mono hS fun y ↦ (hlow y.1 y.2 ω).1)
  · calc _ ≤ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
            (∑ p ∈ H, X p y.1 ω) / L.card) ∂μ :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
            (gndesc_cellAvg_mono hS fun y ↦ (hlow y.1 y.2 ω).2)
      _ = ENNReal.ofReal ((∑ p ∈ H, cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
            ∫ ω, X p y.1 ω ∂μ) / L.card) := hval H hHs _ hLpos
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hLpos]
          nlinarith [mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ Es + ε)]

end

end IntermittentField
