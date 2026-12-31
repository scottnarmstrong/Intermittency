module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Corollaries.Separations.Fixed
import IntermittentField.Corollaries.Separations.Fubini
import IntermittentField.Corollaries.Separations.Gauss
import IntermittentField.Corollaries.Separations.PairAll

/-! # Proof of `IntermittentField.tendsto_separations`

Corollary 3.11 (several separations) at `ν > 0` (`sections/06-genealogy.tex:148-150`). Condition on the Gaussian
vectors (Fubini, `crsepn_fubini`); for almost every value `G`, the nonzero-sum conditions of `crsepn_hpair` hold
(`crsepn_ae_sum_ne_zero`), `|A_r| / |□_{m-2}| → 1` (`crsepn_mass_tendsto`), the pair scales have heights tending to
`λ_ij` (`crsepn_hpair`), and Theorem 3.6(a) applies to the uniform point of `A_r` (`crsepn_fixedG`); then bounded
convergence.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

open Classical in
theorem tendsto_separations (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 2 ≤ r) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (lamb : ℝ) (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, 0 < θ l ∧ θ l < lamb)
    (hlimb : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lamb))
    (hlim : ∀ l, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (hsθ : ∀ N l l', θ l = θ l' → s N l = s N l')
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) (Φ : Fin r → ℝ → ℝ) (CΦ : ℝ) (LΦ : ℝ≥0)
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦl : ∀ i, LipschitzWith LΦ (Φ i)) :
    haveI : NeZero d := ⟨by omega⟩
    let lam₂ : Fin r → Fin r → ℝ := fun i j ↦ if i = j then lamb else
      ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l
    let x : ℕ → Vec d → (Fin (r - 1) → Vec d) → Fin r → Vec d := fun N x₁ G j ↦
      x₁ + Real.sqrt 2 • ∑ l : Fin (r - 1), if (l : ℕ) < j then (3 : ℝ) ^ s N l • G l else 0
    let gauss : Measure (Vec d) := Measure.pi fun _ ↦ gaussianReal 0 1
    let unif : ℕ → Measure (Vec d) := fun N ↦
      ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * (m N - 2)))) • volume.restrict (cube 0 (m N - 2))
    MatrixChaos.IsTreeData (fun _ ↦ lamb) lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lamb) → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      Tendsto (fun N ↦ ∫ ω, ∫ x₁, ∫ G, ∫ Z,
          (if ∀ j, x N x₁ G j ∈ cube 0 (m N - 2) then
            ∏ i, Φ i (Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
              (cube (latticePt (n N) (cellOf (n N) (x N x₁ G i))) (n N)) ω) ξ) * Z i)
          else 0)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss)
          ∂unif N ∂(M N).P.toMeasure) atTop
        (𝓝 (∫ ω, ∫ Z, ∏ i, Φ i (Real.sqrt 2 * Book.Ch02.vecNorm
            (matVecMul (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ξ) * Z i)
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) := by
  have _ := hξ -- the unit norm of `ξ` is not needed
  intro lam₂ x gauss unif
  have hnz : NeZero d := ⟨by omega⟩
  have hr1 : 0 < r - 1 := by omega
  have hnm : ∀ N, n N ≤ m N - 2 := fun N ↦ (hs N ⟨0, hr1⟩).1.le.trans (hs N ⟨0, hr1⟩).2.le
  have hlam : ∀ i, lam₂ i i = lamb := fun i ↦ by simp [lam₂]
  have hlam₂ : ∀ i j : Fin r, i ≠ j → lam₂ i j =
      ⨅ l : {l : Fin (r - 1) // min (i : ℕ) j ≤ l ∧ (l : ℕ) < max (i : ℕ) j}, θ l :=
    fun i j h ↦ by simp [lam₂, h]
  have hΦc : ∀ i, Continuous (Φ i) := fun i ↦ (hΦl i).continuous
  have hν : ∀ N, 0 ≤ (M N).nu := fun N ↦ (M N).nu_pos.le
  have hgood : ∀ᵐ G ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss), ∀ i j : Fin r, i < j →
      (∑ l : Fin (r - 1), if (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = lam₂ i j then G l else 0) ≠ 0 := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hij : i < j
    · obtain ⟨l₀, h1, h2, h3, h4⟩ := crsepn_min θ hij
      have := crsepn_ae_sum_ne_zero (d := d) (Finset.univ.filter fun l : Fin (r - 1) ↦
        (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = lam₂ i j) ⟨l₀, by
          simp [h1, h2, hlam₂ i j hij.ne, h3]⟩
      filter_upwards [this] with G hG _
      rwa [Finset.sum_filter] at hG
    · exact Filter.Eventually.of_forall fun G h ↦ absurd h hij
  have hmass : ∀ G : Fin (r - 1) → Vec d, Tendsto (fun N ↦ (crsepnUnif d (m N - 2)
      (crsepnA (m N) (s N) G)).toReal) atTop (𝓝 1) := fun G ↦
    crsepn_mass_tendsto hr hcstar.1 hν hγ hγ0 (fun N l ↦ by have := hs N l; omega)
      (fun l ↦ (hθ l).1) hlim G
  have hfix := fun G (hG : ∀ i j : Fin r, i < j →
      (∑ l : Fin (r - 1), if (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = lam₂ i j then G l else 0) ≠ 0) ↦
    crsepn_fixedG d hd cstar hcstar r hr R γ hγ hγ0 M hM hRot m n s hnm hϱ lamb lam₂ hlam G
      (crsepn_hpair hr hcstar.1 hγ hγ0 hs hθ hlimb hlim hsθ lam₂ hlam hlam₂ G hG) (hmass G) ξ Φ CΦ
      hΦb hΦc
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := hgood.exists
    exact (hfix G hG).1
  · intro Ω₀ _ P₀ _ G₀ hG₀ T hT1 hT2 Ω₁ _ P₁ _ Ξ hΞ
    have hmain : Tendsto (fun N ↦ ∫ G, ∫ x₁, ∫ ω, crsepnF (M N) Φ ξ (m N) (n N) (s N) ω x₁ G
        ∂(M N).P.toMeasure ∂crsepnUnif d (m N - 2) ∂(Measure.pi fun _ : Fin (r - 1) ↦ gauss))
        atTop (𝓝 (∫ ω, crsepnPsi Φ ξ (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁)) := by
      have hb1 : ∀ N G x₁, ‖∫ ω, crsepnF (M N) Φ ξ (m N) (n N) (s N) ω x₁ G
          ∂(M N).P.toMeasure‖ ≤ |CΦ| ^ r := fun N G x₁ ↦ by
        refine (norm_integral_le_of_norm_le_const (C := |CΦ| ^ r)
          (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (by simp)
        simpa using crsepnF_abs_le hΦb ξ (m N) (n N) (s N) ω x₁ G
      have hbd : ∀ N G, ‖∫ x₁, ∫ ω, crsepnF (M N) Φ ξ (m N) (n N) (s N) ω x₁ G
          ∂(M N).P.toMeasure ∂crsepnUnif d (m N - 2)‖ ≤ |CΦ| ^ r := fun N G ↦
        (norm_integral_le_of_norm_le_const (C := |CΦ| ^ r)
          (Filter.Eventually.of_forall fun x₁ ↦ hb1 N G x₁)).trans (by simp)
      have hlimit := tendsto_integral_of_dominated_convergence (μ := Measure.pi fun _ : Fin (r - 1) ↦ gauss)
        (F := fun N G ↦ ∫ x₁, ∫ ω, crsepnF (M N) Φ ξ (m N) (n N) (s N) ω x₁ G
          ∂(M N).P.toMeasure ∂crsepnUnif d (m N - 2))
        (f := fun _ ↦ ∫ ω, crsepnPsi Φ ξ (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁)
        (fun _ ↦ |CΦ| ^ r)
        (fun N ↦ (crsepn_measurable_integral (measurable_crsepnF hΦb hΦc ξ (m N) (n N)
          (s N))).aestronglyMeasurable)
        (integrable_const _)
        (fun N ↦ Filter.Eventually.of_forall fun G ↦ hbd N G)
        (by
          filter_upwards [hgood] with G hG
          exact (hfix G hG).2 Ω₀ P₀ G₀ hG₀ T hT1 hT2 Ω₁ P₁ Ξ hΞ)
      simpa using hlimit
    refine Tendsto.congr (fun N ↦ ?_) hmain
    have hfub := crsepn_fubini (μ := (M N).P.toMeasure) (ν := crsepnUnif d (m N - 2))
      (η := Measure.pi fun _ : Fin (r - 1) ↦ gauss)
      (f := fun ω x₁ G ↦ crsepnF (M N) Φ ξ (m N) (n N) (s N) ω x₁ G)
      (measurable_crsepnF hΦb hΦc ξ (m N) (n N) (s N))
      (fun ω x₁ G ↦ crsepnF_abs_le hΦb ξ (m N) (n N) (s N) ω x₁ G)
    rw [← hfub]
    refine integral_congr_ae ?_
    filter_upwards [crsepnC_ae (M N) (hnm N)] with ω hω
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₁ ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    by_cases h : ∀ j, x₁ + crsepnOff (s N) G j ∈ cube (0 : Vec d) (m N - 2)
    · have h' : ∀ j, x N x₁ G j ∈ cube (0 : Vec d) (m N - 2) := h
      simp only [crsepnF, h, h', implies_true, ↓reduceIte, crsepnPsi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)
      simp only [hω _ (h _)]
      rfl
    · have h' : ¬ ∀ j, x N x₁ G j ∈ cube (0 : Vec d) (m N - 2) := h
      simp [crsepnF, h, h']

end

end IntermittentField.Provider
