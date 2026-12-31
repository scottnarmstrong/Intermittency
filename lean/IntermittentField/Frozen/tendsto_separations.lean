module

import IntermittentField.Provider.tendsto_separations
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.cellOf

/-! # `tendsto_separations`

Source: *The intermittent field*, `sections/01-statements.tex:373-382`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

open Classical in
/-- Corollary 3.11 at `ν > 0`: several separations (0-based: `s l`, `θ l` for `l < r − 1`). The
marks all have height `λ♭`, and `λ_ij = min_{i ≤ l < j} θ_l` for `i < j`. `x₁` uniform in
`□_{m−2}`, `N_l` independent standard Gaussian vectors, `x_j = x₁ + √2 ∑_{l<j} 3^{s_l} N_l`,
`Z_i` independent standard Gaussians; `Q_j` the cell of scale `n` containing `x_j` (`cellOf`), on
`𝒢 = {x_j ∈ □_{m−2} ∀ j}`. -/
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
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁)) :=
  by exact IntermittentField.Provider.tendsto_separations d hd cstar hcstar r hr R γ hγ hγ0 M hM hRot m n s hs hϱ lamb θ hθ hlimb hlim hsθ ξ hξ Φ CΦ LΦ hΦb hΦl

end

end IntermittentField
