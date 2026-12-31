module

import LagrangianIntermittency.Provider.tendsto_increments_tree
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
public import MatrixChaos.Frozen.Defs.brownianSL
public import LagrangianIntermittency.Frozen.Defs.gaussAbsMoment
public import LagrangianIntermittency.Frozen.Defs.lagExpect

/-! # `tendsto_increments_tree`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:424-446`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

open scoped Classical in
/-- Theorem 3.21 (`01-statements.tex:424–446`), increments at several times. `r ≥ 2`, `0 < α₋ ≤ α₊`; for each
term scales `n < s_l < m − 2` and multipliers `α_l ∈ [α₋, α₊]` (`l = 1, …, r−1`, here `Fin (r−1)`) with
`s_l − n → ∞`, `m − s_l → ∞`, `H_m(s_l) → θ_l ∈ [0, λ]` (`e.L.lags`). `t_1 = 0`,
`t_{j+1} = t_j + τ_n + α_jτ_{s_j}`; `Δ_j = 3^{−n}(u(X_{(t_j+τ_n)∧T}) − u(X_{t_j∧T}))` (`e.L.increments`,
`T = T(□_m)`; `Δ°_j` with `T(□_{m−2})`); `𝔹_j` the cell matrix of the cell of `𝒞_n(□_{m−2})` containing
`X_{t_j}`, `0` if there is none. `λ_jj = λ`, `λ_ij = min_{i≤l<j} θ_l`; the tree data are valid (first clause).
For every tree `𝒯` with these heights and every edge family, with `F_j = F^𝒯(v_j)` and `Z_1, …, Z_r`
independent standard Gaussians independent of `(F_j)`: (a) `(𝔹_j, Δ_j)_j → (F_j, √2|F_jξ|Z_j)_j` in law; (b)
the same with `Δ°_j`, `e.L.mixed` for all real `p_j > 0`, `𝔼|Δ°_j|^{p_j} → 𝔤_{p_j}e^{A_d(p_j)λ}`, and for
`r = 2` `e.L.two` (`b = 1/(d+2)`). -/
theorem tendsto_increments_tree (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
    (r : ℕ) (hr : 2 ≤ r) (αm αp : ℝ) (hα : 0 < αm ∧ αm ≤ αp)
    (s : ℕ → Fin (r - 1) → ℤ) (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    (α : ℕ → Fin (r - 1) → ℝ) (hαN : ∀ N l, α N l ∈ Set.Icc αm αp)
    (hsn : ∀ l, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (θ : Fin (r - 1) → ℝ) (hθ : ∀ l, θ l ∈ Set.Icc 0 lam)
    (hθlim : ∀ l, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l))) :
    haveI : NeZero d := ⟨by omega⟩
    let lamT : Fin r → Fin r → ℝ := fun i j ↦
      if i = j then lam
      else ⨅ l : {l : Fin (r - 1) // min i.val j.val ≤ l.val ∧ l.val < max i.val j.val}, θ l
    let E : ℕ → ((ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞) → ℝ≥0∞ := fun N G ↦
      lagExpect (M N) hd (hγ N) (m N) G
    let τ : ℕ → ℝ := fun N ↦ diffusiveTime (M N) (n N)
    let u : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ↦ continuousSolution (M N) (m N) ξ
    let tj : ℕ → Fin r → ℝ := fun N j ↦
      (j : ℝ) * τ N + ∑ l : Fin (r - 1),
        if l.val < j.val then α N l * diffusiveTime (M N) (s N l) else 0
    let Bj : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun N ω x ↦
      if x ∈ cube (latticePt (n N) (cellOf (n N) x)) (n N) ∧
          cellOf (n N) x ∈ cellIndex d (n N) (m N - 2)
      then cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) (cellOf (n N) x)) (n N)) ω
      else 0
    let Δ : ℕ → ℤ → (ℤ → ShellField d) → ContinuousPath (Vec d) → Fin r → ℝ := fun N k ω w j ↦
      (3 : ℝ) ^ (-n N) * (pathIncrement (cube 0 k) (u N ω) (tj N j + τ N).toNNReal w -
        pathIncrement (cube 0 k) (u N ω) (tj N j).toNNReal w)
    let gp : ℝ → ℝ := fun p ↦ gaussAbsMoment p * Real.exp (growthExponent d p * lam)
    MatrixChaos.IsTreeData (fun _ ↦ lam) lamT ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lam) → T.branchHeight = lamT →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      let Fj : Ω₁ → Fin r → Mat d := fun ω₁ j ↦ T.edgeProduct (fun e ↦ Ξ e ω₁) (T.mark j)
      let lim : ((Fin r → Mat d × ℝ) →ᵇ ℝ≥0) → ℝ≥0∞ := fun f ↦
        ∫⁻ ω₁, ∫⁻ z, f (fun j ↦ (Fj ω₁ j,
            Real.sqrt 2 * Book.Ch02.vecNorm (matVecMul (Fj ω₁ j) ξ) * z j))
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) ∂P₁
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ f : (Fin r → Mat d × ℝ) →ᵇ ℝ≥0,
        Tendsto (fun N ↦ E N fun ω w ↦
            f fun j ↦ (Bj N ω (w (tj N j).toNNReal), Δ N (m N - 2) ω w j)) atTop (𝓝 (lim f))) ∧
      (∀ p : Fin r → ℝ, (∀ j, 0 < p j) →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (∏ j, |Δ N (m N - 2) ω w j| ^ p j)) atTop
          (𝓝 (ENNReal.ofReal ((∏ j, gp (p j)) *
            Real.exp (1 / ((d : ℝ) + 2) *
              ∑ i : Fin r, ∑ j : Fin r, if i < j then p i * p j * lamT i j else 0))))) ∧
      (∀ j : Fin r, ∀ p : ℝ, 0 < p →
        Tendsto (fun N ↦ E N fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j| ^ p)) atTop
          (𝓝 (ENNReal.ofReal (gp p)))) ∧
      ∀ hr2 : r = 2, ∀ p q : ℝ, 0 < p → 0 < q →
        let j₁ : Fin r := ⟨0, by omega⟩
        let j₂ : Fin r := ⟨1, by omega⟩
        Tendsto (fun N ↦
            E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p * |Δ N (m N - 2) ω w j₂| ^ q)) /
              (E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₁| ^ p)) *
                E N (fun ω w ↦ ENNReal.ofReal (|Δ N (m N - 2) ω w j₂| ^ q)))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (p * q * θ ⟨0, by omega⟩ / ((d : ℝ) + 2))))) :=
  by exact LagrangianIntermittency.Provider.tendsto_increments_tree d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hmn hϱ lam hlam hlim ξ hξ r hr αm αp hα s hs α hαN hsn hms θ hθ hθlim

end

end LagrangianIntermittency
