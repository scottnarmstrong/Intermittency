module

public import SpontaneousStochasticity.LocalBlock.GoodParentPairing
import SpontaneousStochasticity.LocalBlock.ChildWindows
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The constant-test estimate on the actual assigned child groups -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Interfaces.Dirmean Interfaces.Common Pairing
open Algsuperdiff.Section4.Support

/-- An interior parent has its entire child grid. The good-parent
estimate therefore applies to the actual assigned child integrals,
with the original matrix and lower-shell score observables. -/
theorem localBlock_assignedGoodPairing (d : ℕ) (hd : 2 ≤ d) (cstar Creg Cψ : ℝ)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C' A C D ε : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C' ∧ 0 < A ∧ 0 < C ∧ 0 < D ∧ 0 < ε ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ),
      let s := effectiveDiffusivity P hP m ν
      let β := Creg * Real.sqrt γ
      ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
        (h k k1 k2 : ℤ) (hk : 2 ≤ k) (hk1 : 3 ≤ k1) (hk2 : 3 ≤ k2)
        (hh : 4 * (k + k1 + k2) ≤ h) (δ : ℝ) (M N : ℕ) (a : Fin d → ℤ)
        (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
        (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1))
        (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ),
        let n1 := m + k + k1
        let n2 := n1 + k2
        let b := (3 : ℝ) ^ (m + k - 1)
        let L := (3 : ℝ) ^ (m + h)
        let z : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
        let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
        let S := localBlock_assignedChildren M b L a
        let Z := localBlock_groupCenters M b L a
        let t := (effectiveDiffusivity P hP (m + h) ν).1
        let K := pairingLocalCutoffField (m + h) 0 ω
        let J := (localBlock_childGood hP ν Creg δ 40 m k hk 0).indicator
          (localBlock_cellMatrix m k ν s Cψ ψ hψ)
        let X := localBlock_physicalMatrixAverage Z J ω
        let E₁ := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
        let E₂ := C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) *
          ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
              (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ)
        0 < β → β + γ ≤ 1 / 4 → 0 ≤ δ → δ ≤ 1 →
        (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
        3 / 5 * s.1 ≤ t → t ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s.1 →
        δ + (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ ε →
        a ∈ localBlock_parentGrid d N →
        Blocks.blockDerivativeSize (n2 + 3) z (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ →
        ω ∈ localBlock_parentGood hP ν Creg δ 40 m k hk n2 z Z →
        ∀ (u : LocalPairingSolution (m + h) β ν t K)
          (v : LocalPairingSolution (m + h) β ν t (pairingAdjoint K)),
        |(ν.1 / t) * (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n1))).toReal⁻¹ *
          ∑ l ∈ S, ∫ x in openCube (y l) ((3 : ℝ) ^ (m + k)),
            ψ (x - y l) * vecDot (u.1.1.grad x) (v.1.1.grad x)| ≤
        (5 / 3) * C' ^ 2 * (3 : ℝ) ^ d * matrixOperatorNorm X +
          D * (E₁ * E₂ + E₂ ^ 2) *
            localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k Z) ω := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨γ₀, C', A, C, D, ε, hγ₀, hγ₁, hC', hA, hC, hD, hε, HP⟩ :=
    localBlock_goodParentPairing d hd cstar Creg Cψ hcs hCψ hreg
  refine ⟨γ₀, C', A, C, D, ε, hγ₀, hγ₁, hC', hA, hC, hD, hε, ?_⟩
  intro γ hγ hsmall P hP ν m s β
  filter_upwards [HP hγ hsmall hP ν m] with ω ho
  intro hω h k k1 k2 hk hk1 hk2 hh δ M N a hM hN ψ hψ n1 n2 b L z y S Z t K J X E₁ E₂
    hβ hβγ hδ hδ₁ hscale ht₀ ht hsmallE ha hUpper hg u v
  have hb : 0 < b := by dsimp only [b]; positivity
  have hB : 0 < (3 : ℝ) ^ n1 := by positivity
  have hBr : b * (2 * (M : ℝ) + 1) = (3 : ℝ) ^ n1 := by
    rw [hM]
    dsimp only [b, n1]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hL : L = (2 * (N : ℝ) + 1) * (3 : ℝ) ^ n1 := by
    rw [hN]
    dsimp only [L, n1]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hsub := (localBlock_parentCube_subset_iff hB (a := a)).2 ha
  rw [← hL] at hsub
  have hz : z ∈ openCube 0 L := hsub (by
    rw [Classical.openCube_eq_supBall _ hB]
    exact Metric.mem_ball_self (by positivity))
  have hUV := localBlock_cellWindow_subset_topParent
    (m := m) (h := h) (k := k) (k1 := k1) (k2 := k2) (by omega) (by omega) hk2 hh hz
  have hS : S = localBlock_childIndices M a :=
    localBlock_assignedChildren_eq_of_subset hb a (by rw [hBr]; exact hsub)
  have hZ : Z = (localBlock_childIndices M a).image y := by unfold Z localBlock_groupCenters; rw [← hS]
  let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
  let w (b : Bool) : H1Function V := if b then v.1.1 else u.1.1
  let F (b : Bool) : Vec d → Vec d := if b then v.1.2 else u.1.2
  have hw (b : Bool) : IsLocalPairingSolution (m + h) β ν t
      (if b then pairingAdjoint K else K) (w b) (F b) := by
    cases b
    · exact u.2
    · exact v.2
  have hg' : ω ∈ localBlock_parentGood hP ν Creg δ 40 m k hk n2 z
      ((localBlock_childIndices M a).image y) := hZ ▸ hg
  have hm := ho hω h k k1 k2 hk hk1 hk2 hh δ M a hM ψ hψ hβ hβγ hδ hδ₁ hscale ht₀ ht hsmallE
    hUpper hg' hUV w F hw
  dsimp only [X]
  rw [hS, hZ]
  exact hm

end SpontaneousStochasticity.LocalBlock
