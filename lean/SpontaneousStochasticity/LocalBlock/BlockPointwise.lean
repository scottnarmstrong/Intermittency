module

public import SpontaneousStochasticity.LocalBlock.AssignedGoodPairing
import SpontaneousStochasticity.LocalBlock.ReferenceGeometry
public import SpontaneousStochasticity.LocalBlock.GroupTopTest
import SpontaneousStochasticity.LocalBlock.ParentPairingPartition
import SpontaneousStochasticity.LocalBlock.WitnessGroupBudget
import SpontaneousStochasticity.LocalBlock.WitnessSupremum
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Dirmean.LocalPairing

/-! # The common-event localization of the top score -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Interfaces.Dirmean Interfaces.Common Pairing PairingScaling
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- On the regular carrier and the good upper event, the top score is
bounded by the exterior, bad-parent, remainder and matrix contributions.
All four observables use the original full-carrier lower-shell data. -/
theorem localBlock_blockPointwise (d : ℕ) (hd : 2 ≤ d) (cstar Creg Cψ : ℝ)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ C' A C D Cb ε : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C' ∧ 0 < A ∧
      0 < C ∧ 0 < D ∧ 0 < Cb ∧ 0 < ε ∧
    ∀ {γ : ℝ} (_hγ : 0 < γ), γ ≤ γ₀ →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ),
      let s := effectiveDiffusivity P hP m ν
      let β := Creg * Real.sqrt γ
      ∀ᵐ ω ∂P.toMeasure, ∀ (hω : ω ∈ OmegaReg d γ)
        (h k k1 k2 : ℤ) (hk : 2 ≤ k) (hk1 : 3 ≤ k1) (hk2 : 3 ≤ k2)
        (hh : 4 * (k + k1 + k2) ≤ h) (δ : ℝ) (M N : ℕ)
        (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
        (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1))
        (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ),
        let n1 := m + k + k1
        let n2 := n1 + k2
        let b := (3 : ℝ) ^ (m + k - 1)
        let L := (3 : ℝ) ^ (m + h)
        let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
        let T := localBlock_assignedGroups d M N b L
        let S := localBlock_parentGrid d N
        let Z (a : Fin d → ℤ) := localBlock_groupCenters M b L a
        let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
        let t := (effectiveDiffusivity P hP (m + h) ν).1
        let G (a : Fin d → ℤ) := localBlock_parentGood hP ν Creg δ 40 m k hk n2 (z a) (Z a)
        let Y (a : Fin d → ℤ) := localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k (Z a))
        let J := (localBlock_childGood hP ν Creg δ 40 m k hk 0).indicator
          (localBlock_cellMatrix m k ν s Cψ ψ hψ)
        let X (a : Fin d → ℤ) := localBlock_physicalMatrixAverage (Z a) J
        let E₁ := A * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ))
        let E₂ := C * (3 : ℝ) ^ ((d : ℝ) / 2 * (k : ℝ)) *
          ((3 : ℝ) ^ (-k2) + (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((k1 + k2 : ℤ) : ℝ)) *
            (δ + (3 : ℝ) ^ (-(h : ℝ) / 2)) + δ)
        0 < β → β + γ ≤ 1 / 4 → 0 ≤ δ → δ ≤ 1 →
        (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
        3 / 5 * s.1 ≤ t → t ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * s.1 →
        δ + (3 : ℝ) ^ (-(h : ℝ) / 2) ≤ ε →
        (∀ a ∈ S, Blocks.blockDerivativeSize (n2 + 3) (z a)
          (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ) →
        (∀ a, openCube a ((3 : ℝ) ^ (m + 1)) ⊆ V →
          Blocks.blockDerivativeSize (m + 1) a (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ 2) →
        (localPairingRandomScore hP Creg (m + h) ν 0 ω).toReal ≤
          Cb * ((S.card : ℝ)⁻¹ * ∑ a ∈ T \ S, Y a ω) +
          Cb * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω) +
          ((5 / 3) * C' ^ 2 * (3 : ℝ) ^ d) *
            ((S.card : ℝ)⁻¹ * ∑ a ∈ S, matrixOperatorNorm (X a ω)) +
          (Cb * (3 : ℝ) ^ (n1 - m - h) + D * (E₁ * E₂ + E₂ ^ 2)) *
            ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Y a ω) := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨γ₀, C', A, C, D, ε, hγ₀, hγ₁, hC', hA, hC, hD, hε, HP⟩ :=
    localBlock_assignedGoodPairing d hd cstar Creg Cψ hcs hCψ hreg
  obtain ⟨Cb, hCb, HB⟩ := localBlock_groupTopTest d hd Cψ hCψ
  refine ⟨γ₀, C', A, C, D, Cb, ε, hγ₀, hγ₁, hC', hA, hC, hD, hCb, hε, ?_⟩
  intro γ hγ hsmall P hP ν m s β
  filter_upwards [HP hγ hsmall hP ν m] with ω ho
  intro hω h k k1 k2 hk hk1 hk2 hh δ M N hM hN ψ hψ n1 n2 b L z T S Z V t G Y J X E₁ E₂
    hβ hβγ hδ hδ₁ hscale ht₀ ht hsmallE hUpper hwin
  let Ω : OmegaReg d γ := ⟨ω, hω⟩
  let K := pairingLocalCutoffField (m + h) 0 ω
  let W := openCube (0 : Vec d) ((3 : ℝ) ^ n1)
  let Qt := openCube (0 : Vec d) L
  let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
  let Q (l : Fin d → ℤ) := openCube (y l) ((3 : ℝ) ^ (m + k))
  let C₁ := (5 / 3) * C' ^ 2 * (3 : ℝ) ^ d
  let C₂ := Cb * (3 : ℝ) ^ (n1 - m - h) + D * (E₁ * E₂ + E₂ ^ 2)
  let H := Cb * ((S.card : ℝ)⁻¹ * ∑ a ∈ T \ S, Y a ω) +
    Cb * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω) +
    C₁ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, matrixOperatorNorm (X a ω)) +
    C₂ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Y a ω)
  have hβ₁ : β ≤ 1 / 4 := (le_add_of_nonneg_right hγ.le).trans hβγ
  have hY (a : Fin d → ℤ) : 0 ≤ Y a ω := by
    unfold Y localBlock_scoreAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂, E₁, E₂]; positivity
  have hmat (a : Fin d → ℤ) : 0 ≤ matrixOperatorNorm (X a ω) :=
    matrixOperatorNorm_nonneg (X a ω)
  have hH : 0 ≤ H :=
    localBlock_groupBudget_nonneg T S ω (fun a => matrixOperatorNorm (X a ω))
      Y G Cb C₁ C₂ hCb.le hC₁ hC₂ hY hmat
  obtain ⟨href, _, _, _, _⟩ :=
    localBlock_referenceGeometry (d := d) m h k k1 k2 (by omega) (by omega) hk2 M N hM hN
  change (localPairingScore (m + h) β ν t 0 K).toReal ≤ H
  have htpos : 0 < t := (effectiveDiffusivity P hP (m + h) ν).2
  apply localBlock_witnessSupremum_le (m + h) β ν t ν.2.le htpos 0 K H hH
  as_aux_lemma =>
    intro φ u v
    let I (a : Fin d → ℤ) (g : Vec d → ℝ) := (ν.1 / t) * (volume W).toReal⁻¹ *
      ∑ l ∈ localBlock_assignedChildren M b L a, ∫ x in Q l,
        (ψ (x - y l) * g x) * vecDot (u.1.1.grad x) (v.1.1.grad x)
    have hpart : S ⊆ T ∧
        (ν.1 / t) * volumeAverage Qt (fun x => φ.1 x * vecDot (u.1.1.grad x) (v.1.1.grad x)) =
          (S.card : ℝ)⁻¹ * ∑ a ∈ T, I a φ.1 :=
      localBlock_parentPairingPartition m k k1 h M N (by omega) hM hN
        Cψ ψ hψ φ (ν.1 / t) u.1.1 v.1.1
    have hB (a : Fin d → ℤ) : |I a φ.1| ≤ Cb * Y a ω ∧
        (z a ∈ Qt → |I a φ.1 - φ.1 (z a) * I a (fun _ => 1)| ≤
          Cb * (3 : ℝ) ^ (n1 - m - h) * Y a ω) :=
      HB hP hγ ν Ω Creg m h k k1 k2 hk hk1 hk2 hh M a hM ψ hψ
        hβ.le hβ₁ (hβγ.trans (by norm_num)) hscale ht₀ ht hwin u.1.1 v.1.1 u.1.2 v.1.2 u.2 v.2 φ.1 φ.2
    have hG (a : Fin d → ℤ) (ha : a ∈ S) (hg : ω ∈ G a) :
        |I a φ.1| ≤ C₁ * matrixOperatorNorm (X a ω) + C₂ * Y a ω := by
      have hm := ho hω h k k1 k2 hk hk1 hk2 hh δ M N a hM hN ψ hψ hβ hβγ hδ hδ₁ hscale ht₀ ht
        hsmallE ha (hUpper a ha) hg u v
      have hmid : |I a (fun _ => 1)| ≤ C₁ * matrixOperatorNorm (X a ω) +
          D * (E₁ * E₂ + E₂ ^ 2) * Y a ω := by
        simpa only [I, mul_one] using hm
      have hφz : |φ.1 (z a)| ≤ 1 := by
        have hh := (le_iSup (fun x => ENNReal.ofReal |φ.1 x|) (z a)).trans
          ((le_add_right le_rfl).trans φ.2.2.2.2)
        exact ENNReal.ofReal_le_one.mp hh
      exact localBlock_freezeWitness_le _ _ _ _ _ _ _ hφz ((hB a).2 (href a ha).1) hmid
    refine (congrArg abs hpart.2).le.trans ?_
    have hcrude (a : Fin d → ℤ) (_ha : a ∈ T) : |I a φ.1| ≤ Cb * Y a ω := (hB a).1
    have hsum := localBlock_witnessGroupBudget (ι := Fin d → ℤ) (Ω := ShellSequence d) T S hpart.1 ω
      (fun a => I a φ.1) (fun a => matrixOperatorNorm (X a ω)) Y G Cb C₁ C₂ hC₁ hC₂ hY hmat hcrude hG
    exact hsum

end SpontaneousStochasticity.LocalBlock
