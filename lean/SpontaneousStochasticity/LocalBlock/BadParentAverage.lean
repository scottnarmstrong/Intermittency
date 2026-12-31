module

public import SpontaneousStochasticity.LocalBlock.BadParentMoment
public import SpontaneousStochasticity.LocalBlock.ReferenceGeometry
import SpontaneousStochasticity.LocalBlock.AverageBound
import SpontaneousStochasticity.LocalBlock.BudgetAlgebra
import SpontaneousStochasticity.LocalBlock.BlockParameters

/-! # The bad-parent contribution on the assigned interior grid -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Interfaces.Dirmean Pairing
open scoped ENNReal

/-- After translating the reference parent to the assigned groups,
the bad-parent norm is bounded by the exponential reference tail and
the common color-count error. -/
theorem localBlock_badParentAverage {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt γ < 1 / 2) (m h k k1 k2 : ℤ)
    (hk : dirichletCellMinScale d ≤ k) (hk₂ : 2 ≤ k) (hk1 : 3 ≤ k1) (hk2 : 3 ≤ k2)
    (hh : k + k1 + k2 + 4 ≤ h)
    (M N : ℕ) (hM : 2 * (M : ℝ) + 1 = (3 : ℝ) ^ (k1 + 1))
    (hN : 2 * (N : ℝ) + 1 = (3 : ℝ) ^ (h - k - k1))
    (E : Set (ShellSequence d)) (hE : MeasurableSet E)
    (Cb CB cB : ℝ) (hCb : 0 ≤ Cb) (hCB : 0 ≤ CB) :
    let b := (3 : ℝ) ^ (m + k - 1)
    let L := (3 : ℝ) ^ (m + h)
    let n1 := m + k + k1
    let n2 := n1 + k2
    let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
    let S := localBlock_parentGrid d N
    let Z (a : Fin d → ℤ) := localBlock_groupCenters M b L a
    let Z₀ := (localBlock_parentGrid d M).image (fun (l : Fin d → ℤ) => b • fun i => (l i : ℝ))
    let G (a : Fin d → ℤ) := localBlock_parentGood hP ν Creg δ 40 m k hk₂ n2 (z a) (Z a)
    let Y (a : Fin d → ℤ) := localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k (Z a))
    let G₀ := localBlock_parentGood hP ν Creg δ 40 m k hk₂ n2 0 Z₀
    P.toMeasure.real G₀ᶜ ≤ CB * Real.exp (-cB / Real.sqrt γ) →
    eLpNorm (E.indicator (fun ω => Cb * ((S.card : ℝ)⁻¹ *
      ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω))) 4 P.toMeasure ≤
      ENNReal.ofReal (Cb * (CB ^ (3 / 4 : ℝ) * Real.exp (-(cB * (3 / 4)) / Real.sqrt γ) +
        3 * (3 : ℝ) ^ (k + k1 + k2 + 4 - h))) * localPairingFourthMoment hP Creg m ν := by
  classical
  intro b L n1 n2 z S Z Z₀ G Y G₀ htail
  let J := (3 : ℕ) ^ (h - k - k1 - k2 - 4).toNat
  obtain ⟨hColor, hNJ⟩ := localBlock_parentColor_rate d hd k k1 k2 h (by omega) hh
  obtain ⟨href, _, _, hZwindow, hYwindow⟩ :=
    localBlock_referenceGeometry (d := d) m h k k1 k2 (by omega) (by omega) hk2 M N hM hN
  let g (ω : ShellSequence d) := (S.card : ℝ)⁻¹ * ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω
  let f (ω : ShellSequence d) :=
    (∑ a ∈ S, (localBlock_parentGood hP ν Creg δ 40 m k hk₂ n2 (z a) (Z₀.image (· + z a)))ᶜ.indicator
      (localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k (Z₀.image (· + z a)))) ω)
      / (S.card : ℝ)
  have he : f = g := by
    funext ω
    dsimp only [f, g]
    rw [div_eq_mul_inv, mul_comm _ ((S.card : ℝ)⁻¹)]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [← (href a ha).2]
  have h := localBlock_badParentMoment hd hP ν Creg δ hC hβ m k k1 k2 hk hk₂
    (by omega) (by omega) N J (hNJ N hN) Z₀ hZwindow hYwindow E hE
  let ρ := localPairingFourthMoment hP Creg m ν
  change eLpNorm (E.indicator f) 4 P.toMeasure ≤
    ENNReal.ofReal ((P.toMeasure.real G₀ᶜ) ^ (3 / 4 : ℝ) +
      3 * ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) * ρ at h
  rw [he] at h
  have hlo := localBlock_lowerTail_power γ (P.toMeasure.real G₀ᶜ) CB cB (3 / 4)
    hCB measureReal_nonneg (by norm_num) htail
  have hj := h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (add_le_add hlo (mul_le_mul_of_nonneg_left hColor (by norm_num)))) _)
  have heq : E.indicator (fun ω => Cb * g ω) = Cb • E.indicator g := by
    funext ω
    by_cases hw : ω ∈ E <;> simp [hw]
  change eLpNorm (E.indicator (fun ω => Cb * g ω)) 4 P.toMeasure ≤ _
  rw [heq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hCb]
  refine (mul_le_mul_right hj _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hCb]

end SpontaneousStochasticity.LocalBlock
