module

public import SpontaneousStochasticity.LocalBlock.ParentGood
public import SpontaneousStochasticity.LocalBlock.GroupNeighbors
import SpontaneousStochasticity.LocalBlock.ParentCovariance
import SpontaneousStochasticity.LocalBlock.BadAverage
import SpontaneousStochasticity.LocalBlock.ColorAverage
import SpontaneousStochasticity.LocalBlock.ColorCard
import SpontaneousStochasticity.LocalBlock.TriadicColors
import SpontaneousStochasticity.Pairing.Moments

/-! # The bad-parent fourth moment after recombining the colors -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Interfaces.Dirmean Pairing
open scoped ENNReal

/-- The bad-parent score average is controlled by the parent failure
probability and the reciprocal square root of the common color size.
The upper event can be inserted without affecting this lower-shell bound. -/
theorem localBlock_badParentMoment {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt γ < 1 / 2) (m k k1 k2 : ℤ)
    (hk : dirichletCellMinScale d ≤ k) (hk₂ : 2 ≤ k) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (N J : ℕ) (hNJ : 2 * (N : ℤ) + 1 = ((3 : ℤ) ^ (k2 + 4).toNat) * (J : ℤ))
    (Z : Finset (Vec d))
    (hZ : ∀ y ∈ Z, openCube y ((3 : ℝ) ^ (m + k + 2)) ⊆
      openCube 0 ((3 : ℝ) ^ (m + k + k1 + k2 + 3)))
    (hW : ∀ y ∈ localBlock_groupNeighbors m k Z, openCube y ((3 : ℝ) ^ (m + 1)) ⊆
      openCube 0 ((3 : ℝ) ^ (m + k + k1 + k2 + 3))) :
    let n1 := m + k + k1
    let n2 := n1 + k2
    let z (a : Fin d → ℤ) : Vec d := (3 : ℝ) ^ n1 • fun i => (a i : ℝ)
    let G (a : Fin d → ℤ) := localBlock_parentGood hP ν Creg δ 40 m k hk₂ n2 (z a) (Z.image (· + z a))
    let Y (a : Fin d → ℤ) := localBlock_scoreAverage hP Creg m ν
      (localBlock_groupNeighbors m k (Z.image (· + z a)))
    let G₀ := localBlock_parentGood hP ν Creg δ 40 m k hk₂ n2 0 Z
    let S := localBlock_parentGrid d N
    ∀ E : Set (ShellSequence d), MeasurableSet E →
      eLpNorm (E.indicator (fun ω => (∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω) / (S.card : ℝ)))
        4 P.toMeasure ≤
        ENNReal.ofReal ((P.toMeasure.real G₀ᶜ) ^ (3 / 4 : ℝ) +
          3 * ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) * localPairingFourthMoment hP Creg m ν := by
  classical
  intro n1 n2 z G Y G₀ S E hEm
  let W := openCube (0 : Vec d) ((3 : ℝ) ^ (n2 + 3))
  let Y₀ := localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k Z)
  let T (a : Fin d → ℤ) := ShellField.translateSequence (z a)
  have hβ₀ : 0 ≤ Creg * Real.sqrt γ := mul_nonneg hC (Real.sqrt_nonneg _)
  have hG₀ := localBlock_parentGood_measurable hP ν Creg δ 40 hC (hβ.trans (by norm_num))
    m k hk₂ n2 0 Z hZ
  have hY₀ := localBlock_scoreAverage_measurable hP Creg hβ₀ hβ m ν
    (localBlock_groupNeighbors m k Z) W hW
  let ρ := localPairingFourthMoment hP Creg m ν
  have hρ : ρ < ⊤ := localPairingFourthMoment_lt_top hP Creg hβ₀ hβ m ν
  have hYnorm : eLpNorm Y₀ 4 P.toMeasure ≤ ρ :=
    localBlock_scoreAverage_eLpNorm hP Creg hβ₀ hβ m ν _
  have hY4 : MemLp Y₀ 4 P.toMeasure :=
    hYnorm.trans_lt hρ
  have hshift (a : Fin d → ℤ) : ∃ l : Fin d → ℤ, z a =
      (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ) := by
    refine ⟨fun i => (3 : ℤ) ^ (k + k1 + 1).toNat * a i, ?_⟩
    funext i
    change (3 : ℝ) ^ n1 * (a i : ℝ) =
      (3 : ℝ) ^ (m - 1) * (((3 : ℤ) ^ (k + k1 + 1).toNat * a i : ℤ) : ℝ)
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ k + k1 + 1), ← mul_assoc,
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 2
    dsimp only [n1]
    omega
  have hG (a : Fin d → ℤ) : G a = T a ⁻¹' G₀ := by
    obtain ⟨l, hl⟩ := hshift a
    unfold G T
    rw [hl]
    simpa only [zero_add] using localBlock_parentGood_translate hP ν Creg δ 40 hC
      m k hk₂ n2 0 l Z
  have hY (a : Fin d → ℤ) : Y a = Y₀ ∘ T a := by
    obtain ⟨l, hl⟩ := hshift a
    unfold Y T
    rw [hl, localBlock_groupNeighbors_translate]
    exact localBlock_scoreAverage_translate hP Creg m ν _ _
  let f (a : Fin d → ℤ) := (G a)ᶜ.indicator (Y a)
  let q := (3 : ℤ) ^ (k2 + 4).toNat
  let color (a : Fin d → ℤ) (i : Fin d) := a i % q
  let B := (P.toMeasure.real G₀ᶜ) ^ (3 / 4 : ℝ) +
    3 * ((J ^ d : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hE : eLpNorm (E.indicator (fun ω => (∑ a ∈ S, f a ω) / (S.card : ℝ))) 4 P.toMeasure ≤
      eLpNorm (fun ω => (∑ a ∈ S, f a ω) / (S.card : ℝ)) 4 P.toMeasure :=
    eLpNorm_indicator_le _ hEm
  refine hE.trans (localBlock_colorAverage_eLpNorm P.toMeasure S color f (ENNReal.ofReal B * ρ) ?_)
  intro r hr
  let U := S.filter fun a => color a = r
  obtain ⟨a₀, ha₀, hr₀⟩ := Finset.mem_image.1 hr
  have hru (i : Fin d) : r i % q = r i := by
    rw [← hr₀]
    exact Int.emod_emod _ _
  have hcard : U.card = J ^ d := by
    have hh : U = S.filter (fun a => ∀ i, a i % q = r i) :=
      Finset.filter_congr (fun _ _ => ⟨fun h i => congrFun h i, funext⟩)
    rw [hh]
    exact localBlock_card_color hq hNJ r hru
  let i₀ : U := ⟨a₀, Finset.mem_filter.2 ⟨ha₀, hr₀⟩⟩
  have hsep : Pairwise fun a b : U =>
      ∀ ⦃x y⦄, x ∈ openCube (z a.1) ((3 : ℝ) ^ (n2 + 3)) →
        y ∈ openCube (z b.1) ((3 : ℝ) ^ (n2 + 3)) →
        Real.sqrt (d : ℝ) * (3 : ℝ) ^ m ≤ vecNorm (x - y) := by
    intro a b hab x y hx hy
    exact localBlock_parentColors_separated hd m k k1 k2 hk hk1 hk2
      (fun h => hab (Subtype.ext h))
      (fun i => congrFun ((Finset.mem_filter.1 a.2).2.trans (Finset.mem_filter.1 b.2).2.symm) i)
      x hx y hy
  have hh := localBlock_badTranslatedAverage_le hP i₀ m (by positivity)
    (fun a : U => z a.1) hsep Y₀ G₀ hY₀ hG₀ hY4
  let g (ω : ShellSequence d) := (∑ a ∈ U, f a ω) / (U.card : ℝ)
  have hGM : MeasurableSet G₀ := Shell.restrictionSigma_le_ambient _ _ _ hG₀
  have hg : MemLp g 4 P.toMeasure := by
    have hh (a : Fin d → ℤ) : MemLp (f a) 4 P.toMeasure := by
      change MemLp ((G a)ᶜ.indicator (Y a)) 4 P.toMeasure
      rw [hY, hG]
      have hT := Shell.measurePreserving_translate hP (z a)
      exact (hY4.comp_measurePreserving hT).indicator (hT.measurable hGM).compl
    have hsum := memLp_finsetSum (s := U) (f := f) fun a _ => hh a
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun ω => ?_)
      (hsum.const_mul (U.card : ℝ)⁻¹)
    simp only [g, div_eq_mul_inv]
    ring
  have hgc : lpNorm g 4 P.toMeasure ≤ B * lpNorm Y₀ 4 P.toMeasure := by
    have he (ω : ShellSequence d) :
      (∑ a : U, (T a.1 ⁻¹' G₀)ᶜ.indicator (Y₀ ∘ T a.1) ω) = ∑ a ∈ U, f a ω := by
      rw [Finset.sum_coe_sort U (fun a => (T a ⁻¹' G₀)ᶜ.indicator (Y₀ ∘ T a) ω)]
      exact Finset.sum_congr rfl fun a _ => by simp only [f, hG, hY]
    change lpNorm (fun ω => (∑ a : U, (T a.1 ⁻¹' G₀)ᶜ.indicator (Y₀ ∘ T a.1) ω) / _) _ _ ≤ _ at hh
    simpa only [he, Fintype.card_coe, hcard, B, g] using hh
  change eLpNorm g 4 P.toMeasure ≤ _
  rw [← ofReal_lpNorm hg]
  refine (ENNReal.ofReal_le_ofReal hgc).trans ?_
  rw [ENNReal.ofReal_mul (by dsimp only [B]; positivity), ofReal_lpNorm hY4]
  exact mul_le_mul_right hYnorm _

end SpontaneousStochasticity.LocalBlock
