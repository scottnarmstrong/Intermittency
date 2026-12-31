module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Ext.Floor.BadScales.Defs
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
import LagrangianIntermittency.Ext.Floor.Layer.Separation
import LagrangianIntermittency.Ext.Floor.Flat.Main

/-! # *Lagrangian intermittency*, §9.4: the floor bounds

*Lagrangian intermittency*, `sections/06-floor.tex` (§9.4, “The exponents of the expectation”). The
four conjuncts of `floorBounds` are Lemma 9.2 (128–130), Lemma 9.3 (150–155), Lemma 9.4 (181–186)
and Proposition 9.1 (106–111), in proof order.
The good-cube calibration is shared throughout. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

/-- The estimates of §9.4 in one statement. The comparison and contraction use the same good cubes.
The bad-scale clause controls the truncated test and the long-shell remainder on the cutoff sample
law. The final clause gives the measurable flat-cell event and its probability bound. -/
theorem floorBounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cgood γLocal γ₂ a₀ δ₀ b₀ cnb C cBad c : ℝ, ∃ ksep rstar Nstar : ℕ,
    ∃ hCgood : 0 < Cgood, ∃ ha₀ : 0 < a₀,
    0 < γ₂ ∧ γ₂ ≤ γLocal ∧ γLocal ≤ 1 / 32 ∧
    ∃ hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4),
    0 < b₀ ∧ b₀ * ∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8) ≤ a₀ / 2 ∧
    0 < cnb ∧ cnb < 1 ∧ 1 ≤ C ∧ 0 < cBad ∧ 0 < c ∧
    4 ≤ ksep ∧ Real.sqrt d < ((3 : ℝ) ^ (ksep - 3) - 1) / 2 ∧
    2 * (ksep : ℝ) * c ≤ cBad ∧ 4 * (ksep : ℝ) * c ≤ 1 ∧
    4 ≤ rstar ∧ 6 ≤ Nstar ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γLocal →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    (∀ i m : ℤ, i ≤ m → ∀ (z : Vec d) (ω : Cutoff.CutoffSample d),
      IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ i z ω →
    ∀ u : H1Function (cube z i), IsDivFormWeakSolutionOn (coeffField M.nu m ω.1) (cube z i) u 0 →
      (∀ᵐ x ∂volume.restrict (cube z i), 0 ≤ u x) →
    ∀ t : ℝ, 0 < t → ∀ E : Set (Vec d), MeasurableSet E →
      E ⊆ {x | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 18} →
      volume {x : Vec d | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 18} ≤ 2 * volume E →
      (∀ᵐ x ∂volume.restrict E, t ≤ u x) →
      ∀ᵐ x ∂volume.restrict {x : Vec d | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 3}, cnb * t ≤ u x) ∧
    (∀ (x : Vec d) (k : ℤ) (r : ℕ) (hr : 4 ≤ r), ∀ m : ℤ, k ≤ m → ∀ ω : Cutoff.CutoffSample d,
      (∀ Γ : List (Fin d → ℤ), IsFloorCrossing r hr Γ → Γ.Nodup →
        (3 : ℝ) ^ r / 2 ≤ ({v | v ∈ Γ.tail ∧
          IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ (k - r) (x + latticePt (k - r - 2) v) ω}.ncard : ℝ)) →
    ∀ u : H1Function (cube x k), IsDivFormWeakSolutionOn (coeffField M.nu m ω.1) (cube x k) u 0 →
      (∃ K : ℝ, ∀ᵐ y ∂volume.restrict (cube x k), |u y| ≤ K) →
      essSup u.toFun (volume.restrict (cube x (k - 2))) -
          essInf u.toFun (volume.restrict (cube x (k - 2))) ≤
        (1 - Real.exp (-(C * ((3 : ℝ) ^ r) ^ (d - 1)))) *
          (essSup u.toFun (volume.restrict (cube x k)) - essInf u.toFun (volume.restrict (cube x k)))) ∧
    (γ ≤ γ₂ →
    (∀ k₀ : ℕ, 4 ≤ k₀ → Real.sqrt d < ((3 : ℝ) ^ (k₀ - 3) - 1) / 2 →
        ∀ (x : Vec d) (r : ℕ) (hr : 4 ≤ r),
    ∀ I : Finset ℤ, (∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → (k₀ : ℤ) ≤ |k - k'|) →
      let L : ℝ := (3 : ℝ) ^ r
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let locGood : ℤ → (Fin d → ℤ) → (Cutoff.CutoffSample d) → Prop := fun k v ω ↦
        ω ∈ goodCubeEvent M Cgood (k - r) (x + latticePt (k - r - 2) v) δ₀ ∧
          ∀ l : ℕ, l ≤ r →
            floorCharge M (k - r) (k - r + l) (by omega)
              (x + latticePt (k - r - 2) v) ω.1 ≤
              b₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8)
      let badN : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
        {ω | ∃ Γ : List (Fin d → ℤ), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
          ({v | v ∈ Γ.tail ∧ locGood k v ω}.ncard : ℝ) < L / 2}
      let badX : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
        {ω | ENNReal.ofReal (a₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) / 2) <
          ∑' j : {j : ℤ // k < j},
            ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * floorCharge M j.1 j.1 le_rfl x ω.1)}
      let EN := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badN k}.ncard : ℝ)}
      let EX := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badX k}.ncard : ℝ)}
      let μ := (Cutoff.cutoffSampleLaw M).toMeasure
      MeasurableSet EN ∧ MeasurableSet EX ∧
        μ EN + μ EX ≤ ENNReal.ofReal (2 * Real.exp (-(cBad * Mγ * L * I.card)))) ∧
    (∀ m n : ℤ, (Nstar : ℤ) ≤ m - n → ∀ y ∈ cellIndex d n (m - 2), ∀ r : ℕ, rstar ≤ r →
      let N : ℝ := ((m - n : ℤ) : ℝ)
      let L : ℝ := (3 : ℝ) ^ r
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let E : Set (ℤ → ShellField d) := {ω | ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ m *
            Real.exp (-(c * N * Real.exp (-(C * L ^ (d - 1)))))) <
          ⨆ (ξ : Vec d) (_ : Book.Ch02.vecNorm ξ = 1) (x ∈ closure (cube (latticePt n y) n))
            (x' ∈ closure (cube (latticePt n y) n)),
            ENNReal.ofReal (continuousSolution M m ξ ω x - continuousSolution M m ξ ω x')}
      MeasurableSet E ∧ M.P.toMeasure E ≤
        ENNReal.ofReal (2 * Real.exp (-(c * Mγ * L * N))))) := by
  obtain ⟨Cgood, hCgood, badScales⟩ := floor_badScales d hd cstar hcstar
  obtain ⟨γLocal, a₀, δ₀, cnb, C, ha₀, hγLocal, hγMax, hδ₀, hcnb, hcnb₁, hC, layer⟩ :=
    floor_separatingLayer d hd cstar hcstar Cgood hCgood
  let S := ∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8)
  let b₀ := a₀ / (2 * (1 + |S|))
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hb : b₀ * S ≤ a₀ / 2 := by
    dsimp only [b₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      a₀ * S ≤ a₀ * (1 + |S|) :=
        mul_le_mul_of_nonneg_left ((le_abs_self S).trans (by linarith)) ha₀.le
      _ = _ := by ring
  obtain ⟨γ₂, cBad, hγ₂, hγ₂Local, hcBad, bad⟩ :=
    badScales Cgood γLocal a₀ δ₀ b₀ le_rfl hγLocal hγMax ha₀ hδ₀ hb₀
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (2 * Real.sqrt d + 1) (by norm_num : (1 : ℝ) < 3)
  let ksep := q + 4
  have hksep : 4 ≤ ksep := by dsimp [ksep]; omega
  have hgap : Real.sqrt d < ((3 : ℝ) ^ (ksep - 3) - 1) / 2 := by
    have hq' : q ≤ ksep - 3 := by dsimp [ksep]; omega
    have h := hq.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hq')
    linarith
  have hkpos : (0 : ℝ) < ksep := by exact_mod_cast (show 0 < ksep by omega)
  let c := min (cBad / (2 * (ksep : ℝ))) (1 / (4 * (ksep : ℝ)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : 2 * (ksep : ℝ) * c ≤ cBad := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hc₂ : 4 * (ksep : ℝ) * c ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨Cgood, γLocal, γ₂, a₀, δ₀, b₀, cnb, C, cBad, c, ksep, 4, 6, hCgood, ha₀,
    hγ₂, hγ₂Local, hγMax, hδ₀, hb₀, hb, hcnb, hcnb₁, hC, hcBad, hc, hksep, hgap,
    hc₁, hc₂, le_rfl, le_rfl, ?_⟩
  intro γ hγ hγle M hM hrot
  obtain ⟨hnb, hlayer⟩ := layer γ hγ hγle M hM hrot
  refine ⟨hnb, hlayer, fun hγ₂le ↦ ?_⟩
  have hbad := bad γ hγ hγle M hM hrot hγ₂le
  exact ⟨hbad, floor_flatCells_of_clauses hγ (hγle.trans hγMax) M hM.1 hCgood ha₀ hδ₀
    hb₀ hb hC hc hksep hgap hc₁ hc₂ le_rfl le_rfl hlayer hbad⟩

end

end LagrangianIntermittency
