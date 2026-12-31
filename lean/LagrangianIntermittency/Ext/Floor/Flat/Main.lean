module

public import LagrangianIntermittency.Ext.Floor.BadScales.Main
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Exports.LagrangianP2Reg
import LagrangianIntermittency.Ext.Floor.Flat.Good
import LagrangianIntermittency.Ext.Floor.Flat.Measurable
import LagrangianIntermittency.Ext.Floor.Flat.Oscillation
import LagrangianIntermittency.Ext.Floor.Flat.Rates
import LagrangianIntermittency.Ext.Floor.Flat.Scales

/-! # Flat cells at a finite depth

Proposition 9.1 of `sections/06-floor.tex:106–111, 206–212`. The two inputs are the separating-layer
inequality and the bad-scale estimate instantiated at the shared witnesses returned by
`floor_badScales`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

/-- Proposition 9.1 from Lemmas 9.3 and 9.4 at the shared calibration. -/
theorem floor_flatCells_of_clauses {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγMax : γ ≤ 1 / 32)
    (M : ABKModel d) (hMγ : M.gamma = γ)
    {Cgood a₀ δ₀ b₀ C cBad c : ℝ} {ksep rstar Nstar : ℕ}
    (hCgood : 0 < Cgood) (ha₀ : 0 < a₀) (hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hb₀ : 0 < b₀) (hb : b₀ * ∑' l : ℕ, (3 : ℝ) ^ (-(l : ℝ) / 8) ≤ a₀ / 2)
    (hC : 1 ≤ C) (hc : 0 < c)
    (hksep : 4 ≤ ksep) (hgap : Real.sqrt d < ((3 : ℝ) ^ (ksep - 3) - 1) / 2)
    (hcBad : 2 * (ksep : ℝ) * c ≤ cBad) (hcsep : 4 * (ksep : ℝ) * c ≤ 1)
    (hrstar : 4 ≤ rstar) (hNstar : 6 ≤ Nstar)
    (hlayer : ∀ (x : Vec d) (k : ℤ) (r : ℕ) (hr : 4 ≤ r), ∀ m : ℤ, k ≤ m → ∀ ω : Cutoff.CutoffSample d,
      (∀ Γ : List (Fin d → ℤ), IsFloorCrossing r hr Γ → Γ.Nodup →
        (3 : ℝ) ^ r / 2 ≤ ({v | v ∈ Γ.tail ∧
          IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ (k - r) (x + latticePt (k - r - 2) v) ω}.ncard : ℝ)) →
    ∀ u : H1Function (cube x k), IsDivFormWeakSolutionOn (coeffField M.nu m ω.1) (cube x k) u 0 →
      (∃ K : ℝ, ∀ᵐ y ∂volume.restrict (cube x k), |u y| ≤ K) →
      essSup u.toFun (volume.restrict (cube x (k - 2))) -
          essInf u.toFun (volume.restrict (cube x (k - 2))) ≤
        (1 - Real.exp (-(C * ((3 : ℝ) ^ r) ^ (d - 1)))) *
          (essSup u.toFun (volume.restrict (cube x k)) - essInf u.toFun (volume.restrict (cube x k))))
    (hbad : ∀ k₀ : ℕ, 4 ≤ k₀ → Real.sqrt d < ((3 : ℝ) ^ (k₀ - 3) - 1) / 2 →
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
        μ EN + μ EX ≤ ENNReal.ofReal (2 * Real.exp (-(cBad * Mγ * L * I.card)))) :
    ∀ m n : ℤ, (Nstar : ℤ) ≤ m - n → ∀ y ∈ cellIndex d n (m - 2), ∀ r : ℕ, rstar ≤ r →
      let N : ℝ := ((m - n : ℤ) : ℝ)
      let L : ℝ := (3 : ℝ) ^ r
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let E : Set (ℤ → ShellField d) := {ω | ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ m *
            Real.exp (-(c * N * Real.exp (-(C * L ^ (d - 1)))))) <
          ⨆ (ξ : Vec d) (_ : Book.Ch02.vecNorm ξ = 1) (x ∈ closure (cube (latticePt n y) n))
            (x' ∈ closure (cube (latticePt n y) n)),
            ENNReal.ofReal (continuousSolution M m ξ ω x - continuousSolution M m ξ ω x')}
      MeasurableSet E ∧ M.P.toMeasure E ≤
        ENNReal.ofReal (2 * Real.exp (-(c * Mγ * L * N))) := by
  classical
  let := neZero_of_model M
  intro m n hdepth y hy r hr N L Mγ E
  let x := latticePt n y
  have hr' : 4 ≤ r := hrstar.trans hr
  have hdepth' : (6 : ℤ) ≤ m - n := by omega
  obtain ⟨I, hI, hIsep, hIcard⟩ := floorFlat_exists_scales m n hdepth' ksep hksep
  have hIcard' : N ≤ 2 * (ksep : ℝ) * I.card := hIcard
  let locGood : ℤ → (Fin d → ℤ) → (Cutoff.CutoffSample d) → Prop := fun k v ω ↦
    ω ∈ goodCubeEvent M Cgood (k - r) (x + latticePt (k - r - 2) v) δ₀ ∧
      ∀ l : ℕ, l ≤ r →
        floorCharge M (k - r) (k - r + l) (by omega)
          (x + latticePt (k - r - 2) v) ω.1 ≤
          b₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8)
  let badN : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
    {ω | ∃ Γ : List (Fin d → ℤ), IsFloorCrossing r hr' Γ ∧ Γ.Nodup ∧
      ({v | v ∈ Γ.tail ∧ locGood k v ω}.ncard : ℝ) < L / 2}
  let badX : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
    {ω | ENNReal.ofReal (a₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) / 2) <
      ∑' j : {j : ℤ // k < j},
        ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * floorCharge M j.1 j.1 le_rfl x ω.1)}
  let EN := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badN k}.ncard : ℝ)}
  let EX := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badX k}.ncard : ℝ)}
  let μ := (Cutoff.cutoffSampleLaw M).toMeasure
  have hprob : μ EN + μ EX ≤ ENNReal.ofReal (2 * Real.exp (-(cBad * Mγ * L * I.card))) :=
    (hbad ksep hksep hgap x r hr' I hIsep).2.2
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (floorFlat_measurable_sup M m (closure (cube x n)))
  refine ⟨hE, ?_⟩
  have hpre : Subtype.val ⁻¹' E ⊆ EN ∪ EX := by
    intro ω hω
    by_contra hn
    have hn' : ω ∉ EN ∧ ω ∉ EX := by simpa only [Set.mem_union, not_or] using hn
    obtain ⟨G, hGI, hG, hhalf⟩ := floorFlat_exists_good_scales I badN badX ω
      (lt_of_not_ge hn'.1) (lt_of_not_ge hn'.2)
    let t := Real.exp (-(C * L ^ (d - 1)))
    have ht : 0 ≤ t := (Real.exp_pos _).le
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (by dsimp only [L]; positivity) _)))
    have hcard : c * N ≤ G.card := by
      have h := mul_le_mul_of_nonneg_left hIcard' hc.le
      have h' := mul_le_mul_of_nonneg_right hcsep (Nat.cast_nonneg I.card : (0 : ℝ) ≤ I.card)
      linarith only [h, h', hhalf, show c * (2 * (ksep : ℝ) * I.card) =
        (4 * (ksep : ℝ) * c) * I.card / 2 by ring]
    have hsepG (k : ℤ) (hk : k ∈ G) (l : ℤ) (hl : l ∈ G) (hne : k ≠ l) :
        (2 : ℤ) ≤ |k - l| :=
      (show (2 : ℤ) ≤ ksep by omega).trans (hIsep k (hGI hk) l (hGI hl) hne)
    have hcross (k : ℤ) (hk : k ∈ G) (Γ : List (Fin d → ℤ))
        (hΓ : IsFloorCrossing r hr' Γ) (huniq : Γ.Nodup) :
        (3 : ℝ) ^ r / 2 ≤ ({v | v ∈ Γ.tail ∧
          IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ (k - r) (x + latticePt (k - r - 2) v) ω}.ncard : ℝ) := by
      have hN : L / 2 ≤ ({v | v ∈ Γ.tail ∧ locGood k v ω}.ncard : ℝ) := by
        by_contra! h
        exact (hG k hk).1 ⟨Γ, hΓ, huniq, h⟩
      refine hN.trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_))
      · rintro v ⟨hv, hGv, hlocal⟩
        refine ⟨hv, floorFlat_good_of_truncated hCgood ha₀ hδ₀ hb₀ hb M
          (by linarith only [hMγ, hγMax]) x k hΓ hv ω hGv ?_ ?_⟩
        · simpa only [hMγ] using hlocal
        · rw [hMγ]
          exact le_of_not_gt (hG k hk).2
      · exact Γ.tail.toFinset.finite_toSet.subset fun v hv ↦ List.mem_toFinset.mpr hv.1
    change ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ m * Real.exp (-(c * N * t))) <
      ⨆ (ξ : Vec d) (_ : Book.Ch02.vecNorm ξ = 1) (a ∈ closure (cube x n))
        (b ∈ closure (cube x n)), ENNReal.ofReal
          (continuousSolution M m ξ ω.1 a - continuousSolution M m ξ ω.1 b) at hω
    apply (not_lt_of_ge ?_) hω
    refine iSup_le fun ξ ↦ iSup_le fun hξ ↦ iSup_le fun a ↦ iSup_le fun ha ↦
      iSup_le fun b ↦ iSup_le fun hb' ↦ ?_
    have hosc := floorFlat_oscillation M m n (by omega) hy G (fun k hk ↦ hI k (hGI hk)) hsepG
      ω.1 ξ hξ (sub_nonneg.mpr ht1) (fun k hk ↦ hlayer x k r hr' m
        (by have := (hI k (hGI hk)).2; omega) ω (hcross k hk)) a ha b hb'
    apply ENNReal.ofReal_le_ofReal
    exact hosc.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (floorFlat_decay_le ht ht1 hcard) (by positivity))
  rw [← Cutoff.map_cutoffSampleLaw_val M, Measure.map_apply measurable_subtype_coe hE]
  refine (measure_mono hpre).trans ((measure_union_le EN EX).trans (hprob.trans ?_))
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hscale : c * N ≤ cBad * I.card := calc
    _ ≤ c * (2 * (ksep : ℝ) * I.card) := mul_le_mul_of_nonneg_left hIcard' hc.le
    _ = (2 * (ksep : ℝ) * c) * I.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcBad (Nat.cast_nonneg _)
  have hML : 0 ≤ Mγ * L := by dsimp only [Mγ, L]; positivity
  calc
    _ = (Mγ * L) * (c * N) := by ring
    _ ≤ (Mγ * L) * (cBad * I.card) := mul_le_mul_of_nonneg_left hscale hML
    _ = _ := by ring

end LagrangianIntermittency
