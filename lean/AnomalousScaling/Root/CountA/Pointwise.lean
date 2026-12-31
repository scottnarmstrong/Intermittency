module

public import AnomalousScaling.Root.CountA.BandMaximum
public import AnomalousScaling.Root.CountA.ShellColumn
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Disorder.Cstar
import AnomalousScaling.Root.CountA.Assembly
import AnomalousScaling.Root.CountA.ExceptionScales
import AnomalousScaling.Root.CountA.Rows
import Mathlib.Tactic.Linarith

/-!
# Pointwise heredity of the count

The assembly in `sections/07-root.tex:397–405` charges a band row
and a lower row to the same budget of exceptional distances.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The budget for either set of exceptional scales. -/
@[expose] noncomputable def countA_exceptionBudget (t m : ℝ) : ℝ :=
  ((1 / 128 : ℝ) * Real.log 3)⁻¹ * (if t < m then Real.log (1 + m / t) else 0)

theorem countA_exceptionBudget_nonneg {t m : ℝ} (ht : 0 < t) :
    0 ≤ countA_exceptionBudget t m := by
  unfold countA_exceptionBudget
  refine mul_nonneg (by positivity) ?_
  split_ifs with h
  · exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (ht.trans h).le ht.le))
  · exact le_rfl

/-- The count inequality before estimating the exponential moment of the
outside contribution. The two outside counts are finite almost surely by
the preliminary count lemma. -/
theorem exists_countA_pointwise (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ D Cfar cε γ₀ : ℝ, 0 < D ∧ 1 ≤ Cfar ∧ 0 < cε ∧ cε ≤ 1 ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ → M.gamma ≤ 1 / 256 →
      ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ 1 / 4 → ∀ {h : ℕ}, 8 ≤ h →
      ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ {V₀ V₁ : Window d}, V₀.rot = V₁.rot → V₀.scale ∈ T → V₁.scale ∈ T →
      (h : ℤ) ≤ V₀.scale - V₁.scale → ∀ {c₀ : ℤ}, V₀.scale ≤ c₀ →
      V₁.nbhd (rhoC d + 3) ⊆ V₀.nbhd (rhoC d + 1) →
      (3 : ℝ) ^ (M.gamma * ((V₀.scale : ℝ) - V₁.scale)) ≤ 2 →
      let σ := fun k ↦ (Annealed.sigmaBar M k : ℝ)
      let t := cε * ε₀
      (∀ i ∈ Finset.Icc (V₁.scale + 2) V₀.scale, |σ i / σ V₁.scale - 1| ≤ t) →
      ∀ {δ : ℝ}, 0 ≤ δ → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      let m := D * countA_shellColumn M.gamma V₀ V₁.scale c₀ ω
      let F := badScaleCount M.nu σ T (V₀.rot : Mat d) ω V₁.scale c₀
        (matVecMul (V₀.rot : Mat d) ⁻¹' V₀.nbhd (rhoC d) \
          matVecMul (V₁.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d)) δ (countThreshold ε₀ h T V₀.scale)
      let B := countA_bandMaximum M.nu σ T V₀ V₁ c₀ (ε₀ / (2 * Cfar)) ω
      let g := ((V₀.scale - V₁.scale : ℤ) : ℝ)
      let inner := if ENNReal.ofReal t < canonicalError M.nu M.gamma σ V₁ V₀.scale .plus (1 / 32) 0 ω
        then g else 0
      let O := 1 + F.toReal + B.toReal + 2 * countA_exceptionBudget t m
      F ≠ ∞ → B ≠ ∞ →
      windowCount M.nu σ δ ε₀ h T V₀ c₀ ω ≤
        ENNReal.ofReal (O + inner) +
          (windowCount M.nu σ δ ε₀ h T V₁ V₀.scale ω - ENNReal.ofReal (δ * g)) := by
  classical
  obtain ⟨D, Cfar, cε, γ₀, hD, hCfar, hcε, hcε', hγ₀, hrows⟩ :=
    exists_countA_row_alternatives d hd hc
  refine ⟨D, Cfar, cε, γ₀, hD, hCfar, hcε, hcε', hγ₀, ?_⟩
  intro M hMc hMγ h256 ε₀ hε hε' h hh T hT V₀ V₁ hR hT₀ hT₁ hgap c₀ hc₀ hS hpow σ t hϑ
    δ hδ ω hω m F B g inner O hF hB
  let Z₀ := matVecMul (V₀.rot : Mat d) ⁻¹' V₀.nbhd (rhoC d)
  let Z₁ := matVecMul (V₁.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d)
  let C₀ := countThreshold ε₀ h T V₀.scale
  let C₁ := countThreshold ε₀ h T V₁.scale
  let E := canonicalError M.nu M.gamma σ V₁ V₀.scale .plus (1 / 32) 0 ω
  let S := countA_exceptionBudget t m
  have ht : 0 < t := mul_pos hcε hε
  have hS₀ : 0 ≤ S := countA_exceptionBudget_nonneg ht
  have hg : 0 ≤ g := by
    change 0 ≤ ((V₀.scale - V₁.scale : ℤ) : ℝ)
    exact_mod_cast (show 0 ≤ V₀.scale - V₁.scale by omega)
  have hg' : g = (V₀.scale : ℝ) - V₁.scale := Int.cast_sub ..
  obtain ⟨J, hJ, hcard⟩ := exists_countA_exception_scales (m := m) (s := 1 / 128) ht (by norm_num)
  let J₀ := J.image (V₀.scale - ·)
  let J₁ := J.image (V₁.scale + ·)
  have hJ₀ : (J₀.card : ℝ) ≤ S :=
    (show (J₀.card : ℝ) ≤ J.card by exact_mod_cast Finset.card_image_le).trans hcard
  have hJ₁ : (J₁.card : ℝ) ≤ S :=
    (show (J₁.card : ℝ) ≤ J.card by exact_mod_cast Finset.card_image_le).trans hcard
  have hrow z (hz : z ∈ Z₀) :=
    hrows M hMc hMγ h256 hε hε' hh hT hR hT₀ hT₁ hgap hc₀ hS hpow hϑ ω hω z hz
  have hlo : ∀ z ∈ Z₀ ∩ Z₁, ∀ i ≤ V₁.scale,
      C₀ i < pathError M.nu σ T (V₀.rot : Mat d) ω z i c₀ →
      C₁ i < pathError M.nu σ T (V₀.rot : Mat d) ω z i V₀.scale ∨ i ∈ J₀ := by
    intro z hz i hi hb
    rcases (hrow z hz.1).1 i hi hb with h | h
    · exact Or.inl (hR.symm ▸ h)
    · exact Or.inr (Finset.mem_image.2 ⟨V₀.scale - i, hJ _ (by omega) h, by omega⟩)
  let K := 1 + B.toReal + S + inner
  have hinner : 0 ≤ inner := by
    change 0 ≤ if ENNReal.ofReal t < E then g else 0
    split_ifs
    · exact hg
    · exact le_rfl
  have hK : 0 ≤ K := add_nonneg
    (add_nonneg (add_nonneg zero_le_one ENNReal.toReal_nonneg) hS₀) hinner
  have ub : ∀ z ∈ Z₀,
      (((Finset.Icc (V₁.scale + 1) V₀.scale).filter fun i ↦
        C₀ i < pathError M.nu σ T (V₀.rot : Mat d) ω z i c₀).card : ℝ) ≤ K := by
    intro z hz
    let I := Finset.Icc (V₁.scale + 1) V₀.scale
    let P := I.filter (fun i ↦ C₀ i < pathError M.nu σ T (V₀.rot : Mat d) ω z i c₀)
    let L := (Finset.Icc (V₁.scale + 2) V₀.scale).filter fun i ↦
      ENNReal.ofReal (ε₀ / (2 * Cfar)) < countA_farError M.nu (σ i) T V₁ z i c₀ ω
    change (P.card : ℝ) ≤ K
    by_cases hE : ENNReal.ofReal t < E
    · have hIc : (I.card : ℝ) = g := by
        dsimp only [I]
        rw [Int.card_Icc, show V₀.scale + 1 - (V₁.scale + 1) = V₀.scale - V₁.scale by omega]
        change _ = ((V₀.scale - V₁.scale : ℤ) : ℝ)
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ V₀.scale - V₁.scale by omega)
      have hP : (P.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have hinner' : inner = g := ite_eq_left hE
      rw [hIc] at hP
      dsimp only [K]
      rw [hinner']
      linarith only [hP, hS₀, ENNReal.toReal_nonneg (a := B)]
    · have hsub : P ⊆ insert (V₁.scale + 1) (L ∪ J₁) := by
        intro i hp
        obtain ⟨hiI, hbad⟩ := Finset.mem_filter.1 hp
        by_cases he : i = V₁.scale + 1
        · exact Finset.mem_insert.2 (Or.inl he)
        have hi' : i ∈ Finset.Icc (V₁.scale + 2) V₀.scale := by
          obtain ⟨hi₁, hi₀⟩ := Finset.mem_Icc.1 hiI
          exact Finset.mem_Icc.2 ⟨by omega, hi₀⟩
        rcases (hrow z hz).2 i hi' hbad with hf | he' | hm'
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi', hf⟩))
        · exact (hE he').elim
        · have hs : ((i - V₁.scale : ℤ) : ℝ) = (i : ℝ) - V₁.scale := Int.cast_sub ..
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨i - V₁.scale, hJ _ (by have := (Finset.mem_Icc.1 hi').1; omega) (hs.symm ▸ hm'), by omega⟩))
      have hcount : (P.card : ℝ) ≤ 1 + L.card + J₁.card := by
        exact_mod_cast (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans (by have := Finset.card_union_le L J₁; omega))
      have hL : (L.card : ℝ) ≤ B.toReal := by
        have hle := countA_far_card_le_bandMaximum M.nu σ T hT₁ c₀ (ε₀ / (2 * Cfar)) ω hz
        exact_mod_cast ENNReal.toReal_mono hB hle
      dsimp only [K]
      linarith only [hcount, hL, hJ₁, hinner]
  have hfin := badScaleCount_le_of_band_and_transfer M.nu σ T (V₀.rot : Mat d) ω
    (show V₁.scale ≤ V₀.scale by omega) hδ hK C₀ C₁ J₀ ub hlo
  unfold windowCount
  rw [← hR]
  refine hfin.trans ?_
  have hZeq : matVecMul (V₀.rot : Mat d) ⁻¹' V₁.nbhd (rhoC d) = Z₁ := by
    dsimp only [Z₁]
    rw [hR]
  rw [hZeq, ← hg']
  let Y := badScaleCount M.nu σ T (V₀.rot : Mat d) ω V₁.scale V₀.scale Z₁ δ C₁
  change ENNReal.ofReal (K + J₀.card) + F + (Y - ENNReal.ofReal (δ * g)) ≤
    ENNReal.ofReal (O + inner) + (Y - ENNReal.ofReal (δ * g))
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_add
    (add_nonneg hK (Nat.cast_nonneg _)) ENNReal.toReal_nonneg]
  apply add_le_add_left
  apply ENNReal.ofReal_le_ofReal
  dsimp only [O, K, S]
  linarith only [hJ₀]

end AnomalousScaling.Root
