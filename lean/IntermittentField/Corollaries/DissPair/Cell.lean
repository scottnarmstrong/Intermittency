module

public import IntermittentField.Corollaries.DissPair.Count
public import IntermittentField.Corollaries.DissPair.Energy
import IntermittentField.Equipartition.EnergyMean
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The pair integral over `A(P)` between averages of products of cell energies

For `P = x_y + □_n` and `n' = n - N₀`, `X_{y,a} = e·𝕐_{Q_a} e` with `Q_a` the child of `P`
with index `a`, i.e. the cell of index `3^{N₀} y + a` at the scale `n'`.
-/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `e·𝕐_Q e` for the cell `Q = 3^k y + □_k`. -/
@[expose] def dpairX (M : ABKModel d) (m k : ℤ) (e : Vec d) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  vecDot e (matVecMul (energyTensor M m (cube (latticePt k y) k) ω) e)

/-- The index `3^{N₀} y + a` of the child `a` of the cell `y`. -/
@[expose] def dpairIota (N₀ : ℕ) (y a : Fin d → ℤ) : Fin d → ℤ := (3 : ℤ) ^ N₀ • y + a

theorem latticePt_dpairIota {n n' : ℤ} (N₀ : ℕ) (h : n' = n - N₀) (y a : Fin d → ℤ) :
    latticePt n' (dpairIota N₀ y a) = latticePt n y + latticePt n' a := by
  subst h
  ext i
  simp only [latticePt, dpairIota, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [zpow_sub₀ (by norm_num), zpow_natCast]
  field_simp

theorem dpair_cell_bounds [NeZero d] (M : ABKModel d) (m : ℤ) (e : Vec d) (ω : ℤ → ShellField d)
    {n : ℤ} (N₀ : ℕ) {y : Fin d → ℤ} (hn : n ≤ m - 2) (hy : y ∈ cellIndex d n (m - 2))
    (hL : 0 < (dpairLow d n (n - N₀)).card) :
    (∑ p ∈ dpairLow d n (n - N₀), dpairX M m (n - N₀) e (dpairIota N₀ y p.1) ω *
        dpairX M m (n - N₀) e (dpairIota N₀ y p.2) ω) / (dpairHigh d n (n - N₀)).card ≤
      (∫ z in dpairA (latticePt n y) n, dpairF M m e ω z.1 * dpairF M m e ω z.2) /
        (volume (dpairA (latticePt n y) n)).toReal ∧
    (∫ z in dpairA (latticePt n y) n, dpairF M m e ω z.1 * dpairF M m e ω z.2) /
        (volume (dpairA (latticePt n y) n)).toReal ≤
      (∑ p ∈ dpairHigh d n (n - N₀), dpairX M m (n - N₀) e (dpairIota N₀ y p.1) ω *
        dpairX M m (n - N₀) e (dpairIota N₀ y p.2) ω) / (dpairLow d n (n - N₀)).card := by
  classical
  set n' : ℤ := n - N₀ with hn'
  set x : Vec d := latticePt n y with hx
  have hn'n : n' ≤ n := by omega
  have hxP : cube x n ⊆ cube 0 m := by
    have := (cube_cellPartition hn 0).2.1 y hy
    simp only [zero_add] at this
    exact this.trans (compare_cube_mono 0 (by omega))
  have hsand := dpair_sandwich x hn'n (f := dpairF M m e ω) (dpairF_nonneg M m e ω)
    ((dpairF_integrableOn M m e ω).mono_set hxP)
  have hvol := dpair_volume_bounds x hn'n
  have hQ : ∀ a ∈ dpairIdx d n n', dpairQ x n' a ⊆ cube 0 m := fun a ha ↦
    (dpairQ_subset hn'n ha).trans hxP
  have hint : ∀ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n',
      (∫ u in dpairQ x n' p.1, dpairF M m e ω u) * ∫ u in dpairQ x n' p.2, dpairF M m e ω u =
        (((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d) *
          (dpairX M m n' e (dpairIota N₀ y p.1) ω * dpairX M m n' e (dpairIota N₀ y p.2) ω) := by
    intro p hp
    have h1 := dpairF_setIntegral M m e ω (hQ _ (Finset.mem_product.1 hp).1)
    have h2 := dpairF_setIntegral M m e ω (hQ _ (Finset.mem_product.1 hp).2)
    simp only [dpairQ] at h1 h2 ⊢
    rw [h1, h2]
    simp only [dpairX, latticePt_dpairIota N₀ hn', hx]
    ring
  have hXnn : ∀ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n', 0 ≤
      dpairX M m n' e (dpairIota N₀ y p.1) ω * dpairX M m n' e (dpairIota N₀ y p.2) ω := by
    intro p hp
    have h1 := equi_energy_nonneg M m n' (x + latticePt n' p.1) e (hQ _ (Finset.mem_product.1 hp).1) ω
    have h2 := equi_energy_nonneg M m n' (x + latticePt n' p.2) e (hQ _ (Finset.mem_product.1 hp).2) ω
    simp only [dpairX, latticePt_dpairIota N₀ hn']
    exact mul_nonneg h1 h2
  have hLH : (dpairLow d n n').card ≤ (dpairHigh d n n').card :=
    Finset.card_le_card (dpairLow_subset_high n n')
  have hLow : dpairLow d n n' ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' := Finset.filter_subset _ _
  have hHigh : dpairHigh d n n' ⊆ dpairIdx d n n' ×ˢ dpairIdx d n n' := Finset.filter_subset _ _
  rw [Finset.sum_congr rfl (fun p hp ↦ hint p (hLow hp)), ← Finset.mul_sum] at hsand
  rw [Finset.sum_congr rfl (fun p hp ↦ hint p (hHigh hp)), ← Finset.mul_sum] at hsand
  have hw : 0 < ((3 : ℝ) ^ n') ^ d * ((3 : ℝ) ^ n') ^ d := by positivity
  have hLr : (0 : ℝ) < (dpairLow d n n').card := by exact_mod_cast hL
  have hHr : (0 : ℝ) < (dpairHigh d n n').card := lt_of_lt_of_le hLr (by exact_mod_cast hLH)
  have hVA : 0 < (volume (dpairA x n)).toReal := lt_of_lt_of_le (by positivity) hvol.1
  have hS1 : 0 ≤ ∑ p ∈ dpairLow d n n', dpairX M m n' e (dpairIota N₀ y p.1) ω *
      dpairX M m n' e (dpairIota N₀ y p.2) ω := Finset.sum_nonneg fun p hp ↦ hXnn p (hLow hp)
  constructor
  · rw [div_le_div_iff₀ hHr hVA]
    nlinarith [hsand.1, hvol.2, mul_nonneg hS1 hw.le]
  · rw [le_div_iff₀ hLr, div_mul_eq_mul_div, div_le_iff₀ hVA]
    have hS2 : 0 ≤ ∑ p ∈ dpairHigh d n n', dpairX M m n' e (dpairIota N₀ y p.1) ω *
        dpairX M m n' e (dpairIota N₀ y p.2) ω := Finset.sum_nonneg fun p hp ↦ hXnn p (hHigh hp)
    nlinarith [hsand.2, hvol.1, mul_nonneg hS2 hw.le]

end

end IntermittentField
