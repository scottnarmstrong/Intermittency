module

public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Levels.OneParent.LowerTests
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Coarse.Geometry
import Mathlib.Analysis.Convex.Measure
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.Strip
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Levels.OneParent.EnergyCell

/-!
# The energy of the bad region and of the strip

Source: `sections/07-levels.tex:120` (Step 5 of the proof of Proposition 7.5). The bad region and the strip at the
boundary of a cell `U` consist of cells of scale `v - k` of a small volume fraction `ρ`. By the Cauchy-Schwarz
inequality and the bound for the second moment of the energies of these cells they carry at most the fraction
`(ρ F)^{1/2}` of the energy.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The strip at the boundary of a cell has the volume fraction `2 d 3^{-s}`. -/
private theorem volume_strip_le [NeZero d] (v : ℤ) (s : ℕ) (z : Fin d → ℤ) :
    (volume (cube (latticePt v z) v \ lowInteriorRegion (cube (latticePt v z) v) (v - s))).toReal ≤
      2 * d * (3 : ℝ) ^ (-(s : ℤ)) * ((3 : ℝ) ^ v) ^ d := by
  obtain ⟨B, hB, -, hcov⟩ := qilowC_boundary_cells v s z
  have h1 : volume (cube (latticePt v z) v \ lowInteriorRegion (cube (latticePt v z) v) (v - s)) ≤
      ENNReal.ofReal (B.card * ((3 : ℝ) ^ (v - s)) ^ d) := by
    refine (measure_mono_ae hcov).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    have h2 (x : Vec d) (r : ℤ) : volume (cube x r) = ENNReal.ofReal (((3 : ℝ) ^ r) ^ d) := by
      rw [← chain_volume_cube x r, ENNReal.ofReal_toReal (chain_volume_cube_ne_top x r)]
    simp only [h2, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hB' : (B.card : ℝ) ≤ 2 * d * 3 ^ ((d - 1) * s) := by exact_mod_cast hB
  refine (mul_le_mul_of_nonneg_right hB' (by positivity)).trans_eq ?_
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
  subst he
  have h3 : (3 : ℝ) ^ (-(s : ℤ)) = ((3 : ℝ) ^ s)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [zpow_sub₀ three_ne_zero, div_pow, zpow_natCast, h3, Nat.add_sub_cancel, pow_succ ((3 : ℝ) ^ s) e, ← pow_mul (3 : ℝ) s e, mul_comm e s]
  field_simp

/-- **The discarded energy.** -/
theorem discarded_energy_le [NeZero d] {Ω : Type*} (ω : Ω) {v k : ℤ} {Δ : ℕ} (good : ℤ → (Fin d → ℤ) → Set Ω) (z : Fin d → ℤ)
    (hk : 0 ≤ k) (D : Finset (Fin d → ℤ)) (hD : ∀ i, i ∈ D ↔ i ∈ lowCellsOf (v - k) v z) {f : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (cube (latticePt v z) v)) {F : ℝ} (hF : 0 ≤ F)
    (h2 : D.card * ∑ i ∈ D, (∫ x in cube (latticePt (v - k) i) (v - k), f x) ^ 2 ≤ F * (∫ x in cube (latticePt v z) v, f x) ^ 2)
    (hvol : volume (cellBadRegion v k Δ good z ω) ≤ (1 / 3) ^ lowT Δ k * volume (cube (latticePt v z) v)) :
    (∫ x in cube (latticePt v z) v \ lowInteriorRegion (cube (latticePt v z) v) (v - lowS k), f x) +
      (∫ x in cellBadRegion v k Δ good z ω, f x) ≤
        Real.sqrt (F * (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k)) * ∫ x in cube (latticePt v z) v, f x := by
  classical
  have hs : 0 ≤ lowS k := Int.ediv_nonneg hk (by norm_num)
  have hs' : lowS k ≤ k := by unfold lowS; omega
  obtain ⟨s, hs0⟩ := Int.eq_ofNat_of_zero_le hs
  have hstrip := volume_strip_le v s z
  rw [show ((s : ℕ) : ℤ) = lowS k from hs0.symm] at hstrip
  set U := cube (latticePt v z) v with hU
  set I := lowInteriorRegion U (v - lowS k) with hI
  set V := cellBadRegion v k Δ good z ω with hV
  set L := v - k with hL
  let C (i : Fin d → ℤ) := cube (latticePt L i) L
  have hDU (i) (hi : i ∈ D) : C i ⊆ U := qilowC_aligned_subcell (by omega) ((hD i).1 hi)
  have hbase := qilowC_interior_base_cells (L := L) (s := v - lowS k) (m' := v) (by omega) (by omega) z
  have hVU : V ⊆ U := Set.iUnion_subset fun i ↦ Set.iUnion₂_subset fun hi _ ↦ hbase.2 i hi
  have hUfin : volume U ≠ ⊤ := chain_volume_cube_ne_top _ _
  let S₁ := D.filter fun i ↦ latticePt L i ∉ I
  let S₂ := D.filter fun i ↦ latticePt L i ∈ I ∧ ω ∈ fewGood L Δ (lowT Δ k) good i
  let S := D.filter fun i ↦ latticePt L i ∉ I ∨ latticePt L i ∈ I ∧ ω ∈ fewGood L Δ (lowT Δ k) good i
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun i _ h h' ↦ h h'.1
  have hS : S = S₁ ∪ S₂ := (Finset.filter_or _ _ _)
  have hint (A : Finset (Fin d → ℤ)) (hA : A ⊆ D) : ∫ x in ⋃ i ∈ A, C i, f x = ∑ i ∈ A, ∫ x in C i, f x :=
    integral_biUnion_finset A (fun i _ ↦ measurableSet_cube _ _) (fun i _ j _ hij ↦ ivcoarse_cube_disjoint L hij)
      fun i hi ↦ hf.mono_set (hDU i (hA hi))
  have hsubU (A : Finset (Fin d → ℤ)) (hA : A ⊆ D) : (⋃ i ∈ A, C i) ⊆ U := Set.iUnion₂_subset fun i hi ↦ hDU i (hA hi)
  -- the two regions are unions of cells
  have h3 : ∫ x in U \ I, f x ≤ ∑ i ∈ S₁, ∫ x in C i, f x := by
    rw [← hint S₁ (Finset.filter_subset _ _)]
    refine setIntegral_mono_set (hf.mono_set (hsubU _ (Finset.filter_subset _ _))) (.of_forall hf0) ?_
    filter_upwards [Cells.ae_exists_mem_cube (μ := volume) fun n z ↦ by
      rw [Dimension.cube_eq_ball]; exact (convex_ball _ _).addHaar_frontier volume] with x hx hxU
    obtain ⟨i, hi⟩ := hx L
    have hiU : i ∈ lowCellsOf L v z := by
      have h := qilowB_lattice_mem_ancestor (show L ≤ v by omega) i
      have h' := cellOf_eq_of_mem (qilowC_aligned_subcell (by omega) h hi)
      rw [cellOf_eq_of_mem hxU.1] at h'
      rwa [← h'] at h
    exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨(hD i).2 hiU, fun h ↦ hxU.2 ((mem_interior_iff (by omega) hi).2 h)⟩, hi⟩
  have h4 : ∫ x in V, f x ≤ ∑ i ∈ S₂, ∫ x in C i, f x := by
    rw [← hint S₂ (Finset.filter_subset _ _)]
    refine setIntegral_mono_set (hf.mono_set (hsubU _ (Finset.filter_subset _ _))) (.of_forall hf0) (.of_forall fun x hx ↦ ?_)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hiI, hb, hx⟩ := Set.mem_iUnion₂.1 hi
    exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨(hD i).2 (hbase.2 i hiI (twoRem_centre_mem_cube _ _)), hiI, hb⟩, hx⟩
  -- the number of the cells
  set P : ℝ := ((3 : ℝ) ^ L) ^ d with hP
  have hP0 : 0 < P := by positivity
  have hcount : (S.card : ℝ) * P ≤ (2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k) * ((3 : ℝ) ^ v) ^ d := by
    have h5 : (⋃ i ∈ S, C i) ⊆ U \ I ∪ V := by
      refine Set.iUnion₂_subset fun i hi x hx ↦ ?_
      obtain ⟨hiD, h | ⟨h, h'⟩⟩ := Finset.mem_filter.1 hi
      · exact Or.inl ⟨hDU i hiD hx, fun hxI ↦ h ((mem_interior_iff (by omega) hx).1 hxI)⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨h, h', hx⟩⟩)
    have h6 : (volume (⋃ i ∈ S, C i)).toReal = S.card * P := by
      rw [measure_biUnion_finset (f := C) (fun i _ j _ hij ↦ ivcoarse_cube_disjoint L hij) fun j _ ↦ measurableSet_cube _ _,
        ENNReal.toReal_sum fun i _ ↦ chain_volume_cube_ne_top _ _]
      simp only [chain_volume_cube]
      rw [Finset.sum_const, nsmul_eq_mul]
    have h7 : (volume V).toReal ≤ (1 / 3) ^ lowT Δ k * ((3 : ℝ) ^ v) ^ d := by
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hUfin) hvol).trans_eq ?_
      rw [ENNReal.toReal_mul, chain_volume_cube]
      simp
    have hVfin : volume V ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono hVU)
    have hUIfin : volume (U \ I) ≠ ⊤ := ne_top_of_le_ne_top hUfin (measure_mono Set.sdiff_subset)
    rw [← h6]
    calc (volume (⋃ i ∈ S, C i)).toReal ≤ (volume (U \ I) + volume V).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hUIfin, hVfin⟩) ((measure_mono h5).trans (measure_union_le _ _))
      _ = (volume (U \ I)).toReal + (volume V).toReal := ENNReal.toReal_add hUIfin hVfin
      _ ≤ _ := by rw [add_mul]; exact add_le_add hstrip h7
  have hDcard : ((3 : ℝ) ^ v) ^ d = D.card * P := by
    have h5 : (D : Set (Fin d → ℤ)) = lowCellsOf L v z := Set.ext hD
    have h6 : D.card = (3 ^ (v - L).toNat) ^ d := by
      rw [← Set.ncard_coe_finset, h5, lowCellsOf_ncard (by omega), ncard_cellIndex_eq_pow (by omega), pow_mul']
    rw [h6]
    push_cast
    rw [show (3 : ℝ) ^ (v - L).toNat = (3 : ℝ) ^ (v - L) by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)], hP, ← mul_pow,
      ← zpow_add₀ three_ne_zero, sub_add_cancel]
  rw [hDcard, ← mul_assoc] at hcount
  replace hcount := le_of_mul_le_mul_right hcount hP0
  -- the Cauchy-Schwarz inequality
  set ρ : ℝ := 2 * d * (3 : ℝ) ^ (-lowS k) + (1 / 3) ^ lowT Δ k with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hE0 : 0 ≤ ∫ x in U, f x := integral_nonneg hf0
  have h8 : (∑ i ∈ S, ∫ x in C i, f x) ^ 2 ≤ F * ρ * (∫ x in U, f x) ^ 2 := by
    calc _ ≤ S.card * ∑ i ∈ S, (∫ x in C i, f x) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ρ * D.card * ∑ i ∈ D, (∫ x in C i, f x) ^ 2 := by
        gcongr
        exact Finset.filter_subset _ _
      _ = ρ * (D.card * ∑ i ∈ D, (∫ x in C i, f x) ^ 2) := by ring
      _ ≤ ρ * (F * (∫ x in U, f x) ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ S, ∫ x in C i, f x := by
        rw [hS, Finset.sum_union hdisj]
        exact add_le_add h3 h4
    _ ≤ Real.sqrt (F * ρ * (∫ x in U, f x) ^ 2) := Real.le_sqrt_of_sq_le h8
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hE0]

end ScalarMultifractal.Levels.OneParent
