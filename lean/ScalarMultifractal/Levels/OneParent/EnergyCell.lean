module

public import ScalarMultifractal.Levels.OneParent.LowerTests
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Geometry
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Coarse.Geometry
import Mathlib.Analysis.Convex.Measure
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.Overlap
import QuenchedIntermittency.Lower.Main.Strip
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Levels.OneParent.Local

/-!
# A good cell with energy

Source: `sections/07-levels.tex:120` (Step 5 of the proof of Proposition 7.5). If the bad region and the strip at the
boundary of a cell `U` carry at most a fifth of the energy of `U`, some good cell has at least the fraction `1/50` of
the energy density of `U` and more than the fraction `1/50` of the energy density of its enlarged cube.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The point of a cell lies in the interior region of a coarser scale if and only if the centre does. -/
theorem mem_interior_iff {U : Set (Vec d)} {a s : ℤ} (ha : a ≤ s) {i : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ cube (latticePt a i) a) : x ∈ lowInteriorRegion U s ↔ latticePt a i ∈ lowInteriorRegion U s := by
  have h1 : cube (latticePt a i) a ⊆ cube (latticePt s (cellOf s (latticePt a i))) s :=
    qilowC_aligned_subcell ha (qilowB_lattice_mem_ancestor ha i)
  have h (z : Fin d → ℤ) : x ∈ cube (latticePt s z) s ↔ latticePt a i ∈ cube (latticePt s z) s := by
    refine ⟨fun hz ↦ ?_, fun hz ↦ qilowC_aligned_subcell ha hz hx⟩
    rw [← cellOf_eq_of_mem hz, cellOf_eq_of_mem (h1 hx)]
    exact qilowB_lattice_mem_ancestor ha i
  simp only [lowInteriorRegion, Set.mem_iUnion, exists_prop, h]

/-- At one scale the good cells carry `3/50` of the energy. -/
private theorem exists_good_scale [NeZero d] {Ω : Type*} (ω : Ω) {L s v : ℤ} (z : Fin d → ℤ) {Δ T : ℕ} (hT : 0 < T) (hLs : L ≤ s)
    (hsv : s ≤ v) (hlt : ∀ t : Fin T, lowScale L 0 Δ (t.val + 1) ≤ s) (good : ℤ → (Fin d → ℤ) → Set Ω) {f : Vec d → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : IntegrableOn f (cube (latticePt v z) v))
    (hdis : (∫ x in cube (latticePt v z) v \ lowInteriorRegion (cube (latticePt v z) v) s, f x) +
      (∫ x in lowBadRegion L (lowInteriorRegion (cube (latticePt v z) v) s) (fewGood L Δ T good) ω, f x) ≤
        1 / 5 * ∫ x in cube (latticePt v z) v, f x) :
    ∃ (t : Fin T) (G : Finset (Fin d → ℤ)), (∀ j ∈ G, latticePt (lowScale L 0 Δ (t.val + 1)) j ∈
        lowInteriorRegion (cube (latticePt v z) v) s ∧ ω ∈ good (lowScale L 0 Δ (t.val + 1)) j) ∧
      3 / 50 * (∫ x in cube (latticePt v z) v, f x) ≤
        ∑ j ∈ G, ∫ x in cube (latticePt (lowScale L 0 Δ (t.val + 1)) j) (lowScale L 0 Δ (t.val + 1)), f x := by
  classical
  set U := cube (latticePt v z) v with hU
  set I := lowInteriorRegion U s with hI
  set V := lowBadRegion L I (fewGood L Δ T good) ω with hV
  let l (t : Fin T) := lowScale L 0 Δ (t.val + 1)
  have hLl (t : Fin T) : L ≤ l t := by
    change L ≤ L - 0 + ((t.val + 1 : ℕ) : ℤ) * (Δ : ℤ)
    rw [sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hfin (t : Fin T) := (qilowC_interior_base_cells (hlt t) hsv z)
  let G (t : Fin T) := (hfin t).1.toFinset.filter fun j ↦ ω ∈ good (l t) j
  let W (t : Fin T) := ⋃ j ∈ G t, cube (latticePt (l t) j) (l t)
  have hG (t : Fin T) (j) (hj : j ∈ G t) : latticePt (l t) j ∈ I ∧ ω ∈ good (l t) j :=
    ⟨(hfin t).1.mem_toFinset.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
  have hWm (t : Fin T) : MeasurableSet (W t) := Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_cube _ _
  have hWU (t : Fin T) : W t ⊆ U := Set.iUnion₂_subset fun j hj ↦ (hfin t).2 j (hG t j hj).1
  have hWint (t : Fin T) : ∫ x in W t, f x = ∑ j ∈ G t, ∫ x in cube (latticePt (l t) j) (l t), f x :=
    integral_biUnion_finset (G t) (fun j _ ↦ measurableSet_cube _ _) (fun i _ j _ hij ↦ ivcoarse_cube_disjoint (l t) hij)
      fun j hj ↦ hf.mono_set ((hfin t).2 j (hG t j hj).1)
  have hUm : MeasurableSet U := measurableSet_cube _ _
  have hIm : MeasurableSet I :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_cube _ _
  have hVm : MeasurableSet V :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_cube _ _
  have hVU : V ⊆ U := Set.iUnion_subset fun i ↦ Set.iUnion₂_subset fun hi _ ↦ (qilowC_interior_base_cells hLs hsv z).2 i hi
  have hIU : I ⊆ U := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hj, -, hx⟩ := Set.mem_iUnion₂.1 hj
    exact qilowC_aligned_subcell hsv hj hx
  -- the energy of the rest
  have hrest : 4 / 5 * ∫ x in U, f x ≤ ∫ x in I \ V, f x := by
    have h1 : ∫ x in U, f x = (∫ x in U ∩ I, f x) + ∫ x in U \ I, f x := (integral_inter_add_sdiff hIm hf).symm
    rw [Set.inter_eq_right.2 hIU] at h1
    have h2 : ∫ x in I, f x = (∫ x in I ∩ V, f x) + ∫ x in I \ V, f x :=
      (integral_inter_add_sdiff hVm (hf.mono_set hIU)).symm
    have h3 : ∫ x in I ∩ V, f x ≤ ∫ x in V, f x :=
      setIntegral_mono_set (hf.mono_set hVU) (.of_forall hf0) (.of_forall Set.inter_subset_right)
    linarith
  -- the count at almost every point
  have hcount : ∀ᵐ x ∂volume, x ∈ I \ V → 3 / 40 * (T : ℝ) * f x ≤ ∑ t, (W t).indicator f x := by
    filter_upwards [Cells.ae_exists_mem_cube (μ := volume) fun n z ↦ by
      rw [Dimension.cube_eq_ball]; exact (convex_ball _ _).addHaar_frontier volume] with x hx hxI
    obtain ⟨i, hi⟩ := hx L
    have hiI := (mem_interior_iff hLs hi).1 hxI.1
    have hgood : ω ∉ fewGood L Δ T good i := fun h ↦ hxI.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨hiI, h, hi⟩⟩)
    let A := Finset.univ.filter fun t : Fin T ↦ ω ∈ good (l t) (cellOf (l t) (latticePt L i))
    have hA : 3 * T ≤ 40 * A.card := by
      unfold fewGood at hgood
      have := not_lt.1 (Set.mem_ofPred_eq (p := _) ▸ hgood)
      convert this
    have hA' : 3 / 40 * (T : ℝ) ≤ A.card := by
      have : (3 * T : ℝ) ≤ 40 * A.card := by exact_mod_cast hA
      linarith
    calc 3 / 40 * (T : ℝ) * f x ≤ A.card * f x := mul_le_mul_of_nonneg_right hA' (hf0 x)
      _ = ∑ t ∈ A, (W t).indicator f x := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ f x), Finset.sum_const, nsmul_eq_mul]
        intro t ht
        refine Set.indicator_of_mem ?_ _
        have h1 := qilowB_lattice_mem_ancestor (hLl t) i
        refine Set.mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨(hfin t).1.mem_toFinset.2 ?_, (Finset.mem_filter.1 ht).2⟩,
          qilowC_aligned_subcell (hLl t) h1 hi⟩
        exact (mem_interior_iff (hlt t) h1).1 hiI
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦ Set.indicator_nonneg (fun x _ ↦ hf0 x) x
  have hsum : 3 / 40 * (T : ℝ) * ∫ x in I \ V, f x ≤ ∑ t, ∫ x in W t, f x := by
    have hint (t : Fin T) : IntegrableOn ((W t).indicator f) U := hf.indicator (hWm t)
    calc _ = ∫ x in I \ V, 3 / 40 * (T : ℝ) * f x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in I \ V, ∑ t, (W t).indicator f x := by
        refine setIntegral_mono_on_ae ((hf.mono_set (Set.sdiff_subset.trans hIU)).const_mul _)
          ((integrable_finsetSum _ fun t _ ↦ hint t).mono_measure (Measure.restrict_mono (Set.sdiff_subset.trans hIU) le_rfl))
          (MeasurableSet.diff hIm hVm) hcount
      _ ≤ ∫ x in U, ∑ t, (W t).indicator f x :=
        setIntegral_mono_set (integrable_finsetSum _ fun t _ ↦ hint t)
          (.of_forall fun x ↦ Finset.sum_nonneg fun t _ ↦ Set.indicator_nonneg (fun x _ ↦ hf0 x) x)
          (.of_forall (Set.sdiff_subset.trans hIU))
      _ = _ := by
        rw [integral_finsetSum _ fun t _ ↦ hint t]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [setIntegral_indicator (hWm t), Set.inter_eq_right.2 (hWU t)]
  -- one scale
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Finset.univ, 3 / 50 * ∫ x in U, f x ≤ ∫ x in W t, f x := by
    refine Finset.exists_le_of_sum_le ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (le_trans ?_ hsum)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left hrest (show (0 : ℝ) ≤ 3 / 40 * T by positivity)
    linarith
  exact ⟨t, G t, hG t, ht.trans_eq (hWint t)⟩

/-- **A good cell with energy.** -/
theorem exists_good_energy_cell [NeZero d] {Ω : Type*} (ω : Ω) {v k : ℤ} {Δ b : ℕ} (good : ℤ → (Fin d → ℤ) → Set Ω) (z : Fin d → ℤ)
    (hΔ : 0 < Δ) (hk : 2 * (b : ℤ) + 20 ≤ k) (hT : 0 < lowT Δ k) {f : Vec d → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : IntegrableOn f (cube (latticePt v z) v)) (hpos : 0 < ∫ x in cube (latticePt v z) v, f x)
    (hdis : (∫ x in cube (latticePt v z) v \ lowInteriorRegion (cube (latticePt v z) v) (v - lowS k), f x) +
      (∫ x in cellBadRegion v k Δ good z ω, f x) ≤ 1 / 5 * ∫ x in cube (latticePt v z) v, f x) :
    ∃ (l : ℤ) (j : Fin d → ℤ), v - k + Δ ≤ l ∧ l + 2 + b ≤ v - lowS k ∧
      cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt v z) v ∧ ω ∈ good l j ∧
      1 / 50 * ((∫ x in cube (latticePt v z) v, f x) / ((3 : ℝ) ^ v) ^ d) ≤ (∫ x in cube (latticePt l j) l, f x) / ((3 : ℝ) ^ l) ^ d ∧
      ¬ ((∫ x in cube (latticePt l j) l, f x) / ((3 : ℝ) ^ l) ^ d ≤
        1 / 50 * ((∫ x in cube (latticePt l j) (l + 2 + b), f x) / ((3 : ℝ) ^ (l + 2 + b)) ^ d)) := by
  have hs : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hs' : lowS k ≤ k := by unfold lowS; omega
  have htop := lowScale_top_le hΔ (m' := v) hk
  have hmono {r : ℕ} (hr : r ≤ lowT Δ k) : lowScale (v - k) 0 Δ r ≤ lowScale (v - k) 0 Δ (lowT Δ k) := by
    unfold lowScale
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hr) (Nat.cast_nonneg Δ)) _
  have htop' (t : Fin (lowT Δ k)) : lowScale (v - k) 0 Δ (t.val + 1) + 2 + b ≤ v - lowS k := by
    have h1 := hmono (Nat.succ_le_of_lt t.isLt)
    have h2 : lowScale (v - k) 0 Δ (lowT Δ k) = lowScale v k Δ (lowT Δ k) := by unfold lowScale; ring
    simp only [Nat.succ_eq_add_one] at h1
    omega
  obtain ⟨t, G, hG, hE⟩ := exists_good_scale ω z hT (show v - k ≤ v - lowS k by omega) (by omega)
    (fun t ↦ by have := htop' t; omega) good hf0 hf hdis
  have hlt := htop' t
  have hlow : v - k + Δ ≤ lowScale (v - k) 0 Δ (t.val + 1) := by
    unfold lowScale
    push_cast
    nlinarith [Int.natCast_nonneg t.val, Int.natCast_nonneg Δ]
  set l := lowScale (v - k) 0 Δ (t.val + 1) with hl
  set U := cube (latticePt v z) v with hU
  have hUne : U ≠ Set.univ := fun h ↦ by
    have hc : IsCompact (closure U) := (cube_isDomain (latticePt v z) v).2.1.isCompact_closure
    rw [h, closure_univ] at hc
    exact hc.ne_univ rfl
  have hsub (j) (hj : j ∈ G) : cube (latticePt l j) (l + 2 + b) ⊆ U :=
    subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior hUne hlt (hG j hj).1)
  set P : ℝ := ((3 : ℝ) ^ l) ^ d with hP
  have hP0 : 0 < P := by positivity
  set K : ℝ := ((3 : ℝ) ^ (2 + b)) ^ d with hK
  have hK0 : 0 < K := by positivity
  have hPK : ((3 : ℝ) ^ (l + 2 + b)) ^ d = P * K := by
    rw [show l + 2 + (b : ℤ) = l + ((2 + b : ℕ) : ℤ) by push_cast; ring, zpow_add₀ three_ne_zero, zpow_natCast, mul_pow]
  have hov := qilowC_grid_window_integrals (d := d) l (2 + b) G (U := U)
    (fun j hj ↦ by convert hsub j hj using 2; push_cast; ring) hf hf0
  by_contra hcon
  push Not at hcon
  set avgU := (∫ x in U, f x) / ((3 : ℝ) ^ v) ^ d with havg
  have havg0 : 0 < avgU := by positivity
  have hterm (j) (hj : j ∈ G) : ∫ x in cube (latticePt l j) l, f x ≤
      1 / (50 * K) * (∫ x in cube (latticePt l j) (l + ((2 + b : ℕ) : ℤ)), f x) + 1 / 50 * avgU * P := by
    have hn : 0 ≤ ∫ x in cube (latticePt l j) (l + ((2 + b : ℕ) : ℤ)), f x := integral_nonneg fun x ↦ hf0 x
    rcases lt_or_ge ((∫ x in cube (latticePt l j) l, f x) / P) (1 / 50 * avgU) with h | h
    · rw [div_lt_iff₀ hP0] at h
      have : 0 ≤ 1 / (50 * K) * (∫ x in cube (latticePt l j) (l + ((2 + b : ℕ) : ℤ)), f x) := by positivity
      linarith
    · have h1 := hcon l j hlow hlt (hsub j hj) (hG j hj).2 h
      rw [hPK, show l + 2 + (b : ℤ) = l + ((2 + b : ℕ) : ℤ) by push_cast; ring, div_le_iff₀ hP0] at h1
      refine h1.trans (le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity))
      field_simp
  have hcard : (G.card : ℝ) * P ≤ ((3 : ℝ) ^ v) ^ d := by
    have h1 : ∑ j ∈ G, volume (cube (latticePt l j) l) ≤ volume U := by
      rw [← measure_biUnion_finset (f := fun j ↦ cube (latticePt l j) l) (fun i _ j _ hij ↦ ivcoarse_cube_disjoint l hij) fun j _ ↦ measurableSet_cube _ _]
      exact measure_mono (Set.iUnion₂_subset fun j hj ↦ (chainA_cube_subset _ (by omega)).trans (hsub j hj))
    have h2 (x : Vec d) (r : ℤ) : volume (cube x r) = ENNReal.ofReal (((3 : ℝ) ^ r) ^ d) := by
      rw [← chain_volume_cube x r, ENNReal.ofReal_toReal (chain_volume_cube_ne_top x r)]
    simp only [h2, hU, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have htot := hE.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at htot
  have h1 : 1 / (50 * K) * ∑ j ∈ G, ∫ x in cube (latticePt l j) (l + ((2 + b : ℕ) : ℤ)), f x ≤ 1 / 50 * ∫ x in U, f x := by
    refine (mul_le_mul_of_nonneg_left hov (by positivity)).trans_eq ?_
    rw [← hK]
    field_simp
  have h2 : (G.card : ℝ) * (1 / 50 * avgU * P) ≤ 1 / 50 * ∫ x in U, f x := by
    calc _ = 1 / 50 * avgU * (G.card * P) := by ring
      _ ≤ 1 / 50 * avgU * ((3 : ℝ) ^ v) ^ d := by gcongr
      _ = _ := by rw [havg]; field_simp
  linarith

end ScalarMultifractal.Levels.OneParent
