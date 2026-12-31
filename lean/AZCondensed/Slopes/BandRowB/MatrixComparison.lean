module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Slopes.Matrix.Power
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Misc2.LadderArithmetic
import AZCondensed.Slopes.BandRowB.ObservationComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-! Reindexing observation matrix averages by the two nested grids. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (triadicLatticePoint)
open scoped Pointwise BigOperators ENNReal Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

private theorem band_latticeAverage_partition {d : ℕ} {n i j : ℤ}
    (hni : n ≤ i) (hij : i ≤ j) (f : Vec d → ℝ) :
    latticeAverage 0 n j f = latticeAverage 0 i j (fun z ↦ latticeAverage z n i f) := by
  let c (s : ℤ) := triadicLatticePoint (d := d) s
  have hc (s : ℤ) : Function.Injective (c s) := by
    intro a b hab
    funext l
    have hl := congrFun hab l
    change (3 : ℝ) ^ s * (a l : ℝ) = (3 : ℝ) ^ s * (b l : ℝ) at hl
    exact_mod_cast mul_left_cancel₀ (by positivity : (3 : ℝ) ^ s ≠ 0) hl
  have hP (a : Fin d → ℤ) (s : ℤ) (hns : n ≤ s) :
      Set.range (c n) ∩ cube (c s a) s =
        (fun b ↦ c s a + c n b) '' cellIndex d n s := by
    rw [← Prelim.range_latticePoint_add_eq hns a]
    ext x
    constructor
    · rintro ⟨⟨b, rfl⟩, hb⟩
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left] at hb
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨⟨b, rfl⟩, ?_⟩
      rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
      exact hb
  have hc0 (s : ℤ) : c s 0 = 0 := by
    change (3 : ℝ) ^ s • (fun l : Fin d ↦ ((0 : Fin d → ℤ) l : ℝ)) = 0
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  let P (a : Fin d → ℤ) := Set.range (c n) ∩ cube (c i a) i
  have hrot (z : Vec d) (s : ℤ) : rotCube (1 : Mat d) z s = cube z s := by
    rw [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
  have hgrid := Prelim.cube_grid_partition hni hij (0 : Vec d)
    (1 : Matrix.orthogonalGroup (Fin d) ℝ)
  dsimp only at hgrid
  have hpart : Set.range (c n) ∩ cube 0 j = ⋃ a ∈ cellIndex d i j, P a ∧
      (cellIndex d i j).PairwiseDisjoint P := by
    have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
    have hr : ((1 : Matrix.orthogonalGroup (Fin d) ℝ).1 : Mat d) = 1 := rfl
    simpa only [zero_add, hr, hrot, hone, P, c] using And.intro hgrid.1 hgrid.2.1
  have hfin {s t : ℤ} (hst : s ≤ t) : (cellIndex d s t).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hst]; positivity)
  have hsum : (∑ᶠ b ∈ cellIndex d n j, f (c n b)) =
      ∑ᶠ a ∈ cellIndex d i j, ∑ᶠ b ∈ cellIndex d n i, f (c i a + c n b) := by
    have hz : Set.range (c n) ∩ cube 0 j = c n '' cellIndex d n j := by
      simpa only [hc0, zero_add] using hP 0 j (hni.trans hij)
    rw [← finsum_mem_image (hc n).injOn (f := f), ← hz, hpart.1,
      finsum_mem_biUnion hpart.2 (hfin hij) (fun a _ ↦ by
        dsimp only [P]
        rw [hP a i hni]
        exact (hfin hni).image _)]
    apply finsum_mem_congr rfl
    intro a _
    dsimp only [P]
    rw [hP a i hni]
    exact finsum_mem_image (f := f) (g := fun b ↦ c i a + c n b)
      ((add_right_injective (c i a)).comp (hc n)).injOn
  have hcount : (cellIndex d n j).ncard = (cellIndex d i j).ncard * (cellIndex d n i).ncard := by
    rw [Prelim.ncard_cellIndex (hni.trans hij), Prelim.ncard_cellIndex hni, Prelim.ncard_cellIndex hij,
      ← pow_add, ← Nat.mul_add]
    congr 2
    omega
  let := (hfin hij).fintype
  unfold latticeAverage
  change (∑ᶠ b ∈ cellIndex d n j, f (0 + c n b)) / _ =
    (∑ᶠ a ∈ cellIndex d i j, (∑ᶠ b ∈ cellIndex d n i, f ((0 + c i a) + c n b)) / _) / _
  simp only [zero_add, hsum, hcount, Nat.cast_mul, div_eq_inv_mul,
    ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  simp only [← mul_assoc, ← one_div, one_div_mul_one_div]

private theorem measurable_finite_grid_eval {Ω ι E : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E]
    {f : ι → Ω → E} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : Ω × ι ↦ f x.2 x.1) := by
  intro t ht
  have he : (fun x : Ω × ι ↦ f x.2 x.1) ⁻¹' t =
      ⋃ i, (f i ⁻¹' t) ×ˢ ({i} : Set ι) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨x.2, hx, rfl⟩, fun ⟨i, hi, he⟩ ↦ he ▸ hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i ↦ ((hf i) ht).prod (measurableSet_singleton i)

private theorem norm_matrix_grid_difference_le {d : ℕ} {Ω ι : Type*}
    [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 ≤ p)
    (X Y : ι → Ω → Vec d) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) :
    let N := (Fintype.card ι : ℝ)
    let A (ω : Ω) : Mat d := N⁻¹ • ∑ i, (powerRankOne p (X i ω) - powerRankOne p (Y i ω))
    let P (F : ι → Ω → Vec d) :=
      ∫⁻ ω, ENNReal.ofReal (N⁻¹ * ∑ i, vecNorm (F i ω) ^ p) ∂μ
    (∫⁻ ω, ENNReal.ofReal ‖A ω‖ ∂μ) ≤
      ENNReal.ofReal p * P (fun i ω ↦ X i ω - Y i ω) ^ (1 / p) *
        (P X ^ (1 - 1 / p) + P Y ^ (1 - 1 / p)) := by
  intro N A P
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let ρ := μ.prod (ENNReal.ofReal N⁻¹ • (Measure.count : Measure ι))
  let J (f : Ω × ι → ℝ≥0∞) := ∫⁻ x, f x ∂ρ
  have hN : 0 ≤ N⁻¹ := inv_nonneg.mpr (by dsimp [N]; positivity)
  have he (f : Ω × ι → ℝ≥0∞) (hf : Measurable f) :
      J f = ∫⁻ ω, ENNReal.ofReal N⁻¹ * ∑ i, f (ω, i) ∂μ := by
    unfold J ρ
    rw [lintegral_prod _ hf.aemeasurable]
    simp only [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  let x (t : Ω × ι) := ENNReal.ofReal (vecNorm (X t.2 t.1))
  let y (t : Ω × ι) := ENNReal.ofReal (vecNorm (Y t.2 t.1))
  let δ (t : Ω × ι) := ENNReal.ofReal (vecNorm (X t.2 t.1 - Y t.2 t.1))
  have hg : Measurable (vecNorm (d := d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
  have hx : Measurable x := hg.ennreal_ofReal.comp (measurable_finite_grid_eval hX)
  have hy : Measurable y := hg.ennreal_ofReal.comp (measurable_finite_grid_eval hY)
  have hδ : Measurable δ :=
    hg.ennreal_ofReal.comp (measurable_finite_grid_eval (fun i ↦ (hX i).sub (hY i)))
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent (by linarith : 1 < p)).2 rfl
  have hq : (p - 1) * q = p := by dsimp [q]; field_simp
  have hq' : 1 / q = 1 - 1 / p := by dsimp [q]; field_simp
  have hholder (u : Ω × ι → ℝ≥0∞) (hu : Measurable u) :
      J (fun t ↦ δ t * u t ^ (p - 1)) ≤
        J (fun t ↦ δ t ^ p) ^ (1 / p) * J (fun t ↦ u t ^ p) ^ (1 - 1 / p) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq hδ.aemeasurable
      (hu.pow_const (p - 1)).aemeasurable
    simp_rw [← ENNReal.rpow_mul, hq, hq'] at hh
    exact hh
  have hmoment (F : ι → Ω → Vec d) (hF : ∀ i, Measurable (F i)) :
      J (fun t ↦ ENNReal.ofReal (vecNorm (F t.2 t.1)) ^ p) = P F := by
    have hm : Measurable (fun t : Ω × ι ↦ ENNReal.ofReal (vecNorm (F t.2 t.1)) ^ p) :=
      (hg.ennreal_ofReal.comp (measurable_finite_grid_eval hF)).pow_const p
    rw [he _ hm]
    unfold P
    apply lintegral_congr
    intro ω
    rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp0.le]
  have hpoint (ω : Ω) :
      ENNReal.ofReal ‖A ω‖ ≤ ENNReal.ofReal p * (ENNReal.ofReal N⁻¹ *
        ∑ i, δ (ω, i) * (x (ω, i) ^ (p - 1) + y (ω, i) ^ (p - 1))) := by
    have hn : ‖A ω‖ ≤ N⁻¹ * ∑ i, p * vecNorm (X i ω - Y i ω) *
        (vecNorm (X i ω) ^ (p - 1) + vecNorm (Y i ω) ^ (p - 1)) := by
      change ‖N⁻¹ • ∑ i, (powerRankOne p (X i ω) - powerRankOne p (Y i ω))‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hN]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) hN
      rw [← matrixOperatorNorm_eq_l2_opNorm]
      exact matrixOperatorNorm_powerRankOne_sub_le hp (X i ω) (Y i ω)
    apply (ENNReal.ofReal_le_ofReal hn).trans_eq
    rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      mul_nonneg (mul_nonneg hp0.le (vecNorm_nonneg _))
        (add_nonneg (Real.rpow_nonneg (vecNorm_nonneg _) _) (Real.rpow_nonneg (vecNorm_nonneg _) _)))]
    simp_rw [ENNReal.ofReal_mul (mul_nonneg hp0.le (vecNorm_nonneg _)), ENNReal.ofReal_mul hp0.le,
      ENNReal.ofReal_add (Real.rpow_nonneg (vecNorm_nonneg _) _) (Real.rpow_nonneg (vecNorm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp1.le]
    dsimp only [δ, x, y]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal p * (ENNReal.ofReal N⁻¹ *
        ∑ i, δ (ω, i) * (x (ω, i) ^ (p - 1) + y (ω, i) ^ (p - 1))) ∂μ :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal p * (J (fun t ↦ δ t * x t ^ (p - 1)) +
        J (fun t ↦ δ t * y t ^ (p - 1))) := by
      have hm : Measurable (fun t ↦ δ t * (x t ^ (p - 1) + y t ^ (p - 1))) :=
        hδ.mul ((hx.pow_const _).add (hy.pow_const _))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← he _ hm]
      unfold J
      simp only [mul_add]
      have hmx : Measurable (fun t ↦ δ t * x t ^ (p - 1)) := hδ.mul (hx.pow_const _)
      rw [lintegral_add_left hmx, mul_add]
    _ ≤ ENNReal.ofReal p *
        (J (fun t ↦ δ t ^ p) ^ (1 / p) * J (fun t ↦ x t ^ p) ^ (1 - 1 / p) +
          J (fun t ↦ δ t ^ p) ^ (1 / p) * J (fun t ↦ y t ^ p) ^ (1 - 1 / p)) :=
      mul_le_mul' le_rfl (add_le_add (hholder x hx) (hholder y hy))
    _ = _ := by
      rw [← mul_add, mul_assoc]
      simp only [δ, x, y, hmoment X hX, hmoment Y hY,
        hmoment (fun i ω ↦ X i ω - Y i ω) (fun i ↦ (hX i).sub (hY i))]

private theorem band_matrix_grid_holder {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n i j : ℤ} (hni : n ≤ i) (hij : i ≤ j)
    (p : ℝ) (hp : 2 ≤ p) (U : Ω → Vec d → Vec d) (V : Ω → Vec d → Vec d → Vec d)
    (hU : ∀ a ∈ cellIndex d i j, ∀ b ∈ cellIndex d n i,
      let z : Vec d := (3 : ℝ) ^ i • fun l ↦ (a l : ℝ)
      let y : Vec d := z + (3 : ℝ) ^ n • fun l ↦ (b l : ℝ)
      Measurable (fun ω ↦ U ω y))
    (hV : ∀ a ∈ cellIndex d i j, ∀ b ∈ cellIndex d n i,
      let z : Vec d := (3 : ℝ) ^ i • fun l ↦ (a l : ℝ)
      let y : Vec d := z + (3 : ℝ) ^ n • fun l ↦ (b l : ℝ)
      Measurable (fun ω ↦ V ω z y)) :
    let H₁ (ω : Ω) : Mat d := fun l k ↦ latticeAverage 0 n j (fun y ↦ powerRankOne p (U ω y) l k)
    let H₂ (ω : Ω) : Mat d := fun l k ↦ latticeAverage 0 i j (fun z ↦
      latticeAverage z n i (fun y ↦ powerRankOne p (V ω z y) l k))
    let P (F : Ω → Vec d → Vec d → Vec d) := ∫⁻ ω,
      ENNReal.ofReal (latticeAverage 0 i j (fun z ↦ latticeAverage z n i (fun y ↦ vecNorm (F ω z y) ^ p))) ∂μ
    (∫⁻ ω, ENNReal.ofReal ‖H₁ ω - H₂ ω‖ ∂μ) ≤
      ENNReal.ofReal p * P (fun ω z y ↦ U ω y - V ω z y) ^ (1 / p) *
        (P (fun ω _ y ↦ U ω y) ^ (1 - 1 / p) + P V ^ (1 - 1 / p)) := by
  intro H₁ H₂ P
  let α := cellIndex d i j
  let β := cellIndex d n i
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d i j).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hij]
    positivity)
  have hβ : β.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d n i).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hni]
    positivity)
  let := hα.fintype
  let := hβ.fintype
  let z (a : α) : Vec d := (3 : ℝ) ^ i • fun l ↦ (a.val l : ℝ)
  let y (a : α) (b : β) : Vec d := z a + (3 : ℝ) ^ n • fun l ↦ (b.val l : ℝ)
  have hav (f : Vec d → Vec d → ℝ) :
      latticeAverage 0 i j (fun z ↦ latticeAverage z n i (f z)) =
      (Fintype.card (α × β) : ℝ)⁻¹ * ∑ a : α × β, f (z a.1) (y a.1 a.2) := by
    simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      div_eq_inv_mul, zero_add, Fintype.card_prod, Nat.cast_mul, Set.fintypeCard_eq_ncard,
      α, β, Fintype.sum_prod_type, z, y, ← Finset.mul_sum]
    simp only [← mul_assoc, ← one_div, one_div_mul_one_div]
  let X (s : α × β) (ω : Ω) := U ω (y s.1 s.2)
  let Y (s : α × β) (ω : Ω) := V ω (z s.1) (y s.1 s.2)
  have hcomp := norm_matrix_grid_difference_le μ hp X Y
    (fun s ↦ hU s.1.val s.1.property s.2.val s.2.property)
    (fun s ↦ hV s.1.val s.1.property s.2.val s.2.property)
  have hA (ω : Ω) : H₁ ω - H₂ ω = (Fintype.card (α × β) : ℝ)⁻¹ •
      ∑ a : α × β, (powerRankOne p (X a ω) - powerRankOne p (Y a ω)) := by
    ext l k
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hX₁ : H₁ ω l k = (Fintype.card (α × β) : ℝ)⁻¹ *
        ∑ a : α × β, powerRankOne p (X a ω) l k :=
      (band_latticeAverage_partition hni hij (fun y ↦ powerRankOne p (U ω y) l k)).trans
        (hav (fun _ y ↦ powerRankOne p (U ω y) l k))
    have hY₂ : H₂ ω l k = (Fintype.card (α × β) : ℝ)⁻¹ *
        ∑ a : α × β, powerRankOne p (Y a ω) l k :=
      hav (fun z y ↦ powerRankOne p (V ω z y) l k)
    rw [hX₁, hY₂]
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
  unfold P
  simp_rw [hA, hav]
  exact hcomp


/-- A point on a lower readout grid is in both interior cubes and on the fine lattice. -/
theorem band_grid_interior {d : ℕ} {n i j : ℤ}
    (hni : n ≤ i) (hij : i ≤ j) {a b : Fin d → ℤ}
    (ha : a ∈ cellIndex d i j) (hb : b ∈ cellIndex d n i) :
    let z := triadicLatticePoint i a
    let y := z + triadicLatticePoint n b
    y ∈ cube z i ∧ y ∈ cube 0 j ∧ y ∈ Set.range (triadicLatticePoint n) := by
  intro z y
  have hy : y ∈ cube z i := by
    change z + triadicLatticePoint n b ∈ cube z i
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
    exact hb
  have hrange : y ∈ Set.range (triadicLatticePoint n) := by
    rw [← Prelim.range_latticePoint_add_eq hni a]
    exact ⟨b, rfl⟩
  have hgrid := (Prelim.cube_grid_partition hni hij (0 : Vec d)
    (1 : Matrix.orthogonalGroup (Fin d) ℝ)).1
  have hrot (x : Vec d) (s : ℤ) : rotCube (1 : Mat d) x s = cube x s := by
    rw [rotCube, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec, Set.image_id]
  have hr : ((1 : Matrix.orthogonalGroup (Fin d) ℝ).1 : Mat d) = 1 := rfl
  simp only [hr, hrot, show matVecMul (1 : Mat d) = id from funext Matrix.one_mulVec,
    id_eq, zero_add] at hgrid
  exact ⟨hy, (Set.ext_iff.mp hgrid y).mpr (Set.mem_iUnion₂.2 ⟨a, ha, hrange, hy⟩) |>.2, hrange⟩

private theorem band_average_same_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} {i j : ℤ} (hij : i ≤ j) (F : Vec d → Ω → ℝ)
    (hF : ∀ a ∈ cellIndex d i j, Measurable (F (triadicLatticePoint i a)))
    (hn : ∀ a ∈ cellIndex d i j, ∀ ω, 0 ≤ F (triadicLatticePoint i a) ω)
    (R : ℝ≥0∞) (hR : ∀ a ∈ cellIndex d i j,
      (∫⁻ ω, ENNReal.ofReal (F (triadicLatticePoint i a) ω) ∂μ) = R) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage 0 i j (fun z ↦ F z ω)) ∂μ) = R := by
  let α := cellIndex d i j
  have hα : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d i j).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hij]; positivity)
  have hc : α.ncard ≠ 0 := by
    change (cellIndex d i j).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hij]; positivity
  let := hα.fintype
  let f (a : α) := F (triadicLatticePoint i a.val)
  have he (ω : Ω) : latticeAverage 0 i j (fun z ↦ F z ω) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a, f a ω := by
    simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      div_eq_inv_mul, zero_add, Set.fintypeCard_eq_ncard, α, f]
    rfl
  have hf (ω : Ω) : ENNReal.ofReal (latticeAverage 0 i j (fun z ↦ F z ω)) =
      ENNReal.ofReal (Fintype.card α : ℝ)⁻¹ * ∑ a, ENNReal.ofReal (f a ω) := by
    rw [he, ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card α : ℝ)⁻¹)]
    congr 1
    exact ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hn a.val a.property ω)
  simp_rw [hf]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' Finset.univ (f := fun a ω ↦ ENNReal.ofReal (f a ω))
      (fun a _ ↦ ((hF a.val a.property).ennreal_ofReal).aemeasurable)]
  simp_rw [show ∀ a : α, (∫⁻ ω, ENNReal.ofReal (f a ω) ∂μ) = R from
      fun a ↦ hR a.val a.property, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast (Fintype.card α), ← ENNReal.ofReal_mul (by positivity)]
  have hc' : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Set.fintypeCard_eq_ncard α ▸ hc)
  rw [inv_mul_cancel₀ hc', ENNReal.ofReal_one, one_mul]


/-- Equation (8.39). The mean norm of the fine observation matrix minus the average of the
comparison cell matrices is bounded by the observation moment. -/
theorem cell_matrix_comparison_of_inputs (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (C₁ cstar : ℝ) (hC₁ : 1 ≤ C₁)
    (l_obs :
      let completedShellRestrictionSigma (M : ABKModel d) (L : ℤ) (U : Set (Vec d)) :=
        (⨆ k ≤ L, ⨆ x ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x)
          inferInstance) ⊔ MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      let observationNeighborhood (y : Vec d) (n : ℤ) :=
        {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
      ∃ C : ℝ, 0 < C ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2)),
      Measurable (observationVector M n e' none z m y) ∧
      @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
        (observationVector M n e' none z m y) ∧
      (Book.Ch02.vecNorm e' = 1 →
        observationNeighborhood y n ⊆ cube z (m - 1) ∧
        ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
        let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
          observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
        Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
      (∀ (M : ABKModel d) (γ cstar : ℝ)
      (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
      (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
      (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
      observationMoment M n e' none p m z =
        ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
      (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
        C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
      ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
      (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
      y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
      ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
      υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
      (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
      Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
      ∀ q : ℝ, 1 ≤ q →
      let K := observationNeighborhood y n
      let yυ := y + (3 : ℝ) ^ n • υ
      max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
        (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
          ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    (e_obs_moment : ∀ (d : ℕ) (γ cstar : ℝ) (M : ABKModel d)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (_hm : n + 2 ≤ m) (p : ℝ) (_hp : 2 ≤ p)
    (_hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ))
    (e' : Vec d) (_he' : Book.Ch02.vecNorm e' = 1)
    (obs : Observation d n)
    (z : Fin d → ℤ),
    observationMoment M n e' obs p m z = observationMoment M n e' obs p m 0 ∧
    (∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      observationMoment M n e' none p m z = structureFunction M n e e' p m))
    (observation_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
        let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
        ∀ a ∈ cellIndex d (j - 2) (L' - 2), ∀ ξ : Vec d, vecNorm ξ = 1 →
        let z : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a i : ℝ)
        let F (ω : ℤ → ShellField d) := latticeAverage z n (j - 2) (fun y ↦
          |vecDot (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ξ| ^ p)
        AEMeasurable F M.P.toMeasure ∧
        (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p)) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
      let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
      let H (z : Vec d) (m : ℤ) (ω : ℤ → ShellField d) : Mat d := fun l i ↦
        latticeAverage z n (m - 2) (fun y ↦ powerRankOne p (observationVector M n e' obs z m y ω) l i)
      let A (ω : ℤ → ShellField d) : Mat d := fun l i ↦
        latticeAverage 0 (j - 2) (L' - 2) (fun z ↦ H z j ω l i)
      (∫⁻ ω, ENNReal.ofReal ‖H 0 L' ω - A ω‖ ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C * p ^ (3 / 2 : ℝ) * (p + (h : ℝ)) * Real.sqrt γ) * S L' := by
  obtain ⟨C₀, C, γ₁, hC₀, hC, hγ₁, hγ₁', hvector⟩ :=
    vector_observation_comparison_of_inputs d J hd hJ C₁ cstar hC₁ observation_comparison
  obtain ⟨γ₂, hγ₂, hgap⟩ := Maximal.exists_fluctuation_scale_gap C₁ hC₁
  obtain ⟨_, _, hobs, _⟩ := l_obs
  refine ⟨C₀, 3 * C, min γ₁ γ₂, hC₀, by positivity, lt_min hγ₁ hγ₂,
    (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' j H A
  have hC₀' : 256 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hγC₀ : γ ≤ C₀⁻¹ := (hγmax.trans (min_le_left _ _)).trans hγ₁'
  have hγlt : γ < 1 := hγC₀.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hh : 0 < h :=
    Int.ceil_pos.2 (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγlt).ne))
  have hhR : 0 < (h : ℝ) := Int.cast_pos.2 hh
  have hprange : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hpos := mul_pos hγ hhR
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
      ← one_div, le_div_iff₀ (Real.sqrt_pos.2 hpos)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hpos.le, ← mul_assoc, one_pow]
    exact hrange.trans (inv_le_one_of_one_le₀ (by linarith))
  have hg := hgap γ p C₀ n g₀ J k hC₀ hJ hk hγ (hγmax.trans (min_le_right _ _)) hγC₀ hp hrange hg₀ hg₁
  have hLj : h ≤ L' - j := hg.2.1
  have hj : n + 2 ≤ j := le_max_left _ _
  have hn : n ≤ j - 2 := by omega
  have hji : j - 2 ≤ L' - 2 := by omega
  have hL : n + 2 ≤ L' := by omega
  let i := k - 1 - J
  have hi : L' = ladderScale g₀ h i := by
    have hicast : (i : ℤ) = (k : ℤ) - 1 - (J : ℤ) := by
      dsimp only [i]
      rw [Nat.cast_sub (by omega : J ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    dsimp only [L', ladderScale]
    rw [hicast]
    ring
  have hSj : S j ≤ 2 * S L' := by
    rw [hi]
    rcases hg.1 with hbase | ⟨a, ha, hra⟩
    · exact (show j = n + 2 from hbase) ▸
        (le_max_left _ _).trans (hist.2 i i le_rfl (by dsimp only [i]; omega)).1
    · have hja : j = ladderScale g₀ h a := hra
      rw [hja]
      exact (le_max_right _ _).trans (hist.2 a i ha (by dsimp only [i]; omega)).1
  let U (ω : ℤ → ShellField d) (y : Vec d) := observationVector M n e' obs 0 L' y ω
  let V (ω : ℤ → ShellField d) (z y : Vec d) := observationVector M n e' obs z j y ω
  have hm (m : ℤ) (z y : Vec d) (hm : n + 2 ≤ m)
      (hz : z ∈ Set.range (triadicLatticePoint (m - 2)))
      (hy : y ∈ Set.range (triadicLatticePoint n)) (hyz : y ∈ cube z (m - 2)) :
      Measurable (observationVector M n e' obs z m y) := by
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hy
    have ho := hobs M γ cstar hM n m z y e' hm ⟨a, ha.symm⟩ ⟨b, hb.symm⟩ hyz
    cases obs with
    | none => exact ho.1
    | some rv =>
      let F (t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0}) :=
        observationVector M n e' (some ⟨(rv.val.1, t.2.1), rv.property.1, rv.property.2.1,
          t.2.2⟩) z m y t.1
      have hF : Measurable F := ((ho.2.2 he').2 rv.val.1 ⟨rv.property.1, rv.property.2.1⟩).1
      let v : {v : Vec d // v ∈ cube 0 0} := ⟨rv.val.2, rv.property.2.2⟩
      have hEq : (fun ω : ℤ → ShellField d ↦ F (ω, v)) =
          observationVector M n e' (some rv) z m y := by
        rcases rv with ⟨⟨r, v⟩, hr⟩
        rfl
      rw [← hEq]
      exact hF.comp (measurable_id.prodMk measurable_const)
  have hzero (m : ℤ) : triadicLatticePoint (d := d) m 0 = 0 := by
    change (3 : ℝ) ^ m • (fun l : Fin d ↦ ((0 : Fin d → ℤ) l : ℝ)) = 0
    simp only [Pi.zero_apply, Int.cast_zero]
    exact smul_zero _
  have hU (a) (ha : a ∈ cellIndex d (j - 2) (L' - 2)) (b) (hb : b ∈ cellIndex d n (j - 2)) :=
    let g := band_grid_interior hn hji ha hb
    hm L' 0 _ hL ⟨0, hzero _⟩ g.2.2 g.2.1
  have hV (a) (ha : a ∈ cellIndex d (j - 2) (L' - 2)) (b) (hb : b ∈ cellIndex d n (j - 2)) :=
    let g := band_grid_interior hn hji ha hb
    hm j _ _ hj ⟨a, rfl⟩ g.2.2 g.1
  have hcomp := band_matrix_grid_holder M.P.toMeasure hn hji p hp U V hU hV
  let P (F : (ℤ → ShellField d) → Vec d → Vec d → Vec d) :=
    ∫⁻ ω, ENNReal.ofReal (latticeAverage 0 (j - 2) (L' - 2) (fun z ↦
      latticeAverage z n (j - 2) (fun y ↦ vecNorm (F ω z y) ^ p))) ∂M.P.toMeasure
  have hPU : P (fun ω _ y ↦ U ω y) = S L' := by
    dsimp only [P, S, observationMoment, U]
    change _ = ∫⁻ ω, ENNReal.ofReal (latticeAverage (triadicLatticePoint (L' - 2) 0) n (L' - 2)
      (fun y ↦ vecNorm (observationVector M n e' obs (triadicLatticePoint (L' - 2) 0) L' y ω) ^ p))
      ∂M.P.toMeasure
    simp_rw [hzero, ← band_latticeAverage_partition hn hji]
  have hPV : P V = S j := by
    apply band_average_same_lintegral M.P.toMeasure hji
    · intro a ha
      let β := cellIndex d n (j - 2)
      have hβ : β.Finite := Set.finite_of_ncard_ne_zero (by
        change (cellIndex d n (j - 2)).ncard ≠ 0
        rw [Prelim.ncard_cellIndex hn]; positivity)
      let := hβ.fintype
      simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
        div_eq_inv_mul]
      have hv : Measurable (vecNorm (d := d)) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
      exact (Finset.measurable_sum _ fun b _ ↦
        (hv.comp (hV a ha b.val b.property)).pow_const _).const_mul _
    · intro a _ ω
      unfold latticeAverage
      rw [← finsum_subtype_eq_finsum_cond]
      exact div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
    · intro a _
      exact (e_obs_moment d γ cstar M hM hR n j hj p hp hprange e' he' obs a).1
  have hD : P (fun ω z y ↦ U ω y - V ω z y) ^ (1 / p) ≤
      ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p) :=
    hvector γ hγ (hγmax.trans (min_le_left _ _)) p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist
  have hp₀ : 0 ≤ p := by linarith
  have hq : 0 ≤ 1 - 1 / p :=
    sub_nonneg.mpr ((div_le_one (by linarith : 0 < p)).mpr (by linarith))
  have hq₁ : 1 - 1 / p ≤ 1 := sub_le_self _ (by positivity)
  have hhpow : S j ^ (1 - 1 / p) ≤ 2 * S L' ^ (1 - 1 / p) := by
    calc
      _ ≤ (2 * S L') ^ (1 - 1 / p) := ENNReal.rpow_le_rpow hSj hq
      _ = (2 : ℝ≥0∞) ^ (1 - 1 / p) * S L' ^ (1 - 1 / p) := ENNReal.mul_rpow_of_nonneg _ _ hq
      _ ≤ _ := mul_le_mul' ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hq₁).trans_eq
        (ENNReal.rpow_one 2)) le_rfl
  change _ ≤ ENNReal.ofReal ((3 * C) * p ^ (3 / 2 : ℝ) * (p + (h : ℝ)) * Real.sqrt γ) * S L'
  calc
    _ ≤ ENNReal.ofReal p * P (fun ω z y ↦ U ω y - V ω z y) ^ (1 / p) *
        (P (fun ω _ y ↦ U ω y) ^ (1 - 1 / p) + P V ^ (1 - 1 / p)) := hcomp
    _ ≤ ENNReal.ofReal p * (ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p)) *
        (3 * S L' ^ (1 - 1 / p)) := by
      rw [hPU, hPV]
      refine mul_le_mul' (mul_le_mul' le_rfl hD) ((add_le_add_right hhpow _).trans_eq ?_)
      ring
    _ = _ := by
      have hrs : S L' ^ (1 / p) * S L' ^ (1 - 1 / p) = S L' := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hq, show 1 / p + (1 - 1 / p) = 1 by ring,
          ENNReal.rpow_one]
      calc
        _ = (ENNReal.ofReal (3 : ℝ) * ENNReal.ofReal p *
            ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ))) *
            (S L' ^ (1 / p) * S L' ^ (1 - 1 / p)) := by
          rw [show ENNReal.ofReal (3 : ℝ) = 3 by norm_num]
          ac_rfl
        _ = _ := by
          rw [hrs, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * p)]
          congr 2
          rw [Real.sqrt_mul hp₀, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add (by linarith : 0 < p), Real.rpow_one]
          ring

end

end AZCondensed.Slopes
