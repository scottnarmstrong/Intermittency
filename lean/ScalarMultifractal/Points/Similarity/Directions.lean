module

public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Points.Similarity.OneScale
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Projections.Face
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Measure.Prod
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Frozen.slopeEnergyMeasure_apply
import ScalarMultifractal.Points.Similarity.Neighbours
import ScalarMultifractal.Pressure.Energy.Average

/-!
# The trace and the directions

Source: `sections/08-points.tex:41` (proof of Proposition 8.1: "for `τ` their sums over the coordinates"). The
averages `E_N`, `G_N`, `J_N` of `τ` are comparable, up to the factor `d`, with the sums over the coordinate directions
of the corresponding averages of one direction; for `μ_ξ` they are those of the direction `ξ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField QuenchedIntermittency
open MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The averages over the cells of `A_*`. -/
private noncomputable def avg (F : (Fin d → ℤ) → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  (∑ z ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset, F z) / ((finite_cellIndex d (-(N : ℤ)) (-2)).toFinset.card : ℝ≥0∞)

private theorem avg_mono {F G : (Fin d → ℤ) → ℝ≥0∞} (h : ∀ z, F z ≤ G z) (N : ℕ) : avg F N ≤ avg G N :=
  ENNReal.div_le_div_right (Finset.sum_le_sum fun z _ ↦ h z) _

private theorem avg_sum {ι : Type*} [Fintype ι] (F : ι → (Fin d → ℤ) → ℝ≥0∞) (N : ℕ) :
    avg (fun z ↦ ∑ i, F i z) N = ∑ i, avg (F i) N := by
  simp only [avg, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

private theorem avg_const_mul (c : ℝ≥0∞) (F : (Fin d → ℤ) → ℝ≥0∞) (N : ℕ) : avg (fun z ↦ c * F z) N = c * avg F N := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

/-- A power of order at most one of a sum is comparable with the sum of the powers. -/
private theorem sum_rpow_le {ι : Type*} [Fintype ι] (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) :
    ∑ i, f i ^ q ≤ Fintype.card ι * (∑ i, f i) ^ q := by
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ENNReal.rpow_le_rpow
    (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)) hq.le).trans_eq ?_
  rw [nsmul_eq_mul, Finset.card_univ]

private theorem cellDensityAvg_eq (f : Set (Vec d) → ℝ≥0∞) {q : ℝ} (hq : 0 < q) {N : ℕ} (h : -(N : ℤ) ≤ -2) :
    cellDensityAvg f q hq 0 (-2) (-(N : ℤ)) h =
      avg (fun z ↦ (f (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) N := by
  exact cellDensityAvg_eq_sum f hq h

/-- The increments of a function with values in a normed group on the enlarged cell `9Q`. -/
private noncomputable def pairCell {E : Type*} [NormedAddCommGroup E] (u : Vec d → E) (p : ℝ) (N : ℕ) (z : Fin d → ℤ) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * p)) * ((volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)))⁻¹ *
    ((volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2)))⁻¹ * ∫⁻ x in cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2),
      ∫⁻ x' in cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2), ENNReal.ofReal ‖u x - u x'‖ ^ p))

private theorem pairIncrementAvg_eq {E : Type*} [NormedAddCommGroup E] (u : Vec d → E) {p : ℝ} (hp : 0 < p) {N : ℕ}
    (hN : 2 ≤ (N : ℤ)) : pairIncrementAvg u p hp N hN = avg (pairCell u p N) N := by
  have h3 : ((3 : ℝ) ^ (2 - (N : ℤ))) ^ p = ((3 : ℝ) ^ (((N : ℝ) - 2) * p))⁻¹ := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  have e (t : ℝ) (ht : 0 ≤ t) : ENNReal.ofReal (t ^ p / ((3 : ℝ) ^ (2 - (N : ℤ))) ^ p) =
      ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * p)) * ENNReal.ofReal t ^ p := by
    rw [h3, div_inv_eq_mul, mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg ht hp.le]
  rw [pairIncrementAvg, avg]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [e _ (norm_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [pairCell, show 2 - (N : ℤ) = -(N : ℤ) + 2 by ring]
  ring

private theorem pairAvg_eq (u : Vec d → ℝ) (p : ℝ) (N : ℕ) : pairAvg u p N = avg (pairCell u p N) N := rfl

/-- The increments of a vector-valued function and of its components, on one cell. -/
private theorem pairCell_toLp {u : Fin d → Vec d → ℝ} (hu : ∀ a, Continuous (u a)) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (N : ℕ) (z : Fin d → ℤ) :
    pairCell (fun x ↦ (WithLp.toLp 2 fun a ↦ u a x : EuclideanSpace ℝ (Fin d))) p N z ≤ ∑ a, pairCell (u a) p N z ∧
    ∑ a, pairCell (u a) p N z ≤ d * pairCell (fun x ↦ (WithLp.toLp 2 fun a ↦ u a x : EuclideanSpace ℝ (Fin d))) p N z := by
  have e (x x' : Vec d) : ENNReal.ofReal ‖(WithLp.toLp 2 fun a ↦ u a x : EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 fun a ↦ u a x'‖ ^ p = (∑ a, ENNReal.ofReal ‖u a x - u a x'‖ ^ (2 : ℝ)) ^ (p / 2) := by
    have h1 : ENNReal.ofReal ‖(WithLp.toLp 2 fun a ↦ u a x : EuclideanSpace ℝ (Fin d)) - WithLp.toLp 2 fun a ↦ u a x'‖ ^
        (2 : ℝ) = ∑ a, ENNReal.ofReal ‖u a x - u a x'‖ ^ (2 : ℝ) := by
      simp only [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by positivity]
      rfl
    rw [← h1, ← ENNReal.rpow_mul]
    congr 1
    ring
  have e' (t : ℝ≥0∞) : (t ^ (2 : ℝ)) ^ (p / 2) = t ^ p := by
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hm (a : Fin d) : Measurable fun x : Vec d × Vec d ↦ ENNReal.ofReal ‖u a x.1 - u a x.2‖ ^ p := by
    have := hu a
    have h : Continuous fun x : Vec d × Vec d ↦ ‖u a x.1 - u a x.2‖ := by fun_prop
    exact h.measurable.ennreal_ofReal.pow_const p
  set Q := cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + 2) with hQ
  have hsum : ∑ a, pairCell (u a) p N z = ENNReal.ofReal ((3 : ℝ) ^ (((N : ℝ) - 2) * p)) * ((volume Q)⁻¹ *
      ((volume Q)⁻¹ * ∫⁻ x in Q, ∫⁻ x' in Q, ∑ a, ENNReal.ofReal ‖u a x - u a x'‖ ^ p)) := by
    simp only [pairCell, ← Finset.mul_sum, ← hQ]
    rw [← lintegral_finsetSum _ fun a _ ↦ (hm a).lintegral_prod_right']
    congr 4
    funext x
    exact (lintegral_finsetSum _ fun a _ ↦ (hm a).comp measurable_prodMk_left).symm
  constructor
  · rw [hsum, pairCell, ← hQ]
    gcongr with x x'
    rw [e]
    exact (rpow_sum_le _ _ (by positivity) (by linarith)).trans_eq (Finset.sum_congr rfl fun a _ ↦ e' _)
  · refine (Finset.sum_le_card_nsmul _ _ (pairCell (fun x ↦ (WithLp.toLp 2 fun a ↦ u a x :
      EuclideanSpace ℝ (Fin d))) p N z) fun a _ ↦ ?_).trans_eq (by simp)
    rw [pairCell, pairCell, ← hQ]
    gcongr with x x'
    exact PiLp.norm_apply_le ((WithLp.toLp 2 fun a ↦ u a x : EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 fun a ↦ u a x') a

/-- The Frobenius norm of a matrix and the images of the coordinate vectors. -/
private theorem frobNorm_rpow_eq (B : Mat d) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (frobNorm B ^ p) = (∑ a, ENNReal.ofReal (vecNormSq (matVecMul B (Pi.single a 1)))) ^ (p / 2) := by
  have h : frobNorm B ^ 2 = ∑ a, vecNormSq (matVecMul B (Pi.single a 1)) := by
    rw [frobNorm_sq_eq_sum_entries, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [vecNormSq, vecDot, matVecMul, Pi.single_apply, sq]
  have h0 := frobNorm_nonneg B
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ vecNormSq_nonneg _, ← h,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 2
  push_cast
  ring

private theorem vecNorm_rpow_eq (v : Vec d) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (vecNorm v ^ p) = ENNReal.ofReal (vecNormSq v) ^ (p / 2) := by
  have h0 := vecNorm_nonneg v
  rw [← vecNorm_sq_eq_vecNormSq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul h0]
  congr 2
  push_cast
  ring

private theorem coord_quadratic (B : Mat d) (a : Fin d) :
    vecDot (Pi.single a 1) (matVecMul B (Pi.single a 1)) = B a a := by
  simp [vecDot, matVecMul, Pi.single_apply]

/-- The mass of `τ` on a cell is the sum of the masses in the coordinate directions. -/
private theorem energyCellMass_none_eq {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E) :
    energyCellMass none A E = ∑ a, slopeEnergyMeasure (Pi.single a 1) A E := by
  simp only [slopeEnergyMeasure_apply hA _ hE, coord_quadratic]
  exact ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (hA E hE).diag_nonneg

/-- Averages of a power of a sum. -/
private theorem avg_rpow_sum_le {ι : Type*} [Fintype ι] (F : ι → (Fin d → ℤ) → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (N : ℕ) : avg (fun z ↦ (∑ i, F i z) ^ q) N ≤ ∑ i, avg (fun z ↦ F i z ^ q) N ∧
      ∑ i, avg (fun z ↦ F i z ^ q) N ≤ Fintype.card ι * avg (fun z ↦ (∑ i, F i z) ^ q) N := by
  rw [← avg_sum, ← avg_const_mul]
  exact ⟨avg_mono (fun z ↦ rpow_sum_le _ _ hq hq1) N, avg_mono (fun z ↦ sum_rpow_le _ hq) N⟩

private theorem mass_none {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {q : ℝ}
    (hq : 0 < q) {N : ℕ} (h : -(N : ℤ) ≤ -2) :
    cellDensityAvg (energyCellMass none A) q hq 0 (-2) (-(N : ℤ)) h = avg (fun z ↦ (∑ a : Fin d,
      slopeEnergyMeasure (Pi.single a 1) A (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) /
        volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) ^ q) N := by
  rw [cellDensityAvg_eq]
  congr 1
  funext z
  rw [energyCellMass_none_eq hA (measurableSet_cube _ _)]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem mass_some {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (ξ : {ξ : Vec d // vecNorm ξ = 1}) {q : ℝ} (hq : 0 < q) {N : ℕ} (h : -(N : ℤ) ≤ -2) :
    cellDensityAvg (energyCellMass (some ξ) A) q hq 0 (-2) (-(N : ℤ)) h = massAvg (slopeEnergyMeasure ξ.1 A) q N := by
  rw [cellDensityAvg_eq]
  refine congrArg (fun F ↦ avg F N) (funext fun z ↦ ?_)
  rw [slopeEnergyMeasure_apply hA ξ.1 (measurableSet_cube _ _)]
  rfl

/-- An average over the cells of a function of the cell matrices. -/
private theorem ofReal_cellAvg_eq_avg [NeZero d] {ω : ℤ → ShellField d} {f : Mat d → ℝ} (hf : ∀ B, 0 ≤ f B) {N : ℕ}
    (hN : 2 ≤ (N : ℤ)) {F : (Fin d → ℤ) → ℝ≥0∞}
    (h : ∀ y, ENNReal.ofReal (f (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) = F y) :
    ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
      f (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) = avg F N := by
  have hN' : -(N : ℤ) ≤ -2 := by omega
  rw [Pressure.Energy.ofReal_cellAvg_cellIndex hN' (g := fun y ↦ f (inviscidCellMatrix 0
    (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) fun y ↦ hf _, card_cubeCells_eq, avg]
  simp only [h]

private theorem grad_some [NeZero d] {ω : ℤ → ShellField d} (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    (ξ : {ξ : Vec d // vecNorm ξ = 1}) {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 2 ≤ (N : ℤ)) :
    cellGradientAvg (some ξ) p hp N hN ω = gradAvg (inviscidSolution 0 ξ.1 ω) (p / 2) N :=
  ofReal_cellAvg_eq_avg (f := fun B ↦ vecNorm (matVecMul B ξ.1) ^ p)
    (fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) p) hN fun y ↦ by
      rw [vecNorm_rpow_eq _ hp,
        exosc_faceGrad_inviscid ξ.1 (exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) hlin ξ.1)]

private theorem grad_none [NeZero d] {ω : ℤ → ShellField d} (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 2 ≤ (N : ℤ)) :
    cellGradientAvg none p hp N hN ω = avg (fun z ↦ (∑ a : Fin d, ENNReal.ofReal (vecNormSq (cubeFaceGrad
      (latticePt (-(N : ℤ)) z) (-(N : ℤ)) (inviscidSolution 0 (Pi.single a 1) ω)))) ^ (p / 2)) N :=
  ofReal_cellAvg_eq_avg (f := fun B ↦ frobNorm B ^ p) (fun _ ↦ Real.rpow_nonneg (frobNorm_nonneg _) p) hN fun y ↦ by
    simp only [frobNorm_rpow_eq _ hp,
      exosc_faceGrad_inviscid _ (exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) hlin _)]

/-- The three comparisons between the averages for `s` and those of the directions `e i`. -/
private def Comparable [NeZero d] {ι : Type} [Fintype ι] (e : ι → {ξ : Vec d // vecNorm ξ = 1}) (E G J : ℝ≥0∞)
    (A : VectorMeasure (Vec d) (Mat d)) (ω : ℤ → ShellField d) (p : ℝ) (N : ℕ) : Prop :=
  (E ≤ ∑ i, massAvg (slopeEnergyMeasure (e i).1 A) (p / 2) N ∧
    ∑ i, massAvg (slopeEnergyMeasure (e i).1 A) (p / 2) N ≤ d * E) ∧
  (G ≤ ∑ i, gradAvg (inviscidSolution 0 (e i).1 ω) (p / 2) N ∧
    ∑ i, gradAvg (inviscidSolution 0 (e i).1 ω) (p / 2) N ≤ d * G) ∧
  J ≤ ∑ i, pairAvg (inviscidSolution 0 (e i).1 ω) p N ∧ ∑ i, pairAvg (inviscidSolution 0 (e i).1 ω) p N ≤ d * J

private theorem comparable_some [NeZero d] {A : VectorMeasure (Vec d) (Mat d)} {ω : ℤ → ShellField d}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    (ξ : {ξ : Vec d // vecNorm ξ = 1}) {p : ℝ} (hp : 0 < p) (hq : 0 < p / 2) {N : ℕ} (hN : 2 ≤ (N : ℤ))
    (hN' : -(N : ℤ) ≤ -2) :
    Comparable (fun _ : Unit ↦ ξ) (cellDensityAvg (energyCellMass (some ξ) A) (p / 2) hq 0 (-2) (-(N : ℤ)) hN')
      (cellGradientAvg (some ξ) p hp N hN ω) (cellIncrementAvg (some ξ) p hp N hN ω) A ω p N := by
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast NeZero.one_le
  have e3 : cellIncrementAvg (some ξ) p hp N hN ω = pairAvg (inviscidSolution 0 ξ.1 ω) p N :=
    pairIncrementAvg_eq _ hp hN
  rw [mass_some hA, grad_some hlin, e3]
  simp only [Comparable, Finset.univ_unique, Finset.sum_singleton]
  exact ⟨⟨le_rfl, le_mul_of_one_le_left' hd1⟩, ⟨le_rfl, le_mul_of_one_le_left' hd1⟩, le_rfl, le_mul_of_one_le_left' hd1⟩

private theorem comparable_none [NeZero d] {A : VectorMeasure (Vec d) (Mat d)} {ω : ℤ → ShellField d}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (hlin : ∀ (a b : ℝ) (ξ η : Vec d),
      inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω)
    {p : ℝ} (hp : 0 < p) (hq : 0 < p / 2) (hp1 : p ≤ 1) {N : ℕ} (hN : 2 ≤ (N : ℤ)) (hN' : -(N : ℤ) ≤ -2) :
    Comparable (fun a : Fin d ↦ ⟨Pi.single a 1, bkrem_vecNorm_single a⟩)
      (cellDensityAvg (energyCellMass none A) (p / 2) hq 0 (-2) (-(N : ℤ)) hN')
      (cellGradientAvg none p hp N hN ω) (cellIncrementAvg none p hp N hN ω) A ω p N := by
  have h1 := avg_rpow_sum_le (fun (a : Fin d) z ↦ slopeEnergyMeasure (Pi.single a 1) A
    (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) z) (-(N : ℤ)))) hq (by linarith) N
  have h2 := avg_rpow_sum_le (fun (a : Fin d) z ↦ ENNReal.ofReal (vecNormSq (cubeFaceGrad
      (latticePt (-(N : ℤ)) z) (-(N : ℤ)) (inviscidSolution 0 (Pi.single a 1) ω)))) hq (by linarith) N
  have h3 := fun z ↦ pairCell_toLp (u := fun a ↦ inviscidSolution 0 (Pi.single a 1) ω)
    (fun a ↦ continuous_inviscidSolution 0 _ ω) hp hp1 N z
  have e3 : cellIncrementAvg none p hp N hN ω = avg (pairCell (fun x ↦ (WithLp.toLp 2 fun a : Fin d ↦
      inviscidSolution 0 (Pi.single a 1) ω x : EuclideanSpace ℝ (Fin d))) p N) N := pairIncrementAvg_eq _ hp hN
  rw [Fintype.card_fin] at h1 h2
  rw [mass_none hA, grad_none hlin, e3]
  refine ⟨h1, h2, ?_⟩
  simp only [pairAvg_eq, ← avg_sum, ← avg_const_mul]
  exact ⟨avg_mono (fun z ↦ (h3 z).1) N, avg_mono (fun z ↦ (h3 z).2) N⟩

/-- **The averages of `τ` and of `μ_ξ` in terms of finitely many directions.** -/
theorem exists_directions [NeZero d] (s : Option {ξ : Vec d // vecNorm ξ = 1}) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → {ξ : Vec d // vecNorm ξ = 1}),
      ∀ {A : VectorMeasure (Vec d) (Mat d)} {ω : ℤ → ShellField d}, (∀ E, MeasurableSet E → (A E).PosSemidef) →
      (∀ (a b : ℝ) (ξ η : Vec d),
        inviscidSolution 0 (a • ξ + b • η) ω = a • inviscidSolution 0 ξ ω + b • inviscidSolution 0 η ω) →
      ∀ (p : ℝ) (hp : 0 < p) (hq : 0 < p / 2), p ≤ 1 → ∀ (N : ℕ) (hN : 2 ≤ (N : ℤ)) (hN' : -(N : ℤ) ≤ -2),
        (cellDensityAvg (energyCellMass s A) (p / 2) hq 0 (-2) (-(N : ℤ)) hN' ≤
            ∑ i, massAvg (slopeEnergyMeasure (e i).1 A) (p / 2) N ∧
          ∑ i, massAvg (slopeEnergyMeasure (e i).1 A) (p / 2) N ≤
            d * cellDensityAvg (energyCellMass s A) (p / 2) hq 0 (-2) (-(N : ℤ)) hN') ∧
        (cellGradientAvg s p hp N hN ω ≤ ∑ i, gradAvg (inviscidSolution 0 (e i).1 ω) (p / 2) N ∧
          ∑ i, gradAvg (inviscidSolution 0 (e i).1 ω) (p / 2) N ≤ d * cellGradientAvg s p hp N hN ω) ∧
        cellIncrementAvg s p hp N hN ω ≤ ∑ i, pairAvg (inviscidSolution 0 (e i).1 ω) p N ∧
          ∑ i, pairAvg (inviscidSolution 0 (e i).1 ω) p N ≤ d * cellIncrementAvg s p hp N hN ω := by
  cases s with
  | some ξ => exact ⟨Unit, inferInstance, fun _ ↦ ξ, fun hA hlin p hp hq _ N hN hN' ↦ comparable_some hA hlin ξ hp hq hN hN'⟩
  | none => exact ⟨Fin d, inferInstance, _, fun hA hlin p hp hq hp1 N hN hN' ↦ comparable_none hA hlin hp hq hp1 hN hN'⟩

end ScalarMultifractal.Points
