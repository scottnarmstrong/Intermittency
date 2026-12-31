module

public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Thin.Rates.Lower
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Projections.Face
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Points.Similarity.Neighbours

/-! # The averages `E_N`, `G_N`, `J_N` in terms of slopes (Theorem 3.14)

Source: `sections/09-thin.tex`, proof of Theorem 3.14: "the scalar and the vector case". The averages for `τ` are those
of the family of slopes `(e_a)_a`, the averages for `μ_ξ` those of the single slope `ξ`. For the increments the
Euclidean norm is bounded below by the largest component, and its power `p ≤ 1` above by the sum of the powers. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block ScalarMultifractal.Increments
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The average over the cells of the sum of the normalized increments of the components, at `ν = 0`. -/
@[expose] noncomputable def incrSum [NeZero d] {ι : Type} [Fintype ι] (S₀ : ι → Vec d) (q : ℝ) (N : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ a, incrAvg (fun _ : Unit ↦ S₀ a) q N ω

theorem incrSum_eq [NeZero d] {ι : Type} [Fintype ι] (S₀ : ι → Vec d) (q : ℝ) (N : ℕ) (ω : ℤ → ShellField d) :
    incrSum S₀ q N ω = (∑ y ∈ cellFin d (-(N : ℤ)) (-2), ∑ a, ENNReal.ofReal ((((3 : ℝ) ^ (2 - (N : ℤ))) ^ (2 * q))⁻¹) *
      pairMean (inviscidSolution 0 (S₀ a) ω) (2 * q) (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) /
        ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) := by
  simp only [incrSum, incrAvg, Finset.univ_unique, Finset.sup_singleton]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  rfl

/-- The family of unit slopes `S₀` which gives the energy measure `s`: `(e_a)_a` for `τ` and `ξ` for `μ_ξ`. -/
structure IsSlopes [NeZero d] {ι : Type} [Fintype ι] (s : Option {ξ : Vec d // vecNorm ξ = 1}) (S₀ : ι → Vec d) :
    Prop where
  /-- The slopes are unit vectors. -/
  unit : ∀ a, vecNorm (S₀ a) = 1
  /-- There is a slope. -/
  one_le : 1 ≤ slopeSq S₀
  /-- The energies. -/
  mass : ∀ (A : VectorMeasure (Vec d) (Mat d)) (E : Set (Vec d)),
    energyCellMass s A E = ENNReal.ofReal (quadForm S₀ (A E))
  /-- The gradients. -/
  grad : ∀ {p q : ℝ}, p = 2 * q → ∀ (hp : 0 < p) (N : ℕ) (hN : 2 ≤ (N : ℤ)) (ω : ℤ → ShellField d),
    cellGradientAvg s p hp N hN ω = gradAvg S₀ q N ω
  /-- The increments, from below. -/
  incr_ge : ∀ {p q : ℝ}, p = 2 * q → ∀ (hp : 0 < p) (N : ℕ) (hN : 2 ≤ (N : ℤ)) (ω : ℤ → ShellField d),
    incrAvg S₀ q N ω ≤ cellIncrementAvg s p hp N hN ω
  /-- The increments, from above. -/
  incr_le : ∀ {p q : ℝ}, p = 2 * q → ∀ (hp : 0 < p), p ≤ 1 → ∀ (N : ℕ) (hN : 2 ≤ (N : ℤ)) (ω : ℤ → ShellField d),
    cellIncrementAvg s p hp N hN ω ≤ incrSum S₀ q N ω

/-- An average over the cells, in `[0, ∞]`. -/
private theorem ofReal_cellAvg {N : ℕ} (hN : 2 ≤ N) {g : (Fin d → ℤ) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦ g y) =
      (∑ y ∈ cellFin d (-(N : ℤ)) (-2), ENNReal.ofReal (g y)) / ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) := by
  have h : (0 : ℝ) < (cellFin d (-(N : ℤ)) (-2)).card := by
    exact_mod_cast card_cellFin_pos d (show -(N : ℤ) ≤ -2 by omega)
  rw [cellAvg_eq_sum, ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hg y]

/-- The gradient average of a family with `|S|_ω(y)² = slopeSq (𝔹 S₀)`. -/
private theorem ofReal_cellAvg_eq_gradAvg [NeZero d] {ι : Type} [Fintype ι] (S₀ : ι → Vec d) {p q : ℝ}
    (hpq : p = 2 * q) {N : ℕ} (hN : 2 ≤ N) (ω : ℤ → ShellField d) {g : (Fin d → ℤ) → ℝ} (hg : ∀ y, 0 ≤ g y)
    (h : ∀ y, g y ^ 2 = slopeSq fun a ↦ matVecMul
      (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) (S₀ a)) :
    ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦ g y ^ p) = gradAvg S₀ q N ω := by
  rw [ofReal_cellAvg hN fun y ↦ Real.rpow_nonneg (hg y) _, gradAvg]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← h, hpq, Real.rpow_mul (hg y), Real.rpow_two]

/-- One cell of the increments. -/
private theorem cell_increment_eq {E : Type*} [NormedAddCommGroup E] (V : Vec d → E) {p ℓ : ℝ} (hp : 0 < p)
    (hℓ : 0 < ℓ) (Q : Set (Vec d)) :
    (volume Q)⁻¹ * (volume Q)⁻¹ * ∫⁻ x in Q, ∫⁻ x' in Q, ENNReal.ofReal (‖V x - V x'‖ ^ p / ℓ ^ p) =
      ENNReal.ofReal (ℓ ^ p)⁻¹ * ((volume Q)⁻¹ * ((volume Q)⁻¹ * ∫⁻ x in Q, ∫⁻ x' in Q,
        ENNReal.ofReal ‖V x - V x'‖ ^ p)) := by
  have h (x x' : Vec d) : ENNReal.ofReal (‖V x - V x'‖ ^ p / ℓ ^ p) =
      ENNReal.ofReal (ℓ ^ p)⁻¹ * ENNReal.ofReal ‖V x - V x'‖ ^ p := by
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  simp only [h]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

/-- The increments of a field whose components are the solutions with the slopes `S₀`. -/
private theorem pairIncrementAvg_bounds [NeZero d] {ι : Type} [Fintype ι] (S₀ : ι → Vec d) {E : Type*}
    [NormedAddCommGroup E] (V : Vec d → E) (ω : ℤ → ShellField d) {p q : ℝ} (hpq : p = 2 * q) (hp : 0 < p) (N : ℕ)
    (hN : 2 ≤ (N : ℤ))
    (h₁ : ∀ a x x', |inviscidSolution 0 (S₀ a) ω x - inviscidSolution 0 (S₀ a) ω x'| ≤ ‖V x - V x'‖)
    (h₂ : p ≤ 1 → ∀ x x', ENNReal.ofReal ‖V x - V x'‖ ^ p ≤
      ∑ a, ENNReal.ofReal |inviscidSolution 0 (S₀ a) ω x - inviscidSolution 0 (S₀ a) ω x'| ^ p) :
    incrAvg S₀ q N ω ≤ pairIncrementAvg V p hp N hN ∧ (p ≤ 1 → pairIncrementAvg V p hp N hN ≤ incrSum S₀ q N ω) := by
  subst hpq
  have hℓ : (0 : ℝ) < 3 ^ (2 - (N : ℤ)) := by positivity
  rw [pairIncrementAvg, incrAvg, incrSum_eq]
  simp only [cell_increment_eq V hp hℓ]
  refine ⟨ENNReal.div_le_div_right (Finset.sum_le_sum fun y _ ↦ mul_le_mul' le_rfl (Finset.sup_le fun a _ ↦ ?_)) _,
    fun hp1 ↦ ENNReal.div_le_div_right (Finset.sum_le_sum fun y _ ↦ ?_) _⟩
  · rw [pairMean]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono fun x ↦ lintegral_mono fun x' ↦
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h₁ a x x')) hp.le))
  · rw [← Finset.mul_sum]
    refine mul_le_mul' le_rfl ?_
    simp only [pairMean]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    have hc (a : ι) : Continuous fun z : Vec d × Vec d ↦
        inviscidSolution 0 (S₀ a) ω z.1 - inviscidSolution 0 (S₀ a) ω z.2 :=
      ((continuous_inviscidSolution 0 (S₀ a) ω).comp continuous_fst).sub
        ((continuous_inviscidSolution 0 (S₀ a) ω).comp continuous_snd)
    have hm (a : ι) : Measurable fun z : Vec d × Vec d ↦
        ENNReal.ofReal |inviscidSolution 0 (S₀ a) ω z.1 - inviscidSolution 0 (S₀ a) ω z.2| ^ (2 * q) :=
      ((hc a).abs.measurable.ennreal_ofReal).pow_const _
    rw [← lintegral_finsetSum _ fun a _ ↦ (hm a).lintegral_prod_right']
    refine lintegral_mono fun x ↦ ?_
    refine (lintegral_mono fun x' ↦ h₂ hp1 x x').trans_eq ?_
    exact lintegral_finsetSum _ fun a _ ↦ (hm a).comp measurable_prodMk_left

/-- `|z|^p ≤ ∑_a |z_a|^p` for `p ≤ 1` and the Euclidean norm. -/
private theorem norm_rpow_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (z : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ‖z‖ ^ p ≤ ∑ a, ENNReal.ofReal |z a| ^ p := by
  have h2 (r : ℝ) (hr : 0 ≤ r) : ENNReal.ofReal r ^ p = ENNReal.ofReal (r ^ 2) ^ (p / 2) := by
    rw [ENNReal.ofReal_pow hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  rw [h2 _ (norm_nonneg _), EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ sq_nonneg _]
  refine (Points.rpow_sum_le _ _ (by positivity) (by linarith only [hp1])).trans_eq
    (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [h2 _ (abs_nonneg _), Real.norm_eq_abs]

private theorem none_incr [NeZero d] {p q : ℝ} (hpq : p = 2 * q) (hp : 0 < p) (N : ℕ) (hN : 2 ≤ (N : ℤ))
    (ω : ℤ → ShellField d) :
    incrAvg (fun a : Fin d ↦ (Pi.single a 1 : Vec d)) q N ω ≤ cellIncrementAvg none p hp N hN ω ∧
      (p ≤ 1 → cellIncrementAvg none p hp N hN ω ≤ incrSum (fun a : Fin d ↦ (Pi.single a 1 : Vec d)) q N ω) := by
  unfold cellIncrementAvg
  set V : Vec d → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun a : Fin d ↦ inviscidSolution 0 (Pi.single a 1) ω x with hV
  have hVa (x x' : Vec d) (a : Fin d) : (V x - V x') a =
      inviscidSolution 0 (Pi.single a 1) ω x - inviscidSolution 0 (Pi.single a 1) ω x' := rfl
  clear_value V
  refine pairIncrementAvg_bounds _ V ω hpq hp N hN (fun a x x' ↦ ?_) fun hp1 x x' ↦ ?_
  · rw [← hVa, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (V x - V x') a
  · refine (norm_rpow_le hp hp1 (V x - V x')).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [hVa]

private theorem none_grad [NeZero d] {p q : ℝ} (hpq : p = 2 * q) (hp : 0 < p) (N : ℕ) (hN : 2 ≤ (N : ℤ))
    (ω : ℤ → ShellField d) :
    cellGradientAvg none p hp N hN ω = gradAvg (fun a : Fin d ↦ (Pi.single a 1 : Vec d)) q N ω := by
  unfold cellGradientAvg
  refine ofReal_cellAvg_eq_gradAvg _ hpq (by omega) ω (g := fun y ↦ MatrixChaos.frobNorm
    (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) (fun y ↦ Real.sqrt_nonneg _) fun y ↦ ?_
  generalize inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω = B
  rw [MatrixChaos.frobNorm_sq_eq_sum_entries, Finset.sum_comm]
  simp [slopeSq, vecNormSq, vecDot, matVecMul, Pi.single_apply, sq]

/-- **The slopes of `τ`.** -/
theorem isSlopes_none [NeZero d] : IsSlopes none fun a : Fin d ↦ (Pi.single a 1 : Vec d) where
  unit a := by simp [vecNorm]
  one_le := by
    have h : slopeSq (fun a : Fin d ↦ (Pi.single a 1 : Vec d)) = d := by
      simp [slopeSq, vecNormSq, vecDot, Pi.single_apply]
    rw [h]
    exact_mod_cast NeZero.pos d
  mass A E := by
    rw [energyCellMass]
    congr 1
    simp [quadForm, vecDot, matVecMul, Matrix.trace, Pi.single_apply]
  grad := none_grad
  incr_ge hpq hp N hN ω := (none_incr hpq hp N hN ω).1
  incr_le hpq hp hp1 N hN ω := (none_incr hpq hp N hN ω).2 hp1

private theorem some_incr [NeZero d] (ξ : {ξ : Vec d // vecNorm ξ = 1}) {p q : ℝ} (hpq : p = 2 * q) (hp : 0 < p)
    (N : ℕ) (hN : 2 ≤ (N : ℤ)) (ω : ℤ → ShellField d) :
    incrAvg (fun _ : Unit ↦ ξ.1) q N ω ≤ cellIncrementAvg (some ξ) p hp N hN ω ∧
      (p ≤ 1 → cellIncrementAvg (some ξ) p hp N hN ω ≤ incrSum (fun _ : Unit ↦ ξ.1) q N ω) := by
  unfold cellIncrementAvg
  refine pairIncrementAvg_bounds _ _ ω hpq hp N hN (fun a x x' ↦ (Real.norm_eq_abs _).ge) fun hp1 x x' ↦ ?_
  rw [Fintype.sum_unique, Real.norm_eq_abs]

private theorem some_grad [NeZero d] (ξ : {ξ : Vec d // vecNorm ξ = 1}) {p q : ℝ} (hpq : p = 2 * q) (hp : 0 < p)
    (N : ℕ) (hN : 2 ≤ (N : ℤ)) (ω : ℤ → ShellField d) :
    cellGradientAvg (some ξ) p hp N hN ω = gradAvg (fun _ : Unit ↦ ξ.1) q N ω := by
  unfold cellGradientAvg QuenchedIntermittency.inviscidSpatialAvg
  refine ofReal_cellAvg_eq_gradAvg _ hpq (by omega) ω (g := fun y ↦ vecNorm (matVecMul
    (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ.1)) (fun y ↦ vecNorm_nonneg _) fun y ↦ ?_
  rw [slopeSq, Fintype.sum_unique, vecNorm_sq_eq_vecNormSq]

/-- **The slope of `μ_ξ`.** -/
theorem isSlopes_some [NeZero d] (ξ : {ξ : Vec d // vecNorm ξ = 1}) : IsSlopes (some ξ) fun _ : Unit ↦ ξ.1 where
  unit _ := ξ.2
  one_le := by simp [slopeSq, ← vecNorm_sq_eq_vecNormSq, ξ.2]
  mass A E := by simp [energyCellMass, quadForm]
  grad := some_grad ξ
  incr_ge hpq hp N hN ω := (some_incr ξ hpq hp N hN ω).1
  incr_le hpq hp hp1 N hN ω := (some_incr ξ hpq hp N hN ω).2 hp1

/-- **The energies.** -/
theorem IsSlopes.energy [NeZero d] {ι : Type} [Fintype ι] {s : Option {ξ : Vec d // vecNorm ξ = 1}}
    {S₀ : ι → Vec d} (h : IsSlopes s S₀) {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) {q : ℝ} (hq : 0 < q) (N : ℕ) (hN : -(N : ℤ) ≤ -2) :
    cellDensityAvg (energyCellMass s A) q hq 0 (-2) (-(N : ℤ)) hN = energyAvg S₀ q N A := by
  have hc : (cubeCells (d := d) 0 (-2) (-(N : ℤ)) hN).card = (cellFin d (-(N : ℤ)) (-2)).card := by
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones, cellFin]
  rw [cellDensityAvg, energyAvg, hc, Cells.sum_cubeCells]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show latticePt (-2) (0 : Fin d → ℤ) = 0 by ext; simp [latticePt], zero_add, h.mass]
  set Q := cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) with hQ
  have hv : 0 < (volume Q).toReal := by
    rw [hQ, TwoLevel.chain_volume_cube]
    positivity
  have h0 : 0 ≤ quadForm S₀ (A Q) := Finset.sum_nonneg fun a _ ↦ by
    have := (hA Q (measurableSet_cube _ _)).dotProduct_mulVec_nonneg (S₀ a)
    simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using this
  have h1 : quadForm S₀ ((volume Q).toReal⁻¹ • A Q) = (volume Q).toReal⁻¹ * quadForm S₀ (A Q) := by
    simp only [quadForm_eq_sum, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hv, ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne, ENNReal.div_eq_inv_mul]

end ScalarMultifractal.Thin.Rates
