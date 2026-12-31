module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Analysis.Convex.Function
public import ScalarMultifractal.Increments.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.Prob
import IntermittentField.Exponents.Quenched.Trace
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Oscillation.Recursion.Iterate

/-!
# Almost sure upper bound of the oscillations, for all slopes and orders

`sections/06-pressure.tex:174` (proof of Proposition 6.5(b), "Oscillations"). The annealed bound of part (a) for the
coordinate slopes, Markov's inequality and the Borel–Cantelli lemma, then the interpolation between the orders, give
on one event `∑_I |I| (osc_I u_ξ)^p ≤ 3^{(ξ_p - p + ε)N}` for all slopes, all orders and all large `N`, the sum over
the cells `I` of scale `-N` of `□_{-1}`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- A sum over cells weighted by their volumes, as an average, for a family of cells which fill the volume `V`. -/
theorem sum_volume_mul_ofReal_of_ncard {n : ℤ} {S : Set (Fin d → ℤ)} (hS : S.Finite) (h0 : S.ncard ≠ 0) {V : ℝ≥0∞}
    (hV : V = S.ncard * volume (cube (0 : Vec d) n)) {g : (Fin d → ℤ) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ hS.toFinset, volume (cube (latticePt n y) n) * ENNReal.ofReal (g y) =
      V * ENNReal.ofReal (cellAvg S fun y ↦ g y) := by
  have hpos : (0 : ℝ) < S.ncard := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [quenched_cellAvg_eq hS g, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hg y, hV, mul_comm _ (volume (cube (0 : Vec d) n)), mul_assoc,
    ENNReal.mul_div_cancel (by exact_mod_cast h0) (ENNReal.natCast_ne_top _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [volume_cube_eq _ 0 n]

/-- The cells of scale `n` of a cube of scale `k` fill it. -/
theorem volume_cube_eq_ncard_mul {n k : ℤ} (h : n ≤ k) (c : Vec d) :
    volume (cube c k) = (cellIndex d n k).ncard * volume (cube (0 : Vec d) n) := by
  have hc : ((cellIndex d n k).ncard : ℝ≥0∞) = (3 ^ d) ^ (k - n).toNat := by
    rw [TwoLevel.ncard_cellIndex_eq_pow h, ← pow_mul]; norm_cast
  rw [hc, ← volume_cube_add, volume_cube_eq c 0]
  congr 2
  omega

theorem ncard_cellIndex_ne_zero {n k : ℤ} (h : n ≤ k) : (cellIndex d n k).ncard ≠ 0 := by
  rw [TwoLevel.ncard_cellIndex_eq_pow h]; positivity

/-- A sum over the cells of `□_k` weighted by their volumes, as an average. -/
theorem sum_volume_mul_ofReal {n k : ℤ} (h : n ≤ k) {g : (Fin d → ℤ) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ (finite_cellIndex d n k).toFinset, volume (cube (latticePt n y) n) * ENNReal.ofReal (g y) =
      volume (cube (0 : Vec d) k) * ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ g y) :=
  sum_volume_mul_ofReal_of_ncard _ (ncard_cellIndex_ne_zero h) (volume_cube_eq_ncard_mul h 0) hg

/-- The rate of the structure function, as an upper bound. -/
private theorem eventually_le_of_rate {S : ℕ → ℝ≥0∞} {a ε : ℝ} (hS : ∀ k, 0 < S k ∧ S k < ⊤) (hε : 0 < ε)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k).toReal / ((k : ℝ) + 2)) atTop (𝓝 a)) :
    ∀ᶠ k : ℕ in atTop, S k ≤ ENNReal.ofReal ((3 : ℝ) ^ (((k : ℝ) + 2) * (a + ε))) := by
  filter_upwards [hlim.eventually (gt_mem_nhds (show a < a + ε by linarith))] with k hk
  rw [← ENNReal.ofReal_toReal (hS k).2.ne]
  refine ENNReal.ofReal_le_ofReal ((Real.logb_le_iff_le_rpow (by norm_num)
    (ENNReal.toReal_pos (hS k).1.ne' (hS k).2.ne)).1 ?_)
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity)).1 hk).le

/-- The rate of a sequence which is bounded from below by a positive constant is nonnegative. -/
private theorem rate_nonneg {S : ℕ → ℝ≥0∞} {a c : ℝ} (hc : 0 < c) (hS : ∀ k, ENNReal.ofReal c ≤ S k ∧ S k < ⊤)
    (hlim : Tendsto (fun k : ℕ ↦ Real.logb 3 (S k).toReal / ((k : ℝ) + 2)) atTop (𝓝 a)) : 0 ≤ a := by
  have h : Tendsto (fun k : ℕ ↦ Real.logb 3 c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto' h hlim fun k ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  exact Real.logb_le_logb_of_le (by norm_num) hc ((ENNReal.ofReal_le_iff_le_toReal (hS k).2.ne).1 (hS k).1)

/-- `3^N ∑_a osc_I u_{e_a}`, on the cell `I` of scale `-N` with index `y`. -/
private noncomputable def coordOsc [NeZero d] (ω : ℤ → ShellField d) (N : ℕ) (y : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (inviscidSolution 0 (Pi.single a 1) ω ''
    cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))

private theorem coordOsc_ne_top [NeZero d] (ω : ℤ → ShellField d) (N : ℕ) (y : Fin d → ℤ) : coordOsc ω N y ≠ ⊤ := by
  refine ENNReal.sum_ne_top.2 fun a _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hK : IsCompact (closure (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) := by
    rw [Dimension.cube_eq_ball]
    exact Metric.isBounded_ball.isCompact_closure
  exact ((hK.image (continuous_inviscidSolution 0 _ ω)).isBounded.subset (Set.image_mono subset_closure)).ediam_ne_top

/-- The oscillations of `u_ξ`, by linearity. -/
private theorem ediam_le_coordOsc [NeZero d] {ω : ℤ → ShellField d} {ξ : Vec d} (hξ : Book.Ch02.vecNorm ξ = 1)
    (hlin : inviscidSolution 0 ξ ω = fun x ↦ ∑ a, ξ a * inviscidSolution 0 (Pi.single a 1) ω x) (N : ℕ) (y : Fin d → ℤ) :
    ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ≤
      coordOsc ω N y := by
  rw [coordOsc, ← Finset.mul_sum]
  refine mul_le_mul' le_rfl (Metric.ediam_le ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  have h1 : |inviscidSolution 0 ξ ω x - inviscidSolution 0 ξ ω x'| ≤
      ∑ a, |inviscidSolution 0 (Pi.single a 1) ω x - inviscidSolution 0 (Pi.single a 1) ω x'| := by
    rw [hlin, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    exact ((norm_le_pi_norm ξ a).trans (Dimension.norm_le_vecNorm ξ)).trans hξ.le
  rw [edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ ↦ abs_nonneg _]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Real.dist_eq, ← edist_dist]
  exact Metric.edist_le_ediam_of_mem ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩

/-- The annealed bound for the coordinate slopes together, as a mean over the cells of `□_{-1}`. -/
private theorem exists_lintegral_cellAvg_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ N y, AEMeasurable (fun ω ↦ coordOsc ω N y) M.P.toMeasure) ∧
      ∀ p ∈ Set.Icc 1 P, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ N : ℕ, ∀ hN : 2 ≤ (N : ℤ),
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-1)) fun y ↦ (coordOsc ω N y).toReal ^ p) ∂M.P.toMeasure ≤
          (volume (cube (0 : Vec d) (-1)))⁻¹ * (d : ℝ≥0∞) ^ (p - 1) * d *
            (ENNReal.ofReal (C * ((N : ℝ) + 3) ^ C) * inviscidStructureFn M e' p N hN) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := Oscillation.Recursion.exists_oscMoment_le d hd cstar hcstar P hP
  obtain ⟨γ₂, hγ₂, H₂⟩ := Oscillation.Recursion.exists_aemeasurable_ediam d hd cstar hcstar.1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ?_⟩
  have hK : IsCompact (closure (cube (0 : Vec d) (-1))) := by
    rw [Dimension.cube_eq_ball]
    exact Metric.isBounded_ball.isCompact_closure
  have hKD : closure (cube (0 : Vec d) (-1)) ⊆ cube 0 0 := by
    rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) _ hK hKD
  refine ⟨C, hC, fun M hM hrot ↦ ?_⟩
  have hm1 (a : Fin d) (N : ℕ) (y : Fin d → ℤ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ N) *
      Metric.ediam (inviscidSolution 0 (Pi.single a 1) ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) M.P.toMeasure :=
    (H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot _ _).const_mul _
  have hm (N : ℕ) (y : Fin d → ℤ) : AEMeasurable (fun ω ↦ coordOsc ω N y) M.P.toMeasure :=
    Finset.aemeasurable_fun_sum _ fun a _ ↦ hm1 a N y
  refine ⟨hm, fun p hp e' he' N hN ↦ ?_⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp.1
  set V := volume (cube (0 : Vec d) (-1)) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  set F := (finite_cellIndex d (-(N : ℤ)) (-1)).toFinset with hF
  have e1 (ω : ℤ → ShellField d) : ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-1)) fun y ↦
      (coordOsc ω N y).toReal ^ p) =
        V⁻¹ * ∑ y ∈ F, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) * coordOsc ω N y ^ p := by
    have h := sum_volume_mul_ofReal (show -(N : ℤ) ≤ -1 by omega) (g := fun y ↦ (coordOsc ω N y).toReal ^ p)
      fun y ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
    have h2 (y) : ENNReal.ofReal ((coordOsc ω N y).toReal ^ p) = coordOsc ω N y ^ p := by
      rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp0 (coordOsc_ne_top ω N y))]
    simp only [h2] at h
    rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
  have e2 (y : Fin d → ℤ) : ∫⁻ ω, coordOsc ω N y ^ p ∂M.P.toMeasure ≤ (d : ℝ≥0∞) ^ (p - 1) *
      ∑ a, ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (inviscidSolution 0 (Pi.single a 1) ω ''
        cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p ∂M.P.toMeasure := by
    rw [← lintegral_finsetSum' _ fun a _ ↦ (hm1 a N y).pow_const p,
      ← lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun a _ ↦ (hm1 a N y).pow_const p)]
    refine lintegral_mono fun ω ↦ (ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ hp.1).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have e3 (a : Fin d) : ∑ y ∈ F, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
      ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (inviscidSolution 0 (Pi.single a 1) ω ''
        cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * ((N : ℝ) + 3) ^ C) * inviscidStructureFn M e' p N hN := by
    refine le_trans ?_ (H₁ M hM hrot (Pi.single a 1) (bkrem_vecNorm_single a) p hp e' he' N N le_rfl hN)
    rw [Oscillation.Recursion.oscMoment_eq_sum]
    refine Finset.sum_le_sum_of_subset fun y hy ↦ ?_
    rw [hF, Set.Finite.mem_toFinset, mem_cellIndex_iff_latticePt] at hy
    rw [Set.Finite.mem_toFinset]
    refine ⟨mem_cellIndex_iff_latticePt.2 (hKD (subset_closure hy)), latticePt (-(N : ℤ)) y, ?_, subset_closure hy⟩
    rw [Dimension.cube_eq_ball]
    exact Metric.mem_ball_self (by positivity)
  simp only [e1]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0),
    lintegral_finsetSum' _ fun y _ ↦ ((hm N y).pow_const p).const_mul _]
  calc _ ≤ V⁻¹ * ∑ y ∈ F, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) * ((d : ℝ≥0∞) ^ (p - 1) *
        ∑ a, ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (inviscidSolution 0 (Pi.single a 1) ω ''
          cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p ∂M.P.toMeasure) := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [lintegral_const_mul'' _ ((hm N y).pow_const p)]
        exact mul_le_mul' le_rfl (e2 y)
    _ = V⁻¹ * (d : ℝ≥0∞) ^ (p - 1) * ∑ a, ∑ y ∈ F, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
        ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (inviscidSolution 0 (Pi.single a 1) ω ''
          cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ p ∂M.P.toMeasure := by
        rw [Finset.sum_comm, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ ≤ V⁻¹ * (d : ℝ≥0∞) ^ (p - 1) *
        ∑ _a : Fin d, ENNReal.ofReal (C * ((N : ℝ) + 3) ^ C) * inviscidStructureFn M e' p N hN :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ e3 a)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc _ (d : ℝ≥0∞)]

/-- **The oscillations, upper bound** (`sections/06-pressure.tex:174`): one event for all slopes and all orders of an
interval on which the rate `x` of the structure functions is convex. -/
theorem exists_ae_oscSum_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (a b : ℝ), 1 ≤ a → a ≤ b → b ≤ P → ∀ x : ℝ → ℝ, ConvexOn ℝ (Set.Icc a b) x →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (∀ p ∈ Set.Icc a b, ∀ (N : ℤ) (hN : 2 ≤ N),
        0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤) →
      (∀ p ∈ Set.Icc a b, Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
        ((k : ℝ) + 2)) atTop (𝓝 (x p))) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ p ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop, oscSum (inviscidSolution 0 ξ ω) p (-1) (-(N : ℤ)) ≤ 3 ^ ((x p - p + ε) * N) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_lintegral_cellAvg_le d hd cstar hcstar P hP
  obtain ⟨γ₂, hγ₂, H₂⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle M hM hrot a b ha hab hb x hx e' he' hS hlim ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ hle.1
  obtain ⟨hm, H₁⟩ := H₁ M hM hrot
  obtain ⟨α, -, H₃⟩ := H₃ γ hγ hle.2.2
  have hx0 : ∀ p ∈ Set.Icc a b, 0 ≤ x p := fun p hp ↦ by
    have h := (H₂ γ hγ hle.2.1 M hM hrot p (ha.trans hp.1) e' he').2
    exact rate_nonneg (by positivity) (fun k ↦ ⟨h (k + 2) (by omega), (hS p hp (k + 2) (by omega)).2⟩) (hlim p hp)
  set V := volume (cube (0 : Vec d) (-1)) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have key : ∀ r ∈ Set.Icc a b, ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (-(N : ℤ)) (-1)) (fun y ↦ (coordOsc ω N y).toReal ^ (r / 1)) ≤
        (3 : ℝ) ^ ((N : ℝ) * (x r + ε)) := by
    intro r hr ε hε
    simp only [div_one]
    refine quenched_ae_eventually_le _ (.of_forall fun N ↦ ?_) (x r) hε ?_
    · simp only [fun ω ↦ quenched_cellAvg_eq (finite_cellIndex d (-(N : ℤ)) (-1)) fun y ↦ (coordOsc ω N y).toReal ^ r]
      exact (Finset.aemeasurable_fun_sum _ fun y _ ↦ (hm N y).ennreal_toReal.pow_const r).div_const _
    · set F : ℝ≥0∞ := V⁻¹ * (d : ℝ≥0∞) ^ (r - 1) * d with hF
      have hFt : F ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hV0)
        (ENNReal.rpow_ne_top_of_nonneg (by linarith [hr.1]) (ENNReal.natCast_ne_top d))) (ENNReal.natCast_ne_top d)
      have h1 := (tendsto_sub_atTop_nat 2).eventually
        (eventually_le_of_rate (fun k ↦ hS r hr (k + 2) (by omega)) (show 0 < ε / 4 by linarith) (hlim r hr))
      filter_upwards [h1, quenched_poly_le_exp (F.toReal * C) C (ε / 4) (by linarith), eventually_ge_atTop 2]
        with N hN1 hN2 hN
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
      refine (H₁ r ⟨ha.trans hr.1, hr.2.trans hb⟩ e' he' (k + 2) (by omega)).trans ?_
      simp only [Nat.add_sub_cancel] at hN1
      have h2 : inviscidStructureFn M e' r ((k + 2 : ℕ) : ℤ) (by omega) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (x r + ε / 4))) := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using hN1
      calc F * (ENNReal.ofReal (C * (((k + 2 : ℕ) : ℝ) + 3) ^ C) * inviscidStructureFn M e' r ((k + 2 : ℕ) : ℤ) (by omega))
          = ENNReal.ofReal (F.toReal * C * (((k + 2 : ℕ) : ℝ) + 3) ^ C) *
              inviscidStructureFn M e' r ((k + 2 : ℕ) : ℤ) (by omega) := by
            rw [mul_assoc F.toReal, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hFt, ← mul_assoc F]
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hN2) h2
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
            congr 2; ring
  have hint := quenched_interp_ae (μ := M.P.toMeasure) (S := fun N : ℕ ↦ cellIndex d (-(N : ℤ)) (-1))
    (fun N ↦ finite_cellIndex d _ _) (x := fun ω N y ↦ (coordOsc ω N y).toReal)
    (.of_forall fun ω N y ↦ ENNReal.toReal_nonneg) (zero_lt_one.trans_le ha) hab one_pos hx hx0 key
  filter_upwards [hint, (H₃ M hM hrot).2] with ω hω hlin ξ hξ p hp ε hε
  have hp0 : 0 ≤ p := zero_le_one.trans (ha.trans hp.1)
  have hsol := exosc_linear_sum (U := fun ξ ↦ inviscidSolution 0 ξ ω) (fun s t ξ η ↦ hlin 0 s t ξ η) ξ
  filter_upwards [hω p hp (ε / 2) (by linarith), eventually_ge_atTop 1,
    eventually_mul_three_rpow_le (show x p - p + ε / 2 < x p - p + ε by linarith) hVt 0] with N hN hN1 hN2
  simp only [div_one] at hN
  rw [add_zero] at hN2
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h3N : ENNReal.ofReal ((3 : ℝ) ^ N) = 3 ^ (N : ℝ) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.rpow_natCast]
  have h4 (y : Fin d → ℤ) : Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ p ≤
      3 ^ (-(p * N)) * ENNReal.ofReal ((coordOsc ω N y).toReal ^ p) := by
    have h := ENNReal.rpow_le_rpow (ediam_le_coordOsc hξ hsol N y) hp0
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, h3N, ← ENNReal.rpow_mul] at h
    rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp0 (coordOsc_ne_top ω N y))]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h)
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ h3 h3', show -(p * N) + N * p = 0 by ring, ENNReal.rpow_zero, one_mul]
  calc oscSum (inviscidSolution 0 ξ ω) p (-1) (-(N : ℤ))
      ≤ ∑ y ∈ (finite_cellIndex d (-(N : ℤ)) (-1)).toFinset, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
          (3 ^ (-(p * N)) * ENNReal.ofReal ((coordOsc ω N y).toReal ^ p)) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul' le_rfl (h4 y)
    _ = 3 ^ (-(p * N)) * (V * ENNReal.ofReal (cellAvg (cellIndex d (-(N : ℤ)) (-1)) fun y ↦
          (coordOsc ω N y).toReal ^ p)) := by
        rw [← sum_volume_mul_ofReal (show -(N : ℤ) ≤ -1 by omega) (g := fun y ↦ (coordOsc ω N y).toReal ^ p)
          fun y ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ ≤ 3 ^ (-(p * N)) * (V * 3 ^ ((N : ℝ) * (x p + ε / 2))) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal hN).trans_eq ?_))
        rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    _ = V * 3 ^ ((x p - p + ε / 2) * N) := by
        rw [mul_left_comm, ← ENNReal.rpow_add _ _ h3 h3']
        congr 2; ring
    _ ≤ _ := hN2

end ScalarMultifractal.Increments
