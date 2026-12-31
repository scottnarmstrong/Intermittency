module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Ext.Scale.FaceZero
import IntermittentField.Frozen.existsUnique_isInviscidLimit
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Zero.Cells.Seq
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.Prod
import ScalarMultifractal.Cells.Enlarged

/-!
# Measurability and crude bounds of the averages of the gradients and of the increments

Source: `sections/08-points.tex:50, 56` (proof of Proposition 8.1: the estimate off the good event). Almost surely the
averages `G_N(p)` and `J_N(p)`, `p ≤ 1`, are at most `C 3^N`, by the maximum principle; they are a.e. measurable in
the shells, so their means are finite.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField QuenchedIntermittency
open MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- A power of order at most one. -/
private theorem rpow_le_mul {C x p t : ℝ} (hx : 1 ≤ x) (hp : 0 < p) (hp1 : p ≤ 1) (ht : 0 ≤ t) (h : t ≤ C * x) :
    t ^ p ≤ (1 + C) * x := by
  have h1 : 1 ≤ (1 + C) * x := by nlinarith
  calc t ^ p ≤ ((1 + C) * x) ^ p := Real.rpow_le_rpow ht (h.trans (by nlinarith)) hp.le
    _ ≤ ((1 + C) * x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hp1
    _ = _ := Real.rpow_one _

/-- The averages of the increments of a function with bounded increments on `D`. -/
private theorem pairIncrementAvg_le {E : Type*} [NormedAddCommGroup E] {u : Vec d → E} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (hp1 : p ≤ 1) {N : ℤ} (hN : 2 ≤ N) (h : ∀ x ∈ cube (0 : Vec d) 0, ∀ x' ∈ cube (0 : Vec d) 0, ‖u x - u x'‖ ≤ C) :
    pairIncrementAvg u p hp N hN ≤ ENNReal.ofReal ((1 + C) * (3 : ℝ) ^ (N : ℝ)) := by
  have hx : (1 : ℝ) ≤ (3 : ℝ) ^ (N : ℝ) := Real.one_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 ≤ N))
  have h1 {x x' : Vec d} (hx1 : x ∈ cube (0 : Vec d) 0) (hx' : x' ∈ cube (0 : Vec d) 0) :
      ENNReal.ofReal (‖u x - u x'‖ ^ p / ((3 : ℝ) ^ (2 - N)) ^ p) ≤ ENNReal.ofReal ((1 + C) * (3 : ℝ) ^ (N : ℝ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.div_rpow (norm_nonneg _) (by positivity)]
    refine rpow_le_mul hx hp hp1 (by positivity) ?_
    rw [div_le_iff₀ (by positivity), mul_assoc, Real.rpow_intCast, ← zpow_add₀ (by norm_num)]
    exact (h x hx1 x' hx').trans (le_mul_of_one_le_right hC (one_le_zpow₀ (by norm_num) (by omega)))
  rw [pairIncrementAvg]
  refine ENNReal.div_le_of_le_mul' ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ ?_
  have hsub := Cells.enlarged_subset_unit hN ((finite_cellIndex d (-N) (-2)).mem_toFinset.1 hy)
  rw [neg_add_eq_sub] at hsub
  set Q := cube (latticePt (-N) y) (2 - N)
  have hQ : MeasurableSet Q := measurableSet_cube _ _
  have h0 : volume Q ≠ 0 := (volume_cube_pos _ _).ne'
  have ht : volume Q ≠ ⊤ := (volume_cube_lt_top _ _).ne
  set K := ENNReal.ofReal ((1 + C) * (3 : ℝ) ^ (N : ℝ))
  calc _ ≤ (volume Q)⁻¹ * (volume Q)⁻¹ * ∫⁻ _ in Q, ∫⁻ _ in Q, K := by
        refine mul_le_mul' le_rfl ?_
        exact setLIntegral_mono' hQ fun x hx ↦ setLIntegral_mono' hQ fun x' hx' ↦ h1 (hsub hx) (hsub hx')
    _ = (volume Q)⁻¹ * volume Q * ((volume Q)⁻¹ * volume Q) * K := by
        simp only [setLIntegral_const]
        ring
    _ = K := by rw [ENNReal.inv_mul_cancel h0 ht, one_mul, one_mul]

/-- The averages of the increments of a jointly measurable random function are measurable. -/
private theorem measurable_pairIncrementAvg {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Ω] {V : Ω → Vec d → E} (hV : Measurable fun z : Ω × Vec d ↦ V z.1 z.2)
    {p : ℝ} (hp : 0 < p) {N : ℤ} (hN : 2 ≤ N) : Measurable fun ω ↦ pairIncrementAvg (V ω) p hp N hN := by
  simp only [pairIncrementAvg]
  refine (Finset.measurable_fun_sum _ fun y _ ↦ Measurable.const_mul ?_ _).div_const _
  have h1 : Measurable fun z : (Ω × Vec d) × Vec d ↦
      ENNReal.ofReal (‖V z.1.1 z.1.2 - V z.1.1 z.2‖ ^ p / ((3 : ℝ) ^ (2 - N)) ^ p) := by
    have e1 : Measurable fun z : (Ω × Vec d) × Vec d ↦ V z.1.1 z.1.2 := hV.comp measurable_fst
    have e2 : Measurable fun z : (Ω × Vec d) × Vec d ↦ V z.1.1 z.2 :=
      hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (((e1.sub e2).norm.pow_const p).div_const _).ennreal_ofReal
  exact (h1.lintegral_prod_right' (ν := volume.restrict (cube (latticePt (-N) y) (2 - N)))).lintegral_prod_right'
    (ν := volume.restrict (cube (latticePt (-N) y) (2 - N)))

/-- The averages of the increments. -/
private theorem increments_valid [NeZero d] {P : Measure (ℤ → ShellField d)}
    (hsel : ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u)
    (hinv : ∀ᵐ ω ∂P, ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
    (hlin : ∀ᵐ ω ∂P, ∀ (m : ℤ) (a b : ℝ) (ξ η : Vec d),
      inviscidSolution m (a • ξ + b • η) ω = a • inviscidSolution m ξ ω + b • inviscidSolution m η ω)
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ (N : ℤ) (hN : 2 ≤ N), AEMeasurable (fun ω ↦ cellIncrementAvg s p hp N hN ω) P) ∧
    ∀ᵐ ω ∂P, ∀ (N : ℤ) (hN : 2 ≤ N), cellIncrementAvg s p hp N hN ω ≤
      ENNReal.ofReal ((1 + d) * (3 : ℝ) ^ (N : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  constructor
  · intro N hN
    obtain ⟨U, hU, hUeq, -⟩ := inc_exists_measurable_solution (P := P) (m := 0)
      (hsel.mono fun ω h ↦ h 0) (hlin.mono fun ω h ↦ h 0)
    have hUe (e : Vec d) : Measurable fun z : (ℤ → ShellField d) × Vec d ↦ U z.1 e z.2 :=
      hU.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    cases s with
    | some ξ =>
      refine (measurable_pairIncrementAvg (V := fun ω ↦ U ω ξ.1) (hUe ξ.1) hp hN).aemeasurable.congr ?_
      filter_upwards [hUeq] with ω h
      rw [cellIncrementAvg, h]
    | none =>
      refine (measurable_pairIncrementAvg (V := fun ω x ↦ (WithLp.toLp 2 fun a : Fin d ↦ U ω (Pi.single a 1) x :
        EuclideanSpace ℝ (Fin d))) ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.2 fun a ↦ hUe _)) hp hN).aemeasurable.congr ?_
      filter_upwards [hUeq] with ω h
      simp only [cellIncrementAvg, h]
  · filter_upwards [hinv] with ω h N hN
    have h1 (ξ : {ξ : Vec d // vecNorm ξ = 1}) {x x' : Vec d} (hx : x ∈ cube (0 : Vec d) 0) (hx' : x' ∈ cube (0 : Vec d) 0) :
        |inviscidSolution 0 ξ.1 ω x - inviscidSolution 0 ξ.1 ω x'| ≤ √d := by
      have e1 := ivcells_sup_le (h 0 ξ.1) x (subset_closure hx)
      have e2 := ivcells_sup_le (h 0 ξ.1) x' (subset_closure hx')
      rw [ξ.2, mul_one] at e1 e2
      exact (abs_sub _ _).trans (by linarith)
    have hs : √(d : ℝ) ≤ d := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    cases s with
    | some ξ => exact pairIncrementAvg_le (by positivity) hp hp1 hN fun x hx x' hx' ↦ (h1 ξ hx hx').trans hs
    | none =>
      refine pairIncrementAvg_le (by positivity) hp hp1 hN fun x hx x' hx' ↦ ?_
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
      refine (Finset.sum_le_card_nsmul _ _ ((√(d : ℝ)) ^ 2) fun a _ ↦ ?_).trans_eq ?_
      · exact pow_le_pow_left₀ (norm_nonneg _) (h1 ⟨Pi.single a 1, bkrem_vecNorm_single a⟩ hx hx') 2
      · rw [Real.sq_sqrt (by positivity), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

/-- The averages of the gradients. -/
private theorem gradients_valid [NeZero d] {P : Measure (ℤ → ShellField d)} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ (N : ℤ), 2 ≤ N → ∀ y ∈ cellIndex d (-N) (-2), AEMeasurable (inviscidCellMatrix 0 (latticePt (-N) y) (-N)) P)
    (hb : ∀ (N : ℤ), 2 ≤ N → ∀ y ∈ cellIndex d (-N) (-2), ∀ᵐ ω ∂P,
      (∀ ξ : Vec d, vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ≤ C * (3 : ℝ) ^ (N : ℝ) * vecNorm ξ) ∧
        frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ≤ C * (3 : ℝ) ^ (N : ℝ))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ (N : ℤ) (hN : 2 ≤ N), AEMeasurable (fun ω ↦ cellGradientAvg s p hp N hN ω) P) ∧
    ∀ᵐ ω ∂P, ∀ (N : ℤ) (hN : 2 ≤ N), cellGradientAvg s p hp N hN ω ≤ ENNReal.ofReal ((1 + C) * (3 : ℝ) ^ (N : ℝ)) := by
  have hx (N : ℤ) (hN : 2 ≤ N) : (1 : ℝ) ≤ (3 : ℝ) ^ (N : ℝ) :=
    Real.one_le_rpow (by norm_num) (by exact_mod_cast (by omega : 0 ≤ N))
  constructor
  · intro N hN
    have := (finite_cellIndex d (-N) (-2)).fintype
    cases s with
    | none =>
      simp only [cellGradientAvg, cellAvg, finsum_eq_sum_of_fintype]
      refine ENNReal.measurable_ofReal.comp_aemeasurable ((Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_).div_const _)
      have hc : Continuous fun B : Mat d ↦ frobNorm B := by
        simp only [frobNorm, frob]
        fun_prop
      exact (hc.measurable.comp_aemeasurable (hm N hN y y.2)).pow_const p
    | some ξ =>
      have := (finite_cellIndex d (-N) (0 - 2)).fintype
      simp only [cellGradientAvg, inviscidSpatialAvg, cellAvg, finsum_eq_sum_of_fintype]
      refine ENNReal.measurable_ofReal.comp_aemeasurable ((Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_).div_const _)
      have hc : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ.1) := by
        unfold vecNorm matVecMul
        fun_prop
      exact (hc.measurable.comp_aemeasurable (hm N hN y y.2)).pow_const p
  · have h : ∀ᵐ ω ∂P, ∀ (N : ℤ), 2 ≤ N → ∀ y ∈ cellIndex d (-N) (-2),
        (∀ ξ : Vec d, vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ) ≤
          C * (3 : ℝ) ^ (N : ℝ) * vecNorm ξ) ∧
        frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ≤ C * (3 : ℝ) ^ (N : ℝ) :=
      ae_all_iff.2 fun N ↦ ae_all_iff.2 fun hN ↦ (ae_ball_iff (Set.to_countable _)).2 fun y hy ↦ hb N hN y hy
    filter_upwards [h] with ω h N hN
    have h0 : 0 ≤ (1 + C) * (3 : ℝ) ^ (N : ℝ) := by positivity
    cases s with
    | none =>
      exact ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le h0 fun y ↦
        rpow_le_mul (hx N hN) hp hp1 (frobNorm_nonneg _) (h N hN y y.2).2)
    | some ξ =>
      refine ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le h0 fun y ↦
        rpow_le_mul (hx N hN) hp hp1 (vecNorm_nonneg _) (((h N hN y y.2).1 ξ.1).trans_eq ?_))
      rw [ξ.2, mul_one]

/-- **Validity of the averages.** The averages `G_N(p)` and `J_N(p)`, `0 < p ≤ 1`, are a.e. measurable in the shells and
almost surely at most `C 3^N`. -/
theorem exists_averages_valid (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (s : Option {ξ : Vec d // vecNorm ξ = 1}) (p : ℝ) (hp : 0 < p), p ≤ 1 →
        (∀ (N : ℤ) (hN : 2 ≤ N), AEMeasurable (fun ω ↦ cellGradientAvg s p hp N hN ω) M.P.toMeasure ∧
          AEMeasurable (fun ω ↦ cellIncrementAvg s p hp N hN ω) M.P.toMeasure) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (N : ℤ) (hN : 2 ≤ N),
          cellGradientAvg s p hp N hN ω ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (N : ℝ)) ∧
          cellIncrementAvg s p hp N hN ω ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (N : ℝ)) := by
  obtain ⟨C, hC, γ₁, hγ₁, H₁⟩ := scale_face_zero_le d hd cstar hc
  obtain ⟨γ₂, hγ₂, H₂⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hc
  obtain ⟨γ₃, hγ₃, H₃⟩ := ivlim_ae_inviscidSolution d hd cstar hc.1
  obtain ⟨γ₄, hγ₄, H₄⟩ := existsUnique_isInviscidLimit d hd cstar hc
  refine ⟨1 + C + d, min γ₁ (min γ₂ (min γ₃ γ₄)), by positivity, by positivity, fun γ hγ hle M hM hrot s p hp hp1 ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨α, -, H₃⟩ := H₃ γ hγ hle.2.2.1
  obtain ⟨hinv, hlin⟩ := H₃ M hM hrot
  obtain ⟨g1, g2⟩ := gradients_valid (P := M.P.toMeasure) hC.le (fun N hN y hy ↦ H₂ γ hγ hle.2.1 M hM hrot 0 (-N) y
      (TwoLevel.chainA_cube_subset _ (by omega : -N ≤ -N + 2) |>.trans (Cells.enlarged_subset_unit hN hy)))
    (fun N hN y hy ↦ (H₁ γ hγ hle.1 M hM hrot (n := -N) (m := 0) (by omega) hy).mono fun ω h ↦ by
      rw [Real.rpow_intCast]
      simpa only [zero_sub, neg_neg] using h) s hp hp1
  obtain ⟨j1, j2⟩ := increments_valid (H₄ γ hγ hle.2.2.2 M hM hrot) (hinv.mono fun ω h m ξ ↦ (h m ξ).1) hlin s hp hp1
  refine ⟨fun N hN ↦ ⟨g1 N hN, j1 N hN⟩, ?_⟩
  filter_upwards [g2, j2] with ω g2 j2 N hN
  refine ⟨(g2 N hN).trans (ENNReal.ofReal_le_ofReal ?_), (j2 N hN).trans (ENNReal.ofReal_le_ofReal ?_)⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)

end ScalarMultifractal.Points
