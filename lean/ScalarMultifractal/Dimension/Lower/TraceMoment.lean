module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Exponents.Conventions.Step.Short
import IntermittentField.Exponents.Quenched.Upper
import IntermittentField.Ext.Energy.Compact
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Moment

/-! # Moments of the energy on the cells near a compact subset of `D` (Theorem 3.1(b))

Source: `sections/05-dimension.tex:57-68`. *The intermittent field*'s upper bound on compact subsets for one
direction, with volume weights, holds for all orders `1 ≤ q ≤ p_*/2`; the trace is the sum over the coordinate
directions. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Dimension.Lower

variable {d : ℕ}

/-- The cube `Q + □_{2-N}` of a cell `Q` of scale `-N` which meets `K_{k+1}` lies in a compact set, for `N ≥ k + 7`. -/
private theorem enlarged_subset {k N : ℕ} (hN : k + 7 ≤ N) {c : Vec d}
    (h : (cube c (-(N : ℤ)) ∩ Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1)))).Nonempty) :
    cube c (-(N : ℤ) + 2) ⊆ Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54) := by
  obtain ⟨z, hz, hzK⟩ := h
  intro u hu
  rw [mem_cube_iff_norm_sub_lt] at hz hu
  rw [mem_closedBall_zero_iff] at hzK ⊢
  have h1 : (3 : ℝ) ^ (-(N : ℤ) + 2) = 9 * 3 ^ (-(N : ℤ)) := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h2 : (3 : ℝ) ^ (-((k : ℤ) + 1)) = 3 ^ (-(k : ℤ)) / 3 := by rw [neg_add, zpow_add₀ (by norm_num)]; norm_num; ring
  have h3 : (3 : ℝ) ^ (-(N : ℤ)) ≤ 3 ^ (-(k : ℤ)) / 2187 := by
    calc (3 : ℝ) ^ (-(N : ℤ)) ≤ 3 ^ (-(k : ℤ) + -7) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [zpow_add₀ (by norm_num)]; norm_num; ring
  have h4 : (0 : ℝ) < 3 ^ (-(k : ℤ)) := by positivity
  have h5 : ‖u‖ ≤ ‖u - c‖ + ‖z - c‖ + ‖z‖ := by
    calc ‖u‖ = ‖(u - c) - (z - c) + z‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  rw [h1] at hu
  rw [h2] at hzK
  linarith

/-- The `q`-th power of `ξ·Aξ` is `v^q` times that of the density `v⁻¹ ξ·Aξ`. -/
private theorem energyCellMass_rpow_eq (ξ : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (A : VectorMeasure (Vec d) (Mat d))
    (E : Set (Vec d)) {v q : ℝ} (hv : 0 < v) (hq : 0 < q) :
    energyCellMass (some ξ) A E ^ q =
      ENNReal.ofReal (v ^ q) * ENNReal.ofReal (max (vecDot ξ.1 (matVecMul (v⁻¹ • A E) ξ.1)) 0 ^ q) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hq.le, ← ENNReal.ofReal_rpow_of_pos hv,
    ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul hv.le, quenched_vecDot_smul, energyCellMass]
  congr 1
  rw [mul_max_of_nonneg _ _ hv.le, mul_zero, mul_inv_cancel_left₀ hv.ne']
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- Step 2 of the proof of Theorem 3.1(b) on `D̄` (`05-dimension.tex:63–66`). `γ_B`, `c_rg` (`p_* = c_rg(γh)^{−1/2}`)
are this step's existential constants. For `k ≥ 2`, `q ∈ (1, p_*/2]` there is `C_{q,γ,k}` such that for every law,
every energy measure, every unit `e′` and `N ≥ k + 7`, with `F = ∑_{Q ∈ 𝒞_{−N}(D), Q ∩ K_{k+1} ≠ ∅} τ(Q)^q`: `F` is
a.e. measurable, `𝒮⁰_{2q}(N) < ∞`, and `𝔼 F ≤ C (N + 3)^{24q} 3^{−(d(q−1)+γq)N} 𝒮⁰_{2q}(N)`. `K_{k+1}` is the closed
sup-norm ball of radius `1/2 − 3^{−k−1}`. -/
theorem trace_moment_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      ∀ k : ℕ, 2 ≤ k → ∀ q : ℝ, 1 < q → q ≤ pstar / 2 → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℕ) (hN : k + 7 ≤ N),
        let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
          ∑ᶠ y ∈ {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧
            (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩
              Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1)))).Nonempty},
            ENNReal.ofReal (Matrix.trace (μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))))) ^ q
        let S : ℝ≥0∞ := inviscidStructureFn M e' (2 * q) N (by omega)
        AEMeasurable F M.P.toMeasure ∧ S < ⊤ ∧
          ∫⁻ ω, F ω ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) *
              (3 : ℝ) ^ (-((d * (q - 1) + γ * q) * N))) * S := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, c₁, h₁, hc₁, H₁⟩ := exenergy_two_compact d hd cstar hcstar κ hκ
  obtain ⟨γ₂, c₂, _, h₂, hc₂, _, H₂⟩ := exconv_short d hd cstar hcstar κ hκ
  refine ⟨min γ₁ γ₂, min c₁ c₂, lt_min h₁ h₂, lt_min hc₁ hc₂, fun γ hγ hle ↦ ?_⟩
  intro pstar k _ q hq hqp
  have hq0 : 0 < q := by linarith
  have hr : 0 < (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    pos_of_mul_pos_right (show 0 < pstar by linarith) (lt_min hc₁ hc₂).le
  have hp₁ : 2 * q ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    (show 2 * q ≤ pstar by linarith).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hp₂ : 2 * q ≤ c₂ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    (show 2 * q ≤ pstar by linarith).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  obtain ⟨C, hC, H₁⟩ := H₁ γ hγ (hle.trans (min_le_left _ _)) q hq.le hp₁ k 1 le_rfl
  obtain ⟨-, _, -, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right _ _)) (2 * q) (by linarith) hp₂
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  refine ⟨(d : ℝ) ^ q * d * C, by positivity, fun M hM hrot μ hμ e' he' N hN ↦ ?_⟩
  intro F S
  have hS : S < ⊤ := (H₂ M hM hrot e' he' N (by omega) 0).2.1
  -- the cells as a finite set
  let T : Set (Fin d → ℤ) := {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩
    Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1)))).Nonempty}
  have hT : T.Finite := (finite_cellIndex d (-(N : ℤ)) 0).subset fun _ h ↦ h.1
  let Q (y : Fin d → ℤ) : Set (Vec d) := cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))
  have hF : F = fun ω ↦ ∑ y ∈ hT.toFinset, energyCellMass none (μ ω) (Q y) ^ q :=
    funext fun ω ↦ finsum_mem_eq_finite_toFinset_sum _ hT
  have hm (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) (y : Fin d → ℤ) :
      Measurable fun ω ↦ energyCellMass s (μ ω) (Q y) ^ q :=
    (Pressure.Energy.measurable_energyCellMass hμ.2.1 s (measurableSet_cube _ _)).pow_const _
  refine ⟨by rw [hF]; exact (Finset.measurable_fun_sum _ fun y _ ↦ hm none y).aemeasurable, hS, ?_⟩
  let v : ℝ := (3 : ℝ) ^ (-((N : ℤ) * d : ℤ))
  have hv : 0 < v := by positivity
  have hvol (y : Fin d → ℤ) : (volume (Q y)).toReal = v := by
    rw [TwoLevel.chain_volume_cube, ← zpow_natCast, ← zpow_mul, neg_mul]
  let e (a : Fin d) : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1} := ⟨Pi.single a 1, bkrem_vecNorm_single a⟩
  let X := ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) * S
  have hw1 : ∑ y ∈ hT.toFinset, v ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : hT.toFinset.card ≤ 3 ^ (d * N) := by
      rw [← Set.ncard_eq_toFinset_card _ hT]
      refine (Set.ncard_le_ncard (fun _ h ↦ h.1) (finite_cellIndex d (-(N : ℤ)) 0)).trans_eq ?_
      rw [TwoLevel.ncard_cellIndex_eq_pow (by omega)]
      congr 2
      omega
    calc (hT.toFinset.card : ℝ) * v ≤ (3 : ℝ) ^ (d * N) * v := by gcongr; exact_mod_cast hcard
      _ = 1 := by
          simp only [v]
          rw [zpow_neg, mul_comm d N, show ((N : ℤ) * d : ℤ) = ((N * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          exact mul_inv_cancel₀ (by positivity)
  -- one direction
  have hdir (a : Fin d) : ∑ y ∈ hT.toFinset, ∫⁻ ω, energyCellMass (some (e a)) (μ ω) (Q y) ^ q ∂M.P.toMeasure ≤
      ENNReal.ofReal (v ^ (q - 1)) * X := by
    have h := (H₁ M hM hrot μ hμ e' (e a).1 he' (e a).2 N (by omega) hT.toFinset (fun _ ↦ v) (fun y hy ↦
      ⟨hv.le, (one_mul v).ge, enlarged_subset hN ((Set.Finite.mem_toFinset hT).1 hy).2⟩) hw1).2
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [energyCellMass_rpow_eq (e a) _ _ hv hq0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add_one hv.ne', sub_add_cancel]
    have hy : (volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal = v := hvol y
    simp only [hy, Q]
  calc ∫⁻ ω, F ω ∂M.P.toMeasure
      ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ q * ∑ a : Fin d, ∑ y ∈ hT.toFinset, energyCellMass (some (e a)) (μ ω) (Q y) ^ q
          ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        rw [hF, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        simpa only [div_one] using Pressure.Energy.energyCellMass_none_div_rpow_le (μ ω) (Q y) 1 hq0
    _ = (d : ℝ≥0∞) ^ q * ∑ a : Fin d, ∑ y ∈ hT.toFinset,
          ∫⁻ ω, energyCellMass (some (e a)) (μ ω) (Q y) ^ q ∂M.P.toMeasure := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.natCast_ne_top d)),
          lintegral_finsetSum _ fun a _ ↦ Finset.measurable_fun_sum _ fun y _ ↦ hm (some (e a)) y]
        simp only [lintegral_finsetSum _ fun y _ ↦ hm (some (e _)) y]
    _ ≤ (d : ℝ≥0∞) ^ q * (d * (ENNReal.ofReal (v ^ (q - 1)) * X)) := by
        gcongr
        refine (Finset.sum_le_sum fun a _ ↦ hdir a).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
        have hv' : v ^ (q - 1) = (3 : ℝ) ^ (-(d * (q - 1) * N)) := by
          simp only [v]
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hd0, hv']
        simp only [X]
        rw [← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ _)), ← mul_assoc (ENNReal.ofReal (d : ℝ)), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show -((d * (q - 1) + γ * q) * N) = -(d * (q - 1) * N) + -(γ * q * N) by ring,
          Real.rpow_add (by norm_num)]
        ring

end ScalarMultifractal.Dimension.Lower
