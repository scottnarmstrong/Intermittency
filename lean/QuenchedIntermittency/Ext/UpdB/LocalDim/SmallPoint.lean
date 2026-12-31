module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Ext.UpdB.LocalDim.Interior
import QuenchedIntermittency.Ext.UpdB.LocalDim.InteriorRate
import QuenchedIntermittency.Ext.UpdB.LocalDim.LargeCell
import QuenchedIntermittency.Ext.UpdB.LocalDim.Orders
import QuenchedIntermittency.Zero.Limits.Rates

/-! # A point of small local dimension (Theorem 3.17, Step 6)

Nested cells `U_{l+1}` of positive mass, the closure of each in the previous one, inside cells of depth
`N_l` with a large coefficient; the common point of their closures has lower local dimension at most
`d + γ - 2b` (`sections/11-large.tex:64-73`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Nested sets with a mass bound at one new small radius each have a common point of small lower
local dimension. -/
private theorem qidim_exists_nested {m : Measure (Vec d)} {s : ℝ} {good : Set (Vec d) → Prop}
    {U₀ : Set (Vec d)} (h₀ : good U₀) (hne : ∀ U, good U → U.Nonempty)
    (hbd : Bornology.IsBounded U₀)
    (step : ∀ U, good U → ∀ l : ℕ, ∃ U', good U' ∧ closure U' ⊆ U ∧ ∃ N : ℕ, l ≤ N ∧
      ∀ x ∈ closure U', ENNReal.ofReal (((3 : ℝ) ^ (-(N : ℤ))) ^ (s + 1 / ((l : ℝ) + 1))) ≤
        m (Metric.ball x ((3 : ℝ) ^ (-(N : ℤ))))) :
    ∃ x ∈ U₀, MatrixChaos.lowerLocalDim m x ≤ (s : EReal) := by
  choose! f hgood hcl N hN hmass using step
  let V : ℕ → Set (Vec d) := fun l ↦ Nat.rec U₀ (fun l U ↦ f U l) l
  have hV (l : ℕ) : good (V l) := by
    induction l with
    | zero => exact h₀
    | succ l ih => exact hgood _ ih l
  have hVs (l : ℕ) : closure (V (l + 1)) ⊆ V l := hcl _ (hV l) l
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun l ↦ closure (V l)) (fun l ↦ (hVs l).trans subset_closure) (fun l ↦ (hne _ (hV l)).closure)
    hbd.isCompact_closure fun _ ↦ isClosed_closure
  rw [Set.mem_iInter] at hx
  refine ⟨x, hVs 0 (hx 1), EReal.le_of_forall_lt_iff_le.1 fun s' hs' ↦ ?_⟩
  have hs : 0 < s' - s := sub_pos.2 (EReal.coe_lt_coe_iff.1 hs')
  have hNt : Tendsto (fun l ↦ N (V l) l) atTop atTop :=
    tendsto_atTop_mono (fun l ↦ hN _ (hV l) l) tendsto_id
  have hpow : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (-(n : ℤ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ by
      rw [Set.mem_Ioi]; positivity⟩
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).congr fun n ↦ ?_
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hr := hpow.comp hNt
  refine liminf_le_of_frequently_le' (hr.frequently (Eventually.frequently ?_))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hs),
    hr.eventually (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))] with l hl hl₁
  by_contra hlt
  have h := (qidim_le_logQuot_iff hl₁.1 hl₁.2 _).1 (not_le.1 hlt).le
  have h' := (hmass _ (hV l) l x (hx (l + 1))).trans h
  rw [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hl₁.1.le _)] at h'
  replace h' := (Real.rpow_le_rpow_left_iff_of_base_lt_one hl₁.1 hl₁.2).1 h'
  linarith only [h', hl]

/-- The mass of a cell with coefficient at least `3^{qN}` (`11-large.tex:66`). -/
private theorem qidim_mass_of_large {D C q s ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hs : D - 2 * q + ε ≤ s) {F : ℕ → (Fin d → ℤ) → ℝ} {A : ℕ → Set (Fin d → ℤ)}
    {Q : ℕ → (Fin d → ℤ) → ℝ≥0∞}
    (hmass : ∀ᶠ N : ℕ in atTop, ∀ y ∈ A N, ENNReal.ofReal (F N y ^ 2) ≤
      ENNReal.ofReal (C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (D * N)) * Q N y) :
    ∀ᶠ N : ℕ in atTop, ∀ y ∈ A N, (3 : ℝ) ^ (q * N) ≤ F N y →
      ENNReal.ofReal (((3 : ℝ) ^ (-(N : ℤ))) ^ s) ≤ Q N y := by
  have hpoly : ∀ᶠ N : ℕ in atTop, C * ((N : ℝ) + 3) ^ 12 ≤ (3 : ℝ) ^ (ε * N) := by
    have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 12
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hε)).comp_tendsto (tendsto_add_atTop_nat 3)
    filter_upwards [h.bound (show 0 < (C * ((3 : ℝ) ^ ε) ^ 3)⁻¹ by positivity)] with N hN
    simp only [Function.comp_apply] at hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_add,
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hN
    push_cast at hN
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hp : (0 : ℝ) < ((3 : ℝ) ^ ε) ^ 3 := by positivity
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) hN) hp
    ring
  filter_upwards [hmass, hpoly] with N hN hp y hy hq
  have hc : 0 < C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (D * N) := by positivity
  have h₁ : C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (D * N) * ((3 : ℝ) ^ (-(N : ℤ))) ^ s ≤ F N y ^ 2 := by
    calc _ ≤ (3 : ℝ) ^ (ε * N) * (3 : ℝ) ^ (D * N) * (3 : ℝ) ^ (-(N : ℝ) * s) := by
          rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
          push_cast
          gcongr
      _ = (3 : ℝ) ^ ((ε + D - s) * N) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ (3 : ℝ) ^ (q * N * 2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg N)
      _ = ((3 : ℝ) ^ (q * N)) ^ 2 := by
          rw [Real.rpow_mul (by norm_num) (q * N) 2, Real.rpow_two]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hq 2
  have h₂ := (ENNReal.ofReal_le_ofReal h₁).trans (hN y hy)
  rw [ENNReal.ofReal_mul hc.le] at h₂
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 h₂

/-- The nested cells of Step 6 of the proof of Theorem 3.17 (`11-large.tex:64-73`) for one realization, from a
lower bound `b` of the rate of the largest coefficient on every cell of `A_*` with positive mass
(`12-order.tex:579`): `m` is the slope energy measure and `F n y` the coefficient of the cell of scale `n`
with index `y`. -/
theorem qidim_exists_point_le_of_max_rate {m : Measure (Vec d)} {F : ℤ → (Fin d → ℤ) → ℝ}
    {b D C : ℝ} (hC : 0 < C)
    (hnull : ∀ (n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 0 →
      m (frontier (cube (latticePt n y) n)) = 0)
    (hmax : ∀ (m' : ℤ) (z : Fin d → ℤ), cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
      0 < m (cube (latticePt m' z) m') → (b : EReal) ≤ lowerLogRate (fun k ↦
        ⨆ y ∈ {y : Fin d → ℤ | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'},
          ENNReal.ofReal (F (-((k : ℤ) + 2)) y)))
    (hmass : ∀ᶠ N : ℕ in atTop, ∀ y ∈ cellIndex d (-(N : ℤ)) 0,
      ENNReal.ofReal (F (-(N : ℤ)) y ^ 2) ≤
        ENNReal.ofReal (C * ((N : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (D * N)) *
          m (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))))
    (hpos : 0 < m (cube 0 (-2))) :
    ∃ x ∈ cube (0 : Vec d) (-2),
      MatrixChaos.lowerLocalDim m x ≤ ((D - 2 * b : ℝ) : EReal) := by
  have h20 : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset _ (by norm_num)
  have hzero : latticePt (-2) (0 : Fin d → ℤ) = (0 : Vec d) := TwoLevel.latticePt_zero _
  let good : Set (Vec d) → Prop := fun U ↦ ∃ (n : ℤ) (y : Fin d → ℤ),
    U = cube (latticePt n y) n ∧ U ⊆ cube 0 (-2) ∧ 0 < m U
  refine qidim_exists_nested (good := good) ⟨-2, 0, by rw [hzero], Set.Subset.rfl, hpos⟩ ?_ ?_ ?_
  · rintro U ⟨-, -, -, -, hU⟩
    exact nonempty_of_measure_ne_zero hU.ne'
  · rw [Dimension.cube_eq_ball]
    exact Metric.isBounded_ball
  rintro U ⟨m', z, rfl, hU, hUpos⟩ l
  have hε : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
  set ε : ℝ := 1 / ((l : ℝ) + 1)
  have hlarge := qidim_exists_of_lt_max_rate (hmax m' z hU hUpos)
    (sub_lt_self b (show 0 < ε / 4 by positivity))
  have hm := qidim_mass_of_large (s := D - 2 * b + ε) (q := b - ε / 4) hC (half_pos hε)
    (by linarith only) hmass
  obtain ⟨k, hk, ⟨y, hyU, hy⟩, hkl⟩ := ((tendsto_add_atTop_nat 2).eventually hm |>.and
    (hlarge.and (eventually_ge_atTop (max l (-m').toNat)))).exists
  have hkl₁ := (le_max_left _ _).trans hkl
  have hkl₂ := (le_max_right _ _).trans hkl
  have hcast : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by push_cast; rfl
  have hQU : cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ⊆ cube (latticePt m' z) m' :=
    qidim_subcell (by omega) hyU
  have hQmass := hk y (by
    rw [hcast]
    exact ivcells_mem_cellIndex.2 (h20 (hU hyU))) (by
    rw [hcast]
    push_cast
    exact hy)
  rw [hcast] at hQmass
  have hQpos : 0 < m (cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))) :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).trans_le hQmass
  obtain ⟨N', y', -, hcl, hpos'⟩ := qidim_exists_interior_cell
    (cube_isDomain (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))).1 hQpos 0
    fun n w hw ↦ hnull n w (subset_closure.trans (hw.trans (hQU.trans (hU.trans h20))))
  refine ⟨_, ⟨_, y', rfl, subset_closure.trans (hcl.trans (hQU.trans hU)), hpos'⟩, hcl.trans hQU,
    k + 2, by omega, fun x hx ↦ ?_⟩
  rw [hcast]
  refine hQmass.trans (measure_mono ?_)
  have hx' := hcl hx
  rw [Dimension.cube_eq_ball] at hx' ⊢
  refine Metric.ball_subset_ball' ?_
  have := Metric.mem_ball'.1 hx'
  rw [dist_comm] at this
  rw [dist_comm]
  linarith only [this]

end

end QuenchedIntermittency
