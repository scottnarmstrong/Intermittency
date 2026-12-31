module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Exponents.Oscillation.Sum.Mono
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Inviscid.Limit.Dict

/-!
# Step 4: children identity and monotonicity of `𝓛_j(ξ)²` in `j` (08:303).
-/

public section

namespace IntermittentField

section
/-! ### Quenched exponents, Step 4: the matrix of a cell is the average of those of its children (08:303) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

theorem quenched_latticePt_child {d : ℕ} (k : ℤ) (y w : Fin d → ℤ) :
    latticePt (k + 1) y + (3 : ℝ) ^ k • (fun a ↦ (w a : ℝ)) = latticePt k (3 • y + w) := by
  funext a
  simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add_one₀ (show (3 : ℝ) ≠ 0 by norm_num),
    nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat]
  push_cast; ring

theorem quenched_children_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (k : ℤ) (y : Fin d → ℤ), cube (latticePt (k + 1) y) (k + 1) ⊆ cube 0 0 →
        ∀ a b : Fin d, inviscidCellMatrix 0 (latticePt (k + 1) y) (k + 1) ω a b =
          cellAvg (cellIndex d k (k + 1)) (fun w ↦
            inviscidCellMatrix 0 (latticePt k (3 • y + w.1)) k ω a b) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot ↦ ?_⟩
  have hN := ivlim_neBot
  have hfin : ∀ k : ℤ, (cellIndex d k (k + 1)).Finite := fun k ↦ finite_cellIndex d _ _
  refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun y ↦ ?_
  by_cases hsub : cube (latticePt (k + 1) y) (k + 1) ⊆ cube (0 : Vec d) 0
  swap
  · exact Eventually.of_forall fun ω h ↦ absurd h hsub
  have hch : ∀ w ∈ cellIndex d k (k + 1), cube (latticePt k (3 • y + w)) k ⊆ cube 0 0 := fun w hw ↦ by
    have := (cube_cellPartition (n := k) (k := k + 1) (by omega) (latticePt (k + 1) y)).2.1 w hw
    rw [quenched_latticePt_child] at this
    refine this.trans ?_
    simpa [latticePt] using hsub
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ w ∈ cellIndex d k (k + 1), Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      cubeMatrix ν.2 0 0 (cube (latticePt k (3 • y + w)) k) ω) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (inviscidCellMatrix 0 (latticePt k (3 • y + w)) k ω)) := by
    rw [ae_ball_iff (hfin k).countable]
    exact fun w hw ↦ ((H γ hγ hle M hM hrot 0 k (3 • y + w) (hch w hw)).1)
  filter_upwards [(H γ hγ hle M hM hrot 0 (k + 1) y hsub).1, hall] with ω h1 h2 _ a b
  have h3 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ cubeMatrix ν.2 0 0 (cube (latticePt (k + 1) y) (k + 1)) ω a b)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 (cellAvg (cellIndex d k (k + 1)) (fun w ↦
        inviscidCellMatrix 0 (latticePt k (3 • y + w.1)) k ω a b))) := by
    have hf := (hfin k).to_subtype
    have := Fintype.ofFinite (cellIndex d k (k + 1))
    simp only [cellAvg, finsum_eq_sum_of_fintype]
    have : ∀ ν : {v : ℝ // 0 < v}, cubeMatrix ν.2 0 0 (cube (latticePt (k + 1) y) (k + 1)) ω a b =
        (∑ w : cellIndex d k (k + 1), cubeMatrix ν.2 0 0 (cube (latticePt k (3 • y + w.1)) k) ω a b) /
          (Nat.card (cellIndex d k (k + 1)) : ℝ) := fun ν ↦ by
      rw [exconv_cubeMatrix_children ν.2 0 k (latticePt (k + 1) y) hsub ω a b]
      simp only [cellAvg, finsum_eq_sum_of_fintype, quenched_latticePt_child]
    simp_rw [this]
    refine Tendsto.div_const (tendsto_finsetSum _ fun w _ ↦ ?_) _
    exact ((continuous_apply_apply a b).tendsto _).comp (h2 w.1 w.2)
  exact tendsto_nhds_unique (((continuous_apply_apply a b).tendsto _).comp h1) h3

end

section
/-! ### Quenched exponents, Step 4: `𝓛_j(ξ)²` is nondecreasing in `j` (08:303) -/
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ}

/-- The offsets of the children of a cell are `-1, 0, 1`. -/
theorem quenched_child_offset {k : ℤ} {w : Fin d → ℤ} (hw : w ∈ cellIndex d k (k + 1)) (a : Fin d) :
    |w a| ≤ 1 := by
  rw [ivcells_mem_cellIndex, mem_cube_iff_norm_sub_lt, sub_zero] at hw
  have h1 := (norm_le_pi_norm (latticePt k w) a).trans_lt hw
  have h2 : (3 : ℝ) ^ k * |(w a : ℝ)| < 3 ^ (k + 1) / 2 := by
    simpa [latticePt, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) k)] using h1
  rw [zpow_add_one₀ (by norm_num)] at h2
  have h3 : |(w a : ℝ)| < 3 / 2 := by
    have := zpow_pos (by norm_num : (0 : ℝ) < 3) k
    nlinarith
  have h4 : |w a| < 2 := by
    have : |(w a : ℝ)| < 2 := by linarith
    exact_mod_cast this
  omega

theorem quenched_cells_mono_det [NeZero d] {k u : ℤ} (hku : k + 1 ≤ u) (hu : u ≤ 0) (ξ : Vec d)
    {ω : ℤ → ShellField d}
    (hch : ∀ y : Fin d → ℤ, cube (latticePt (k + 1) y) (k + 1) ⊆ cube 0 0 → ∀ a b : Fin d,
      inviscidCellMatrix 0 (latticePt (k + 1) y) (k + 1) ω a b =
        cellAvg (cellIndex d k (k + 1)) (fun w ↦ inviscidCellMatrix 0 (latticePt k (3 • y + w.1)) k ω a b)) :
    ∑ᶠ y ∈ cellIndex d (k + 1) u, (3 : ℝ) ^ ((k + 1) * d) *
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (k + 1) y) (k + 1) ω) ξ) ^ (2 : ℝ) ≤
      ∑ᶠ z ∈ cellIndex d k u, (3 : ℝ) ^ (k * d) *
        vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt k z) k ω) ξ) ^ (2 : ℝ) := by
  classical
  set S := cellIndex d (k + 1) u with hS
  set T := cellIndex d k u with hT
  set C := cellIndex d k (k + 1) with hC
  have hSf : S.Finite := finite_cellIndex d _ _
  have hTf : T.Finite := finite_cellIndex d _ _
  have hCf : C.Finite := finite_cellIndex d _ _
  set v : (Fin d → ℤ) → ℝ := fun z ↦ vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt k z) k ω) ξ) ^ (2 : ℝ) with hv
  have hcard : (hCf.toFinset.card : ℝ) = 3 ^ d := by
    rw [← Set.ncard_eq_toFinset_card C hCf, hC, TwoLevel.ncard_cellIndex_eq_pow (by omega)]
    have : (k + 1 - k).toNat = 1 := by omega
    rw [this]; push_cast; simp
  have hne : hCf.toFinset.Nonempty := by
    have : 0 < hCf.toFinset.card := by
      have : (0 : ℝ) < hCf.toFinset.card := by rw [hcard]; positivity
      exact_mod_cast this
    exact Finset.card_pos.1 this
  have hpar : ∀ y ∈ S, cube (latticePt (k + 1) y) (k + 1) ⊆ cube 0 u := fun y hy ↦
    quenched_cells_subset (by omega) hy
  -- Jensen at one cell
  have hjen : ∀ y ∈ S, vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (k + 1) y) (k + 1) ω) ξ) ^ (2 : ℝ) ≤
      (hCf.toFinset.card : ℝ)⁻¹ * ∑ w ∈ hCf.toFinset, v (3 • y + w) := by
    intro y hy
    have hsub : cube (latticePt (k + 1) y) (k + 1) ⊆ cube 0 0 :=
      (hpar y hy).trans (TwoLevel.chainA_cube_subset _ hu)
    have hB := hch y hsub
    have e : matVecMul (inviscidCellMatrix 0 (latticePt (k + 1) y) (k + 1) ω) ξ =
        (hCf.toFinset.card : ℝ)⁻¹ • ∑ w ∈ hCf.toFinset, matVecMul (inviscidCellMatrix 0 (latticePt k (3 • y + w)) k ω) ξ := by
      funext a
      have hA : ∀ b : Fin d, inviscidCellMatrix 0 (latticePt (k + 1) y) (k + 1) ω a b =
          (hCf.toFinset.card : ℝ)⁻¹ * ∑ w ∈ hCf.toFinset, inviscidCellMatrix 0 (latticePt k (3 • y + w)) k ω a b := fun b ↦ by
        rw [hB a b, quenched_cellAvg_eq hCf (fun z ↦ inviscidCellMatrix 0 (latticePt k (3 • y + z)) k ω a b),
          ← Set.ncard_eq_toFinset_card C hCf]
        ring
      simp only [matVecMul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hA, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [e]
    exact exosc_norm_rpow_avg_le hCf.toFinset (fun w ↦ matVecMul (inviscidCellMatrix 0 (latticePt k (3 • y + w)) k ω) ξ)
      (by norm_num) hne
  set f : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) := fun p ↦ 3 • p.1 + p.2 with hf
  have hinj : Set.InjOn f ↑(hSf.toFinset ×ˢ hCf.toFinset) := by
    rintro ⟨y, w⟩ hp ⟨y', w'⟩ hp' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Set.Finite.mem_toFinset] at hp hp'
    have hw := fun a ↦ quenched_child_offset hp.2 a
    have hw' := fun a ↦ quenched_child_offset hp'.2 a
    have hy : y = y' := by
      funext a
      have := congrFun h a
      simp only [hf, Pi.add_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply] at this
      have h1 := abs_le.1 (hw a); have h2 := abs_le.1 (hw' a)
      omega
    subst hy
    have : w = w' := by simpa [hf] using h
    rw [this]
  have himg : ∀ p ∈ hSf.toFinset ×ˢ hCf.toFinset, f p ∈ hTf.toFinset := by
    rintro ⟨y, w⟩ hp
    simp only [Finset.mem_product, Set.Finite.mem_toFinset] at hp ⊢
    have hch' := (cube_cellPartition (n := k) (k := k + 1) (by omega) (latticePt (k + 1) y)).2.1 w hp.2
    rw [quenched_latticePt_child] at hch'
    show 3 • y + w ∈ cellIndex d k u
    rw [ivcells_mem_cellIndex]
    exact (hpar y hp.1) (hch' (by rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity))
  have hw3 : (3 : ℝ) ^ ((k + 1) * (d : ℤ)) * (hCf.toFinset.card : ℝ)⁻¹ = (3 : ℝ) ^ (k * (d : ℤ)) := by
    rw [hcard, add_mul, one_mul, zpow_add₀ (by norm_num), zpow_natCast]
    field_simp
  rw [finsum_mem_eq_finite_toFinset_sum _ hSf, finsum_mem_eq_finite_toFinset_sum _ hTf]
  calc _ ≤ ∑ y ∈ hSf.toFinset, (3 : ℝ) ^ (k * (d : ℤ)) * ∑ w ∈ hCf.toFinset, v (3 • y + w) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [← hw3, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hjen y (hSf.mem_toFinset.1 hy)) (by positivity)
    _ = ∑ p ∈ hSf.toFinset ×ˢ hCf.toFinset, (3 : ℝ) ^ (k * (d : ℤ)) * v (f p) := by
        rw [Finset.sum_product]
        simp only [Finset.mul_sum, hf]
    _ = ∑ z ∈ (hSf.toFinset ×ˢ hCf.toFinset).image f, (3 : ℝ) ^ (k * (d : ℤ)) * v z :=
        (Finset.sum_image (f := fun z ↦ (3 : ℝ) ^ (k * (d : ℤ)) * v z) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz; exact himg p hp)
        (fun z _ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (vecNorm_nonneg _) _))

end

end IntermittentField
