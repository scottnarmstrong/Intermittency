module

public import IntermittentField.Exponents.Joining.Main.Grid
public import IntermittentField.Exponents.Joining.Main.Regroup
public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.solutionFun
public import IntermittentField.Exponents.Joining.Main.Cells
public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Sum.Sum
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Model.Core.Facts

/-!
# Joining, Step 2: the average of the window bounds at fixed `ν` (08:226)

If every child `v` of the base window satisfies `E 𝒞_v(∇u^ν_0[e_a]) ≤ K S E M(U_{z_*(v)}; u^ν_0[e_a])^p + c`
(the window bound), then `𝒮^ν_p(0;n) ≤ d^{p-1} ∑_a (K S Gν(a) + c)` (`exjmain_nu_bound`), where
`Gν(a) = ∑_{m ∈ Z} w_m E M(U_m; u^ν_0[e_a])^p` is the sum of (e.ex.oscsum) over the distinct points `z_*`, with `J = N₁ - k`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The children `z ∈ 𝒞_{-h}(□_0)` of the base window. -/
noncomputable def exjmain_cells (d h : ℕ) : Finset (Fin d → ℤ) :=
  (finite_cellIndex_window (d := d) (Int.natCast_nonneg h : (0 : ℤ) ≤ h)).toFinset

/-- The distinct points `z_*` (in units of `3^{-N₁+k}`) and their weights. -/
noncomputable def exjmain_Z (d : ℕ) (N₁ : ℤ) (k : ℕ) : Finset (Fin d → ℤ) :=
  (exjmain_cells d N₁.toNat).image (exjmain_zs k)

/-- The weight of the point `m`: the fraction of children whose point `z_*` is `m`. -/
noncomputable def exjmain_w (d : ℕ) (N₁ : ℤ) (k : ℕ) (m : Fin d → ℤ) : ℝ :=
  (((exjmain_cells d N₁.toNat).filter fun z ↦ exjmain_zs k z = m).card : ℝ) /
    (exjmain_cells d N₁.toNat).card

theorem exjmain_cells_card (d : ℕ) {N₁ : ℤ} (h₁ : 2 ≤ N₁) :
    (exjmain_cells d N₁.toNat).card = 3 ^ (d * N₁.toNat) := by
  rw [exjmain_cells, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex_window (d := d) (Int.natCast_nonneg _)),
    TwoLevel.ncard_cellIndex_eq_pow (by omega), sub_zero, Int.toNat_natCast]

theorem exjmain_w_nonneg (d : ℕ) (N₁ : ℤ) (k : ℕ) (m : Fin d → ℤ) : 0 ≤ exjmain_w d N₁ k m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `w_m ≤ 9^d 3^{-(N₁-k)d}`. -/
theorem exjmain_w_le (d : ℕ) {N₁ : ℤ} (h₁ : 2 ≤ N₁) (k : ℕ) (m : Fin d → ℤ) :
    exjmain_w d N₁ k m ≤ (9 : ℝ) ^ d * (3 : ℝ) ^ (-((N₁ - k) * d : ℤ)) := by
  unfold exjmain_w
  rw [exjmain_cells_card d h₁]
  have hc := exjmain_zs_card k (exjmain_cells d N₁.toNat) m
  have h3 : (0 : ℝ) < ((3 ^ (d * N₁.toNat) : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ h3]
  refine (Nat.cast_le.2 hc).trans_eq ?_
  have e1 : (9 : ℝ) ^ d = (3 : ℝ) ^ ((2 * d : ℕ) : ℤ) := by
    rw [zpow_natCast, pow_mul]; norm_num
  have e2 : ((3 ^ (d * N₁.toNat) : ℕ) : ℝ) = (3 : ℝ) ^ ((d * N₁.toNat : ℕ) : ℤ) := by
    rw [zpow_natCast]; push_cast; rfl
  rw [e1, e2, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), Nat.cast_pow, ← zpow_natCast]
  norm_num
  rw [max_eq_left (by omega : (0 : ℤ) ≤ N₁)]
  ring

/-- `M(U; u^ν_0[ξ](ω))` for the cube `U = c + □_l`. -/
noncomputable abbrev exjOsc (M : ABKModel d) (c : Vec d) (l : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  cubeOscillation (cube c l) l (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
    (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)

omit [NeZero d] in
private theorem exjmain_ball_sub_cube : Metric.ball (0 : Vec d) (1 / 4) ⊆ cube 0 0 := fun y hy ↦ by
  rw [mem_cube_iff_norm_sub_lt]
  rw [mem_ball_zero_iff] at hy
  norm_num at hy ⊢
  linarith

/-- Average of the window bounds over the children, at fixed `ν`. -/
theorem exjmain_nu_bound (M : ABKModel d) {N₁ N₂ : ℤ} (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂) (e' : Vec d) {p : ℝ}
    (hp : 1 ≤ p) (k jd : ℕ) (K S c : ℝ≥0∞)
    (hwin : ∀ (a : Fin d) (z : Fin d → ℤ), z ∈ cellIndex d 0 N₁.toNat →
      cube ((3 : ℝ) ^ (-N₁ + k) • fun i ↦ (exjmain_zs k z i : ℝ)) (-N₁ + k + jd + 4) ⊆ Metric.ball (0 : Vec d) (1 / 4) ∧
      ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p (childWindow N₁.toNat (baseWindow d 0) z)
          (exjGrad M (Pi.single a 1) ω)) ∂M.P.toMeasure ≤
        K * S * ∫⁻ ω, ENNReal.ofReal (exjOsc M ((3 : ℝ) ^ (-N₁ + k) • fun i ↦ (exjmain_zs k z i : ℝ))
          (-N₁ + k + jd + 4) (Pi.single a 1) ω) ^ p ∂M.P.toMeasure + c) :
    (∀ m ∈ exjmain_Z d N₁ k, cube (latticePt (-(N₁ - k)) m) (((jd + 4 : ℕ) : ℤ) - (N₁ - k)) ⊆
        Metric.ball (0 : Vec d) (1 / 4)) ∧
    structureFn M e' p 0 (-(N₁ + N₂)) (by omega) ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ a : Fin d,
      (K * S * ∫⁻ ω, ENNReal.ofReal (∑ m ∈ exjmain_Z d N₁ k, exjmain_w d N₁ k m *
        exjOsc M (latticePt (-(N₁ - k)) m) (((jd + 4 : ℕ) : ℤ) - (N₁ - k)) (Pi.single a 1) ω ^ p)
        ∂M.P.toMeasure + c) := by
  classical
  have hp0 : 0 ≤ p := by linarith
  have hlat : ∀ m : Fin d → ℤ, latticePt (-(N₁ - k)) m = (3 : ℝ) ^ (-N₁ + k) • fun i ↦ (m i : ℝ) := fun m ↦ by
    unfold latticePt
    rw [show -(N₁ - (k : ℤ)) = -N₁ + k by ring]
  have hl : (((jd + 4 : ℕ) : ℤ) - (N₁ - k)) = -N₁ + k + jd + 4 := by push_cast; ring
  simp only [hlat, hl]
  have hcells : ∀ z ∈ exjmain_cells d N₁.toNat, z ∈ cellIndex d 0 N₁.toNat := fun z hz ↦
    (Set.Finite.mem_toFinset _).1 hz
  have hcard : (exjmain_cells d N₁.toNat).card ≠ 0 := by
    rw [exjmain_cells_card d h₁]; positivity
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hm
    exact (hwin ⟨0, Nat.pos_of_neZero d⟩ z (hcells z hz)).1
  refine (exjmain_structureFn_le M (by omega) e' hp).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ ?_))
  rw [exjmain_tiling M h₁ h₂ e' (Pi.single a 1) p]
  have hncard : ((cellIndex d 0 N₁.toNat).ncard : ℝ≥0∞) = (exjmain_cells d N₁.toNat).card := by
    rw [exjmain_cells, Set.ncard_eq_toFinset_card _ (finite_cellIndex_window (d := d) (Int.natCast_nonneg _))]
  rw [hncard]
  set s := exjmain_cells d N₁.toNat with hs
  set I : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ ∫⁻ ω, ENNReal.ofReal (exjOsc M ((3 : ℝ) ^ (-N₁ + k) •
    fun i ↦ (exjmain_zs k z i : ℝ)) (-N₁ + k + jd + 4) (Pi.single a 1) ω) ^ p ∂M.P.toMeasure with hI
  calc ((s.card : ℝ≥0∞))⁻¹ * ∑ z ∈ s, ∫⁻ ω, ENNReal.ofReal (windowCellMoment (-(N₁ + N₂)) e' p
        (childWindow N₁.toNat (baseWindow d 0) z) (exjGrad M (Pi.single a 1) ω)) ∂M.P.toMeasure
      ≤ ((s.card : ℝ≥0∞))⁻¹ * ∑ z ∈ s, (K * S * I z + c) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun z hz ↦ (hwin a z (hcells z hz)).2)
    _ = K * S * (((s.card : ℝ≥0∞))⁻¹ * ∑ z ∈ s, I z) + c := by
        have hcc : ((s.card : ℝ≥0∞))⁻¹ * (s.card * c) = c := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hcard) (by simp), one_mul]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_add, hcc]
        ring
    _ = _ := by
        congr 2
        have hnn : ∀ m ω, 0 ≤ exjOsc M (latticePt (-(N₁ - k)) m) (((jd + 4 : ℕ) : ℤ) - (N₁ - k))
            (Pi.single a 1) ω ^ p := fun m ω ↦ Real.rpow_nonneg (exosc_cubeOscillation_nonneg _ _ _) _
        have := exjmain_regroup M.P.toMeasure s (exjmain_zs k) (fun m ω ↦ exjOsc M ((3 : ℝ) ^ (-N₁ + k) •
          fun i ↦ (m i : ℝ)) (-N₁ + k + jd + 4) (Pi.single a 1) ω ^ p) ?_ (fun m ω ↦ ?_) hcard
        · rw [Finset.sum_congr rfl fun z _ ↦ lintegral_congr fun ω ↦
            ENNReal.ofReal_rpow_of_nonneg (exosc_cubeOscillation_nonneg _ _ _) hp0, this]
          rfl
        · intro z hz
          exact (exosc_measurable_oscillation (measurableSet_cube _ _) (cube_isDomain _ _).2.1
            (ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne)
            ((exjmain_ball_sub_cube.trans' (hwin a z (hcells z hz)).1)) (Pi.single a 1) _
            ⟨M.nu, M.nu_pos⟩).pow_const p
        · exact Real.rpow_nonneg (exosc_cubeOscillation_nonneg _ _ _) _

end IntermittentField
