module

public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import Mathlib.Topology.MetricSpace.Thickening
public import ScalarMultifractal.Oscillation.Recursion.Moment
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Oscillation.Depth.Bands
import ScalarMultifractal.Oscillation.Depth.CellSum
import ScalarMultifractal.Oscillation.Depth.Moments
import ScalarMultifractal.Oscillation.Depth.Recursion
import ScalarMultifractal.Oscillation.Mixed.Main
import ScalarMultifractal.Oscillation.Recursion.Bands
import ScalarMultifractal.Oscillation.Recursion.Neighbour
import ScalarMultifractal.Oscillation.Window.Geometry

/-!
# The recursion for the oscillation moment

`sections/06-pressure.tex:121-124`, (e.pr.recursion): with `V(m, K)^p = ∑_{I ∩ K ≠ ∅} |I| 𝔼 (3^m osc_I u_ξ)^p`,
`V(m, K') ≤ a (m+3)^C 𝒮⁰_p(m)^{1/p} + ½ V(m', K'^{+3^{-m'}})`, `m' = m - h - ⌈2 log₃(9m+10)⌉ - j_d - 6`, uniformly in
the law, the unit slope, `p ∈ [1, P]` and the subsets `K'` of a compact `K₁ ⊆ D`, for `m ≥ m₁(K₁, γ)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
  ScalarMultifractal.Oscillation.Window
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Recursion

/-- The cost of the short depths `j < J_m = max {h, ⌈B log₃(m+3)⌉}` is a power of `m + 3`. -/
private theorem short_cost_le {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (h m j : ℕ)
    (hj : j < max h ⌈B * Real.logb 3 ((m : ℝ) + 3)⌉₊) :
    A * (3 : ℝ) ^ (D * j) ≤ max (A * (3 ^ (h + 1)) ^ D) (B * D) * ((m : ℝ) + 3) ^ max (A * (3 ^ (h + 1)) ^ D) (B * D) := by
  have hm : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith only [m.cast_nonneg (α := ℝ)]
  have h1 : (3 : ℝ) ^ j ≤ 3 ^ (h + 1) * ((m : ℝ) + 3) ^ B :=
    (pow_le_pow_right₀ (by norm_num) hj.le).trans (Depth.three_pow_bandDepth_le hB h m)
  have h2 : (3 : ℝ) ^ (D * j) ≤ (3 ^ (h + 1)) ^ D * ((m : ℝ) + 3) ^ (B * D) := by
    rw [mul_comm D, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 hD
  calc _ ≤ A * ((3 ^ (h + 1)) ^ D * ((m : ℝ) + 3) ^ (B * D)) := mul_le_mul_of_nonneg_left h2 hA
    _ = A * (3 ^ (h + 1)) ^ D * ((m : ℝ) + 3) ^ (B * D) := by ring
    _ ≤ _ := mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hm (le_max_right _ _)) (by positivity)
        (le_max_of_le_left (by positivity))

/-- The middle band, after the passage from the cubes `U_*` to the cells of scale `-m'`. -/
private theorem middle_cost_le {d : ℕ} {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (m j : ℕ) {X Y R : ℝ≥0∞}
    (hX : X ≤ 1 * (6 ^ d) ^ p * Y) :
    ENNReal.ofReal (C * ((m : ℝ) + 3) ^ C * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) * X ^ (1 / p) + R ≤
      ENNReal.ofReal (6 ^ d * C * ((m : ℝ) + 3) ^ (6 ^ d * C) * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) * Y ^ (1 / p) + R := by
  have hinv : 0 ≤ 1 / p := by positivity
  have h6 : (1 : ℝ) ≤ 6 ^ d := one_le_pow₀ (by norm_num)
  have hm : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith only [m.cast_nonneg (α := ℝ)]
  have h1 : X ^ (1 / p) ≤ ENNReal.ofReal (6 ^ d) * Y ^ (1 / p) := by
    refine (ENNReal.rpow_le_rpow hX hinv).trans_eq ?_
    rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  refine add_le_add ((mul_le_mul' le_rfl h1).trans ?_) le_rfl
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h2 : ((m : ℝ) + 3) ^ C ≤ ((m : ℝ) + 3) ^ (6 ^ d * C) :=
    Real.rpow_le_rpow_of_exponent_le hm (le_mul_of_one_le_left hC h6)
  calc _ = 6 ^ d * C * (3 : ℝ) ^ (1 / 2 * (j : ℝ)) * ((m : ℝ) + 3) ^ C := by ring
    _ ≤ 6 ^ d * C * (3 : ℝ) ^ (1 / 2 * (j : ℝ)) * ((m : ℝ) + 3) ^ (6 ^ d * C) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- A lattice cube which meets `K` lies in the closed neighbourhood of `K` of radius its side. -/
private theorem cube_subset_cthickening {d : ℕ} {c : Vec d} {n : ℤ} {K : Set (Vec d)} (h : (cube c n ∩ K).Nonempty) :
    cube c n ⊆ Metric.cthickening ((3 : ℝ) ^ n) K := by
  obtain ⟨x, hx, hxK⟩ := h
  exact subset_closure.trans ((Cells.closure_cube_subset_closedBall (subset_closure hx)).trans
    (Metric.closedBall_subset_cthickening hxK _))

/-- A weighted sum of integrals is at most the integral of the weighted sum, without measurability. -/
private theorem sum_mul_lintegral_le {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset ι) (w : ι → ℝ≥0∞)
    (f : ι → Ω → ℝ≥0∞) : ∑ i ∈ S, w i * ∫⁻ ω, f i ω ∂μ ≤ ∫⁻ ω, ∑ i ∈ S, w i * f i ω ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add (lintegral_const_mul_le _ _) ih).trans (le_lintegral_add _ _)

/-- **The recursion (e.pr.recursion).** `j_d` depends on `d`, the threshold `γ₀` on the data and `P`, and `a`, `C`, `m₁` also on
`γ` and the compact set `K₁`; they are uniform in the law, `ξ`, `p ∈ [1, P]` and `K' ⊆ K₁`. -/
theorem exists_recursion (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ jd : ℕ, ∀ P : ℝ, 1 ≤ P → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ K₁ : Set (Vec d), IsCompact K₁ → K₁ ⊆ cube 0 0 → ∃ a C : ℝ, 0 ≤ a ∧ 0 ≤ C ∧ ∃ m₁ : ℕ, 2 ≤ m₁ ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ p ∈ Set.Icc 1 P, ∀ e' : Vec d, vecNorm e' = 1 → ∀ m : ℕ, m₁ ≤ m → ∀ (hm2 : 2 ≤ (m : ℤ)), ∀ K' ⊆ K₁, ∀ m' : ℕ,
    m' = m - ((blockLength κ γ).toNat + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉₊ + jd + 6) →
    oscMoment M ξ p m K' ^ (1 / p) ≤
      ENNReal.ofReal (a * ((m : ℝ) + 3) ^ C) * inviscidStructureFn M e' p m hm2 ^ (1 / p) +
        2⁻¹ * oscMoment M ξ p m' (Metric.cthickening (1 * (3 : ℝ) ^ (-(m' : ℤ))) K') ^ (1 / p) := by
  obtain ⟨Cd, hCd, HD⟩ := Depth.exists_rpow_sum_osc_le d
  obtain ⟨jd, hjd, HX⟩ := Mixed.exists_mixed_sum d hd cstar hcstar κ hκ
  refine ⟨jd, fun P hP ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, HX⟩ := HX P hP
  obtain ⟨γ₂, hγ₂, HS⟩ := exists_short_band d hd cstar hcstar P hP
  obtain ⟨γ₃, C₄, hγ₃, hC₄, HF⟩ := exists_far_band d hd cstar hcstar.1 P hP
  obtain ⟨γ₄, hγ₄, HM⟩ := exists_aemeasurable_cellSlope d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HE⟩ := exists_aemeasurable_ediam d hd cstar hcstar.1
  obtain ⟨γ₆, hγ₆, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ₇, hγ₇, HG⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ (min γ₆ γ₇)), by positivity, fun γ hγ hle K₁ hK₁ hK₁D ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆, h₇⟩ := hle
  obtain ⟨C, hC, HX⟩ := HX γ hγ h₁
  obtain ⟨α, -, HL⟩ := HL γ hγ h₆
  obtain ⟨B, hB, mB, HB⟩ := Depth.exists_recursion_of_bands hCd.le (show 0 ≤ 6 ^ d * C by positivity)
  obtain ⟨δ, hδ, hδK⟩ := hK₁.exists_cthickening_subset_open (cube_isDomain (0 : Vec d) 0).1 hK₁D
  obtain ⟨A, hA, HS⟩ := HS γ hγ h₂ _ hK₁.cthickening hδK
  obtain ⟨mX, HX⟩ := HX K₁ hK₁ hK₁D
  set h : ℕ := (blockLength κ γ).toNat with hh
  obtain ⟨mG, hmG2, HW⟩ := exists_window_geometry hδ hδK h hjd
  obtain ⟨mS, HZ⟩ := exists_scale_le h jd 0
  set C₁ : ℝ := max (A * (3 ^ (h + 1)) ^ (d + P)) (B * (d + P)) with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_of_le_left (by positivity)
  obtain ⟨a, ha, HB⟩ := HB C₁ C C₄ hC₁0 hC.le hC₄.le
  refine ⟨a, C₁, ha, hC₁0, max (max mB mX) (max mG mS), hmG2.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro M hM hrot ξ hξ p hp e' he' m hm hm2 K' hK' m' hm'
  simp only [max_le_iff] at hm
  obtain ⟨⟨hmB, hmX⟩, hmG, hmS⟩ := hm
  have hp0 : 0 < p := zero_lt_one.trans_le hp.1
  -- the scales
  have hlog : 0 ≤ 2 * Real.logb 3 (9 * (m : ℝ) + 10) :=
    mul_nonneg zero_le_two (Real.logb_nonneg (by norm_num) (by linarith only [m.cast_nonneg (α := ℝ)]))
  have hceil := Int.natCast_ceil_eq_ceil hlog
  set g : ℤ := h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ with hg
  have hs0 := HZ m hmS g hg
  have hs : 2 - (m : ℤ) + g + jd + 4 = -(m' : ℤ) := by omega
  have hg0 : 0 ≤ g := by omega
  -- the cells
  choose z hz using fun y : Fin d → ℤ ↦ exists_nearest (2 - (m : ℤ) + g) (latticePt (-(m : ℤ)) y)
  set S := (finite_cellsNear m K').toFinset with hS
  have hSm : ∀ y ∈ S, y ∈ cellsNear m K' := fun y hy ↦ (finite_cellsNear m K').mem_toFinset.1 hy
  have hSK : ∀ y ∈ S, (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K₁).Nonempty := fun y hy ↦
    (cellsNear_mono m hK' (hSm y hy)).2
  have hSD : ∀ y ∈ S, cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ cube 0 0 := fun y hy ↦ cell_subset_unit (hSm y hy).1
  have hw := Depth.sum_volume_cells_le_one m fun y hy ↦ (hSm y hy).1
  have hW : ∀ y ∈ S, cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ Metric.cthickening δ K₁ ∧
      cube (latticePt (2 - (m : ℤ) + g) (z y)) (-(m' : ℤ)) ⊆ cube 0 0 ∧
      cube (latticePt (2 - (m : ℤ) + g) (z y)) (-(m' : ℤ)) ⊆ Metric.cthickening (1 * (3 : ℝ) ^ (-(m' : ℤ))) K' := by
    intro y hy
    obtain ⟨-, -, hsδ, hWQ, hQU, -, hUD⟩ := HW m hmG g hg y (hSK y hy) (z y) (hz y)
    rw [hs] at hsδ hQU hUD
    refine ⟨(cube_subset_cthickening (hSK y hy)).trans (Metric.cthickening_mono
      ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hsδ) K₁), hUD, ?_⟩
    rw [one_mul]
    refine cube_subset_cthickening ((hSm y hy).2.mono (Set.inter_subset_inter_left _ ?_))
    rw [cellWindow_carrier] at hWQ
    exact (TwoLevel.chainA_cube_subset _ (by omega)).trans (hWQ.trans hQU)
  -- Minkowski's inequality
  have hU := HD M.P.toMeasure (fun ω ↦ inviscidSolution 0 ξ ω) (fun c n ω ↦ matVecMul (inviscidCellMatrix 0 c n ω) ξ)
    (fun ω ↦ continuous_inviscidSolution 0 ξ ω)
    ((HL M hM hrot).2.mono fun ω hω c n ↦
      exosc_faceGrad_inviscid ξ (exosc_linear_sum (U := fun e ↦ inviscidSolution 0 e ω) (hω 0) ξ) c n)
    m S (fun y ↦ volume (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)))) p hp.1 fun y hy j v hv ↦ by
      have hsub : cube (latticePt (-(m : ℤ)) y + latticePt (-((m : ℤ) + j)) v) (-((m : ℤ) + j)) ⊆ cube 0 0 := ((cube_cellPartition (show -((m : ℤ) + j) ≤ -(m : ℤ) by omega)
        (latticePt (-(m : ℤ)) y)).2.1 v hv).trans (hSD y hy)
      rw [Cells.latticePt_add_latticePt (by omega)] at hsub ⊢
      exact HM γ hγ h₄ M hM hrot _ _ hsub ξ
  have hroot : ENNReal.ofReal (3 / 4) ≤ inviscidStructureFn M e' p m hm2 ^ (1 / p) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hp0, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0.le]
    exact (HG γ hγ h₇ M hM hrot p hp.1 e' he').2 m hm2
  rw [oscMoment_eq_sum]
  refine HB (1 / 2) le_rfl m (max h ⌈B * Real.logb 3 ((m : ℝ) + 3)⌉₊) hmB
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)) _ _ _ _ hroot hU (fun j hj ↦ ?_) (fun j hj hj8 ↦ ?_)
    fun j _ ↦ ?_
  · refine (HS M hM hrot ξ hξ p hp e' he' m hm2 j S fun y hy ↦ ⟨(hSm y hy).1, (hW y hy).1⟩).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (short_cost_le (by positivity) hB.le (by positivity) h m j hj)) le_rfl
  · have hmid := HX p hp.1 hp.2 M hM hrot m hmX g hg S z _ hw (fun y hy ↦ ⟨hSK y hy, hz y⟩) ξ hξ j
      ((le_max_left _ _).trans hj) hj8
    rw [hs] at hmid
    refine hmid.trans (middle_cost_le hC.le hp0 m j ((sum_mul_lintegral_le _ S _ _).trans ?_))
    exact sum_oscillation_le_oscMoment M ξ hp.1 (HE γ hγ h₅ M hM hrot ξ) (by omega) (by omega) S z (fun y _ ↦ hz y)
      (fun y hy ↦ (hW y hy).2) _ fun y _ ↦ (one_mul _).ge
  · exact HF γ hγ h₃ M hM hrot ξ hξ p hp m j S _ hw hSD

end ScalarMultifractal.Oscillation.Recursion
