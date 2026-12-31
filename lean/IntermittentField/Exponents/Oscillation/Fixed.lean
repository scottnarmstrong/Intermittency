module

public import IntermittentField.Exponents.Oscillation.Window
public import IntermittentField.Exponents.Oscillation.Cover
public import IntermittentField.Frozen.Defs.cubeMatrix
import IntermittentField.Frozen.eq_cubeMatrix_iff
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Prelim.Measurability.Cutoff

/-!
# The windows `(Id, 3^{-(k+5)} m, -(k+3))` and the cells of their inner cubes (08:178-179)
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The window `(Id, 3^{-(k+5)} m, -(k+3))`. -/
@[expose] noncomputable def exoscWindowAt (k : ℕ) (m : Fin d → ℤ) : Window d :=
  ⟨1, latticePt (-((k : ℤ) + 5)) m, -((k : ℤ) + 3), ⟨m, by
    rw [show -((k : ℤ) + 3) - 2 = -((k : ℤ) + 5) by ring]; rfl⟩⟩

/-- The window `(Id, 3^{-5} m, -3)`. -/
@[expose] noncomputable def exoscWindow (m : Fin d → ℤ) : Window d := exoscWindowAt 0 m

theorem exoscWindowAt_carrier (k : ℕ) (m : Fin d → ℤ) :
    (exoscWindowAt k m).carrier = cube (latticePt (-((k : ℤ) + 5)) m) (-((k : ℤ) + 3)) :=
  compare_rotCube_one _ _

theorem exoscWindow_carrier (m : Fin d → ℤ) : (exoscWindow m).carrier = cube (latticePt (-5) m) (-3) :=
  exoscWindowAt_carrier 0 m

variable [NeZero d]

/-- The cells of the inner cube of `exoscWindowAt k m` are the cells `3^t m + z`, `z ∈ cellIndex d n (-(k+5))`. -/
theorem exosc_window_sum_gen (M : ABKModel d) (k t : ℕ) (m : Fin d → ℤ) (e' ξ : Vec d) (p : ℝ) (ω : ℤ → ShellField d)
    (hsub : (exoscWindowAt k m).carrier ⊆ cube 0 0) :
    ∑ᶠ z ∈ cellIndex d (-((t : ℤ) + (k + 5))) (-((k : ℤ) + 5)), |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0
        (cube (latticePt (-((t : ℤ) + (k + 5))) fun i ↦ 3 ^ t * m i + z i) (-((t : ℤ) + (k + 5)))) ω) ξ)| ^ p =
      3 ^ (d * t) * windowCellMoment (-((t : ℤ) + (k + 5))) e' p (exoscWindowAt k m) (solutionGrad (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) := by
  set n : ℤ := -((t : ℤ) + (k + 5)) with hn
  have hS : cellIndex d n ((exoscWindowAt k m).scale - 2) = cellIndex d n (-((k : ℤ) + 5)) := by
    rw [show (exoscWindowAt k m).scale - 2 = -((k : ℤ) + 5) by
      change -((k : ℤ) + 3) - 2 = _; ring]
  have hn2 : n + 2 ≤ (exoscWindowAt k m).scale := by change n + 2 ≤ -((k : ℤ) + 3); omega
  have hncard : ((cellIndex d n (-((k : ℤ) + 5))).ncard : ℝ) = 3 ^ (d * t) := by
    rw [TwoLevel.ncard_cellIndex_eq_pow (by omega : n ≤ -((k : ℤ) + 5))]
    have : (-((k : ℤ) + 5) - n).toNat = t := by omega
    rw [this]; push_cast; rfl
  have hpos : (0 : ℝ) < 3 ^ (d * t) := by positivity
  rw [windowCellMoment, hS, hncard, mul_div_cancel₀ _ hpos.ne']
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hc : (exoscWindowAt k m).centre + (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) =
      latticePt n (fun i ↦ 3 ^ t * m i + z i) := by
    funext i
    simp only [exoscWindowAt, latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have : (3 : ℝ) ^ (-((k : ℤ) + 5)) = 3 ^ n * 3 ^ t := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [this]; ring
  have hcell : rotCube ((exoscWindowAt k m).rot : Mat d) ((exoscWindowAt k m).centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n =
      cube (latticePt n (fun i ↦ 3 ^ t * m i + z i)) n := by
    rw [← hc]
    exact compare_rotCube_one _ _
  have hz' : z ∈ cellIndex d n ((exoscWindowAt k m).scale - 2) := hS ▸ hz
  have hsubcell : cube (latticePt n (fun i ↦ 3 ^ t * m i + z i)) n ⊆ cube 0 0 := by
    rw [← hcell]
    exact (cell_subset_carrier hn2 hz').trans hsub
  have hmat := (eq_cubeMatrix_iff M.nu_pos 0 0 (cube (latticePt n (fun i ↦ 3 ^ t * m i + z i)) n)
    (cube_isDomain _ _) hsubcell ω _).1 rfl ξ
  have hrot : matVecMul ((exoscWindowAt k m).rot : Mat d) e' = e' := by
    simp only [exoscWindowAt]
    exact Homogenization.matVecMul_one e'
  rw [hmat, hrot, hcell]
  rfl

/-- The cells of the inner cube of `exoscWindow m` are the cells `3^t m + z`, `z ∈ cellIndex d n (-5)`. -/
theorem exosc_window_sum (M : ABKModel d) (t : ℕ) (m : Fin d → ℤ) (e' ξ : Vec d) (p : ℝ) (ω : ℤ → ShellField d)
    (hsub : (exoscWindow m).carrier ⊆ cube 0 0) :
    ∑ᶠ z ∈ cellIndex d (-((t : ℤ) + 5)) (-5), |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0
        (cube (latticePt (-((t : ℤ) + 5)) fun i ↦ 3 ^ t * m i + z i) (-((t : ℤ) + 5))) ω) ξ)| ^ p =
      3 ^ (d * t) * windowCellMoment (-((t : ℤ) + 5)) e' p (exoscWindow m) (solutionGrad (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0) := by
  have h := exosc_window_sum_gen M 0 t m e' ξ p ω hsub
  simp only [Nat.cast_zero, zero_add] at h
  exact h

/-- The cell moments of the windows `exoscWindowAt k m`, `|m_i| ≤ N`, bound the weighted sum over the cells meeting
`W ⊆ {|x|_∞ ≤ N 3^{-(k+5)}}` (Step 1 of Lemma 8.5, at a fixed viscosity), given the bound of the flat observables. -/
theorem exosc_cells_nu_gen (M : ABKModel d) (Cδ C2 : ℝ) (t k N : ℕ) (hN : 2 * N + 9 ≤ 3 ^ (k + 5))
    {W : Set (Vec d)} (hW : W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (k + 5)))
    {e' : Vec d} (he' : e' ≠ 0) {p : ℝ} (hp : 0 < p)
    {ξ : Vec d} (hξ : vecNorm ξ = 1) (S : ℝ≥0∞)
    (hflat : ∀ m : Fin d → ℤ, (∀ i, |m i| ≤ N) →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu (-((t : ℤ) + (k + 5))) e' p 0 (exoscWindowAt k m) ω
          ∂M.P.toMeasure ≤
        ENNReal.ofReal C2 * S) :
    ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
        (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty},
        (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) * |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0
          (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5)))) ω) ξ)| ^ p) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ p * C2) * S := by
  classical
  set n : ℤ := -((t : ℤ) + (k + 5)) with hn
  set box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N) with hbox
  have hcard : box.card = (2 * N + 1) ^ d := by
    have : ((N : ℤ) + 1 + N).toNat = 2 * N + 1 := by omega
    simp [hbox, Fintype.card_piFinset, this]
  have hmem : ∀ m ∈ box, ∀ i, |m i| ≤ (N : ℤ) := fun m hm i ↦ by
    have := (Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 hm) i)); exact abs_le.2 this
  have hwin : ∀ m ∈ box, (exoscWindowAt k m).carrier ⊆ cube 0 0 := by
    intro m hm x hx
    rw [exoscWindowAt_carrier, mem_cube_iff_norm_sub_lt] at hx
    rw [mem_cube_iff_norm_sub_lt, sub_zero]
    have h3 : ∀ j : ℕ, (3 : ℝ) ^ (-((k : ℤ) + j)) = (3 ^ (k + j))⁻¹ := fun j ↦ by
      rw [zpow_neg, ← zpow_natCast]; push_cast; rfl
    have h35 := h3 5
    have h33 := h3 3
    push_cast at h35 h33
    have hc : ‖latticePt (-((k : ℤ) + 5)) m‖ ≤ N / 3 ^ (k + 5) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) _), h35, div_eq_inv_mul]
      have : |(m i : ℝ)| ≤ N := by exact_mod_cast hmem m hm i
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hN' : (2 * (N : ℝ) + 9) / 3 ^ (k + 5) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hN
    have h9 : (3 : ℝ) ^ (-((k : ℤ) + 3)) = 9 / 3 ^ (k + 5) := by
      rw [h33, show k + 5 = k + 3 + 2 by ring, pow_add _ (k + 3)]; field_simp; norm_num
    rw [h9] at hx
    have he : (2 * (N : ℝ) + 9) / 3 ^ (k + 5) = 2 * (N / 3 ^ (k + 5)) + 9 / 3 ^ (k + 5) := by ring
    calc ‖x‖ ≤ ‖x - latticePt (-((k : ℤ) + 5)) m‖ + ‖latticePt (-((k : ℤ) + 5)) m‖ :=
          norm_le_norm_sub_add _ _ |>.trans_eq' rfl
      _ < 3 ^ (0 : ℤ) / 2 := by rw [zpow_zero]; linarith
  set c : ℝ := ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ p with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d n 0 |
        (cube (latticePt n y) n ∩ W).Nonempty},
        (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) * |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0
          (cube (latticePt n y) n) ω) ξ)| ^ p) ≤
      ∑ m ∈ box, ENNReal.ofReal c * flatObservable (sigmaBar M) Cδ M.nu n e' p 0 (exoscWindowAt k m) ω := by
    intro ω
    have h1 := exosc_finsum_cover_gen (d := d) t k N hW (fun y ↦ (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) *
      |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt n y) n) ω) ξ)| ^ p)
      (fun y ↦ by positivity)
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ finsum_nonneg fun z ↦ finsum_nonneg fun _ ↦ by positivity)]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hf : (cellIndex d n (-((k : ℤ) + 5))).Finite := finite_cellIndex d n _
    have hws := exosc_window_sum_gen M k t m e' ξ p ω (hwin m hm)
    have hn2 : n + 2 ≤ (exoscWindowAt k m).scale := by change n + 2 ≤ -((k : ℤ) + 3); omega
    have hmom := exosc_window_moment M Cδ (n := n) (w := exoscWindowAt k m) (hwin m hm) hn2
      (by change -((k : ℤ) + 3) ≤ 0; omega) he' hp ω ξ
    have hsc : (exoscWindowAt k m).scale = -((k : ℤ) + 3) := rfl
    rw [hsc, hξ, mul_one] at hmom
    have h27 : (3 : ℝ) ^ (-(-((k : ℤ) + 3))) = 3 ^ (k + 3) := by
      rw [neg_neg, ← zpow_natCast]; push_cast; rfl
    rw [h27, ← hc] at hmom
    have hcoef : (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) * 3 ^ (d * t) ≤ 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by push_cast; nlinarith [Nat.zero_le d, Nat.zero_le t, Nat.zero_le k])
    have hW0 := windowCellMoment_nonneg n e' p (exoscWindowAt k m) (solutionGrad (cube 0 0)
        (cube_isDomain 0 0) (coeffField M.nu 0 ω)
        (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmom
    rw [← mul_finsum_mem, hws, ← mul_assoc]
    exact mul_le_of_le_one_left hW0 hcoef
  have hmeas : ∀ m ∈ box, AEMeasurable (fun ω ↦ flatObservable (sigmaBar M) Cδ M.nu n e' p 0 (exoscWindowAt k m) ω)
      M.P.toMeasure := by
    intro m hm
    have hn2 : n + 2 ≤ (exoscWindowAt k m).scale := by change n + 2 ≤ -((k : ℤ) + 3); omega
    exact (measurable_flatObservable (mΩ := MeasurableSpace.pi) M.nu_pos (sigmaBar M) Cδ e' hn2 hp.le
      fun l _ x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)).aemeasurable
  calc _ ≤ ∫⁻ ω, ∑ m ∈ box, ENNReal.ofReal c *
        flatObservable (sigmaBar M) Cδ M.nu n e' p 0 (exoscWindowAt k m) ω ∂M.P.toMeasure := lintegral_mono hpt
    _ = ∑ m ∈ box, ENNReal.ofReal c * ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p 0 (exoscWindowAt k m) ω
          ∂M.P.toMeasure := by
        rw [lintegral_finsetSum' _ fun m hm ↦ (hmeas m hm).const_mul _]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        exact lintegral_const_mul'' _ (hmeas m hm)
    _ ≤ ∑ m ∈ box, ENNReal.ofReal c * (ENNReal.ofReal C2 * S) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul' le_rfl (hflat m (hmem m hm))
    _ = ENNReal.ofReal ((2 * N + 1) ^ d * c * C2) * S := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        rw [show (2 * (N : ℝ≥0∞) + 1) ^ d = ENNReal.ofReal ((2 * N + 1) ^ d) by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_mul zero_le_two]; simp]
        ring

/-- The cell moments of the windows `exoscWindow m`, `|m_i| ≤ 61`, bound the weighted sum over the cells meeting `½D`
(Step 1 of Lemma 8.5, at a fixed viscosity), given the bound of the flat observables. -/
theorem exosc_cells_nu (M : ABKModel d) (Cδ C2 : ℝ) (t : ℕ) {e' : Vec d} (he' : e' ≠ 0) {p : ℝ} (hp : 0 < p)
    {ξ : Vec d} (hξ : vecNorm ξ = 1) (S : ℝ≥0∞)
    (hflat : ∀ m : Fin d → ℤ, (∀ i, |m i| ≤ 61) →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu (-((t : ℤ) + 5)) e' p 0 (exoscWindow m) ω ∂M.P.toMeasure ≤
        ENNReal.ofReal C2 * S) :
    ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + 5)) 0 |
        (cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
        (3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ)) * |vecDot e' (matVecMul (cubeMatrix M.nu_pos 0 0
          (cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5))) ω) ξ)| ^ p) ∂M.P.toMeasure ≤
      ENNReal.ofReal (123 ^ d * (27 * Real.sqrt d) ^ p * C2) * S := by
  have hW : Metric.ball (0 : Vec d) (1 / 4) ⊆ Metric.closedBall 0 (((61 : ℕ) : ℝ) / 3 ^ (0 + 5)) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have h := exosc_cells_nu_gen M Cδ C2 t 0 61 (by norm_num) hW he' hp hξ S
  simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at h
  rw [show (2 * 61 + 1 : ℝ) = 123 by norm_num, show (3 : ℝ) ^ 3 = 27 by norm_num] at h
  exact h hflat

end IntermittentField
