module

public import ScalarMultifractal.One.Diff.Moments.Window
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Moments.Window.Spatial.Det
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.One.Diff.Moments.Depth

/-! # The sum of the powers `5/4` of the masses of the cells (Section 14.2, Steps 2b, 2d, 2e)

Source: `sections/14b-one.tex:291-326`, for one realization. For `U = 3^L z + □_L` and one direction `ξ`, the
sum of `μ^ν_ξ(I)^{5/4}` over the cells `I` of `U` of scale `L - N` is at most `μ^ν_ξ(3^L z + □_{L+2})^{5/4}`
times the sum of a near term, with the variables `Z'_I`, `Z_w` and the maximal observables of the windows, and
a far term, with the factor `3^{-5T/8}` and the variables `Z'_I` only. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open ScalarMultifractal.Levels.Parent QuenchedIntermittency.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ} [NeZero d]

/-- `Z_w³ (∑_b S^♭_{w,e_b})^{3/4}` for the window `w` of index `v`, with the maximal observables of order `4`
for the cells of scale `n`. -/
@[expose] noncomputable def windowTerm (M : ABKModel d) (Cδ : ℝ) (z : Fin d → ℤ) (L : ℤ) (g : ℕ) (n : ℤ)
    (v : Fin d → ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  cubeError M (L + 2 - g) (gridWindow z L g v).centre ω ^ (3 : ℝ) *
    (∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) 4 0
      (gridWindow z L g v) ω) ^ (3 / 4 : ℝ)

/-- `∑_{m ≤ T} 3^{-m} ∑_w Z_w³ (∑_b S^♭_{w,e_b})^{3/4}`, with the maximal observables of order `4` for the cells
of scale `s - m`, over the windows whose inner cubes tile `3U`, `U = 3^L z + □_L`. -/
@[expose] noncomputable def windowFactor (M : ABKModel d) (Cδ : ℝ) (z : Fin d → ℤ) (L : ℤ) (g : ℕ) (s : ℤ)
    (T : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ))) *
    ∑ v ∈ (finite_cellIndex d (L - g) (L + 1)).toFinset, windowTerm M Cδ z L g (s - m) v ω

/-- `3^x` in `ℝ≥0∞`. -/
private noncomputable def pw (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ x)

private theorem pw_mul (x y : ℝ) : pw x * pw y = pw (x + y) := by
  rw [pw, pw, pw, ← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by norm_num)]

private theorem pw_rpow (x : ℝ) {p : ℝ} (hp : 0 ≤ p) : pw x ^ p = pw (x * p) := by
  rw [pw, pw, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, Real.rpow_mul (by norm_num)]

private theorem pw_ne (x : ℝ) : pw x ≠ 0 ∧ pw x ≠ ∞ :=
  ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top⟩

private theorem div_pw (a : ℝ≥0∞) (x : ℝ) : a / pw x = a * pw (-x) := by
  rw [ENNReal.div_eq_inv_mul, mul_comm]
  congr 1
  rw [pw, pw, ← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg (by norm_num)]

private theorem pw_mono {x y : ℝ} (h : x ≤ y) : pw x ≤ pw y :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)

private theorem three_pow_eq_pw (n : ℕ) : (3 : ℝ≥0∞) ^ n = pw n := by
  rw [pw, Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- The sum over the cells of `U` of the powers `3/2` of the projections of depth `≤ T`. -/
private theorem exists_sum_depth_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) (Cδ : ℝ) (z : Fin d → ℤ) (L : ℤ)
      (N g T : ℕ), 1 ≤ g → g ≤ N → 2 ≤ N → L + 2 ≤ 0 → cube (latticePt L z) (L + 2) ⊆ cube 0 0 →
      ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
        (∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) *
          depthEnergy (latticePt L z + latticePt (L - N) y) (L - N + 2) (viscousGrad M ω ξ) n) ^ (3 / 2 : ℝ) ≤
        ENNReal.ofReal C * pw (d * N) *
          (ENNReal.ofReal (sigmaBar M 0 / sigmaBar M (L + 2 - g)) *
            (slopeViscousMeasure M ω ξ (cube (latticePt L z) (L + 2)) * pw (-(d * (L + 2 - g : ℤ))))) ^
              (3 / 2 : ℝ) * windowFactor M Cδ z L g (L - N) T ω := by
  obtain ⟨C, hC, H⟩ := exists_window_mean_le d
  refine ⟨2 * 9 ^ d * C, by positivity, fun M ω ξ Cδ z L N g T hg hgN hN hL hsub ↦ ?_⟩
  set c := latticePt L z
  set b : Set (Vec d) → ℝ≥0∞ := fun Q ↦
    ENNReal.ofReal (vecNorm (volumeAverageVec Q (viscousGrad M ω ξ))) ^ (3 : ℝ) with hb
  set Λ := ENNReal.ofReal (sigmaBar M 0 / sigmaBar M (L + 2 - g)) *
    (slopeViscousMeasure M ω ξ (cube c (L + 2)) * pw (-(d * (L + 2 - g : ℤ)))) with hΛ
  set V := (finite_cellIndex d (L - g) (L + 1)).toFinset with hV
  let S (m : ℕ) (v : Fin d → ℤ) : ℝ≥0∞ := windowTerm M Cδ z L g (L - N - m) v ω
  have hsum (y) (hy : y ∈ (finite_cellIndex d (L - N) L).toFinset) :
      cube (c + latticePt (L - N) y) (L - N + 2) ⊆ cube 0 0 :=
    ((cube_neighbour_subset (by omega) ((Set.Finite.mem_toFinset _).1 hy)).trans
      (TwoLevel.chainA_cube_subset c (by omega))).trans hsub
  -- one window
  have hwin (m : ℕ) (v) (hv : v ∈ V) : gridSum (c + latticePt (L - g) v) (L - g) (L - N - m) b ≤
      pw (d * (N + (m + 2 : ℕ))) * (ENNReal.ofReal C * S m v * Λ ^ (3 / 2 : ℝ)) := by
    have hgeo := (gridWindow_subset z L hg ((Set.Finite.mem_toFinset _).1 hv)).2
    have hsc : (gridWindow z L g v).scale = L + 2 - g := rfl
    have hce : (gridWindow z L g v).centre = c + latticePt (L - g) v := rfl
    have h := H M ω ξ Cδ (gridWindow z L g v) (L - N - m) rfl (by rw [hsc]; omega) (by rw [hsc]; omega)
      (hgeo.trans hsub)
    rw [hsc, hce, show L + 2 - (g : ℤ) - 2 = L - g by ring] at h
    rw [hsc, hce] at hgeo
    rw [ENNReal.div_le_iff_le_mul (.inl (by positivity)) (.inl (by finiteness)), mul_comm, three_pow_eq_pw] at h
    refine h.trans (mul_le_mul' (pw_mono ?_) (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by norm_num))))
    · have : (L - g - (L - N - m)).toNat ≤ N + (m + 2) := by omega
      push_cast
      have h1 : ((L - g - (L - N - m)).toNat : ℝ) ≤ N + (m + 2) := by exact_mod_cast this
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    · rw [Cells.volume_cube_eq_ofReal]
      refine (div_pw _ _).trans_le ?_
      exact mul_le_mul' (measure_mono hgeo) le_rfl
  -- one depth
  have hdep (m : ℕ) : ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
      gridSum (c + latticePt (L - N) y) (L - N + 2) (L - N - m) b / 3 ^ (d * (m + 2)) ≤
        9 ^ d * ENNReal.ofReal C * pw (d * N) * Λ ^ (3 / 2 : ℝ) * ∑ v ∈ V, S m v := by
    have h1 := sum_gridSum_neighbour_le c (L := L) (s := L - N) (n := L - N - m) (by omega) (by omega) b
    rw [gridSum_nested c (j := L - g) (by omega) (by omega)] at h1
    have h2 := h1.trans (mul_le_mul' le_rfl (Finset.sum_le_sum (hwin m)))
    simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
    refine (mul_le_mul' le_rfl h2).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, three_pow_eq_pw]
    have e : (pw ((d * (m + 2) : ℕ) : ℝ))⁻¹ * pw (d * (N + (m + 2 : ℕ))) = pw (d * N) := by
      rw [← ENNReal.div_eq_inv_mul, div_pw, pw_mul]
      congr 1
      push_cast
      ring
    rw [← e]
    ring
  calc _ ≤ ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
        2 * ∑ m ∈ Finset.range (T + 1), pw (-(m : ℝ)) *
          (gridSum (c + latticePt (L - N) y) (L - N + 2) (L - N - m) b / 3 ^ (d * (m + 2))) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have h := rpow_sum_depthEnergy_le (c + latticePt (L - N) y) (L - N + 2) (F := viscousGrad M ω ξ)
          (fun j ↦ (integrableOn_viscousGrad M ω ξ j).mono_set (hsum y hy)) T
        rw [add_sub_cancel_right] at h
        exact h
    _ = 2 * ∑ m ∈ Finset.range (T + 1), pw (-(m : ℝ)) * ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
          gridSum (c + latticePt (L - N) y) (L - N + 2) (L - N - m) b / 3 ^ (d * (m + 2)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ 2 * ∑ m ∈ Finset.range (T + 1), pw (-(m : ℝ)) *
          (9 ^ d * ENNReal.ofReal C * pw (d * N) * Λ ^ (3 / 2 : ℝ) * ∑ v ∈ V, S m v) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun m _ ↦ mul_le_mul' le_rfl (hdep m))
    _ = _ := by
        have e : windowFactor M Cδ z L g (L - N) T ω =
            ∑ m ∈ Finset.range (T + 1), pw (-(m : ℝ)) * ∑ v ∈ V, S m v := rfl
        have e2 : ENNReal.ofReal (2 * 9 ^ d * C) = 2 * 9 ^ d * ENNReal.ofReal C := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity)]
          norm_num
        rw [e, e2]
        simp only [mul_left_comm (pw (-_)) _ (∑ v ∈ V, _), ← Finset.mul_sum]
        ring

/-- **The sum over the cells of `U`** for one realization and one direction. -/
theorem exists_sum_slope_cell_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (ξ : Vec d) (Cδ : ℝ) (z : Fin d → ℤ) (L : ℤ)
      (N g T : ℕ), 1 ≤ g → g ≤ N → 2 ≤ N → L + 2 ≤ 0 → cube (latticePt L z) (L + 2) ⊆ cube 0 0 →
      ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
        slopeViscousMeasure M ω ξ (cube (latticePt L z + latticePt (L - N) y) (L - N)) ^ (5 / 4 : ℝ) ≤
      ENNReal.ofReal C * slopeViscousMeasure M ω ξ (cube (latticePt L z) (L + 2)) ^ (5 / 4 : ℝ) *
        (ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * g) * (sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g))) ^
            (5 / 4 : ℝ) * ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 12 * (d * N) : ℝ))) *
          ((∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
              cubeError M (L - N + 2) (latticePt L z + latticePt (L - N) y) ω ^ (30 : ℝ)) ^ (1 / 6 : ℝ) *
            windowFactor M Cδ z L g (L - N) T ω ^ (5 / 6 : ℝ)) +
          ENNReal.ofReal ((3 : ℝ) ^ (-(5 / 8 * T : ℝ))) *
            ∑ y ∈ (finite_cellIndex d (L - N) L).toFinset,
              cubeError M (L - N + 2) (latticePt L z + latticePt (L - N) y) ω ^ (15 / 2 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exists_slope_cell_le d
  obtain ⟨K, hK, HK⟩ := exists_sum_depth_le d
  refine ⟨2 * C ^ (5 / 4 : ℝ) * (K ^ (5 / 6 : ℝ) + (9 ^ d) ^ (5 / 4 : ℝ)), by positivity,
    fun M ω ξ Cδ z L N g T hg hgN hN hL hsub ↦ ?_⟩
  set c := latticePt L z
  set I := (finite_cellIndex d (L - N) L).toFinset
  set μ := slopeViscousMeasure M ω ξ
  set m₀ := μ (cube c (L + 2))
  let Z (y : Fin d → ℤ) : ℝ≥0∞ := cubeError M (L - N + 2) (c + latticePt (L - N) y) ω
  let X (y : Fin d → ℤ) : ℝ≥0∞ := ∑ n ∈ Finset.range (T + 1), ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ))) *
    depthEnergy (c + latticePt (L - N) y) (L - N + 2) (viscousGrad M ω ξ) n
  let W (y : Fin d → ℤ) : ℝ≥0∞ := μ (cube (c + latticePt (L - N) y) (L - N + 2))
  set F := windowFactor M Cδ z L g (L - N) T ω
  set r := sigmaBar M (L - N + 2) / sigmaBar M 0 with hr
  have hσ (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hr0 : 0 < r := div_pos (hσ _) (hσ _)
  set A : ℝ≥0∞ := ENNReal.ofReal (C * r) * pw (d * (L - N : ℤ)) with hA
  set B : ℝ≥0∞ := ENNReal.ofReal (C * (3 : ℝ) ^ (-(T : ℝ) / 2)) with hB
  have hZ0 (y) : 0 ≤ qiresampleZ M (L - N + 2) 0 (N := 0) (fun _ ↦ c + latticePt (L - N) y) ω :=
    zero_le_one.trans (qiresampleZ_one_le M _ _ _ ω)
  have hsum (y) (hy : y ∈ I) : cube (c + latticePt (L - N) y) (L - N + 2) ⊆ cube c (L + 1) :=
    cube_neighbour_subset (by omega) ((Set.Finite.mem_toFinset _).1 hy)
  have h13 : cube c (L + 1) ⊆ cube c (L + 2) := TwoLevel.chainA_cube_subset c (by omega)
  -- one cell
  have hcell (y) (hy : y ∈ I) : μ (cube (c + latticePt (L - N) y) (L - N)) ^ (5 / 4 : ℝ) ≤
      2 * (A ^ (5 / 4 : ℝ) * (Z y ^ (5 : ℝ) * X y ^ (5 / 4 : ℝ)) +
        B ^ (5 / 4 : ℝ) * (Z y ^ (15 / 2 : ℝ) * W y ^ (5 / 4 : ℝ))) := by
    have h := H M ω ξ (c + latticePt (L - N) y) (L - N) ((hsum y hy).trans (h13.trans hsub)) T
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * r),
      ENNReal.ofReal_mul (by positivity : 0 ≤ C * (3 : ℝ) ^ (-(T : ℝ) / 2)), ENNReal.ofReal_pow (hZ0 y), ENNReal.ofReal_pow (hZ0 y), Cells.volume_cube_eq_ofReal] at h
    have h' : μ (cube (c + latticePt (L - N) y) (L - N)) ≤ A * (Z y ^ (4 : ℝ) * X y) +
        B * (Z y ^ (6 : ℝ) * W y) := by
      refine h.trans (le_of_eq ?_)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ENNReal.rpow_natCast, hA]
      simp only [Z, cubeError, X, W, pw]
      ring
    refine (ENNReal.rpow_le_rpow h' (by norm_num)).trans
      ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)).trans (mul_le_mul' ?_ (le_of_eq ?_)))
    · calc (2 : ℝ≥0∞) ^ (5 / 4 - 1 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := ENNReal.rpow_one _
    · simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 4), ← ENNReal.rpow_mul]
      norm_num
  -- the near term
  have hnear : ∑ y ∈ I, Z y ^ (5 : ℝ) * X y ^ (5 / 4 : ℝ) ≤ (∑ y ∈ I, Z y ^ (30 : ℝ)) ^ (1 / 6 : ℝ) *
      (∑ y ∈ I, X y ^ (3 / 2 : ℝ)) ^ (5 / 6 : ℝ) := by
    have h := ENNReal.inner_le_Lp_mul_Lq I (fun y ↦ Z y ^ (5 : ℝ)) (fun y ↦ X y ^ (5 / 4 : ℝ))
      (p := 6) (q := 6 / 5) (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    simp only [← ENNReal.rpow_mul] at h
    norm_num at h ⊢
    exact h
  have hX := HK M ω ξ Cδ z L N g T hg hgN hN hL hsub
  set Λ := ENNReal.ofReal (sigmaBar M 0 / sigmaBar M (L + 2 - g)) * (m₀ * pw (-(d * (L + 2 - g : ℤ)))) with hΛ
  have hAΛ : A * Λ ≤ ENNReal.ofReal C * m₀ * pw (-(d * N)) *
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * g) * (sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g))) := by
    have e1 : ENNReal.ofReal (C * r) * ENNReal.ofReal (sigmaBar M 0 / sigmaBar M (L + 2 - g)) =
        ENNReal.ofReal C * ENNReal.ofReal (sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le, hr]
      congr 1
      have := (hσ 0).ne'
      field_simp
    have e2 : pw (d * (L - N : ℤ)) * pw (-(d * (L + 2 - g : ℤ))) ≤ pw (-(d * N)) * pw (d * g) := by
      rw [pw_mul, pw_mul]
      refine pw_mono ?_
      push_cast
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) * g)),
      show ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * g)) = pw (d * g) from rfl]
    calc A * Λ = ENNReal.ofReal (C * r) * ENNReal.ofReal (sigmaBar M 0 / sigmaBar M (L + 2 - g)) * m₀ *
          (pw (d * (L - N : ℤ)) * pw (-(d * (L + 2 - g : ℤ)))) := by rw [hA, hΛ]; ring
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g)) * m₀ *
          (pw (-(d * N)) * pw (d * g)) := by rw [e1]; exact mul_le_mul' le_rfl e2
      _ = _ := by ring
  set R := ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * g) * (sigmaBar M (L - N + 2) / sigmaBar M (L + 2 - g)))
  have hnear2 : A ^ (5 / 4 : ℝ) * (∑ y ∈ I, X y ^ (3 / 2 : ℝ)) ^ (5 / 6 : ℝ) ≤
      ENNReal.ofReal (C ^ (5 / 4 : ℝ)) * ENNReal.ofReal (K ^ (5 / 6 : ℝ)) * m₀ ^ (5 / 4 : ℝ) *
        (R ^ (5 / 4 : ℝ) * pw (-(5 / 12 * (d * N))) * F ^ (5 / 6 : ℝ)) := by
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hX (by norm_num))).trans ?_
    have h1 := ENNReal.rpow_le_rpow hAΛ (by norm_num : (0 : ℝ) ≤ 5 / 4)
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 4)] at h1
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5 / 6)]
    rw [← ENNReal.rpow_mul Λ, show (3 / 2 * (5 / 6) : ℝ) = 5 / 4 by norm_num,
      pw_rpow (d * N) (by norm_num)]
    rw [pw_rpow (-(d * N)) (by norm_num)] at h1
    have e : pw (-(d * N) * (5 / 4)) * pw (d * N * (5 / 6)) = pw (-(5 / 12 * (d * N))) := by
      rw [pw_mul]
      congr 1
      ring
    calc _ = A ^ (5 / 4 : ℝ) * Λ ^ (5 / 4 : ℝ) *
          (ENNReal.ofReal K ^ (5 / 6 : ℝ) * pw (d * N * (5 / 6)) * F ^ (5 / 6 : ℝ)) := by ring
      _ ≤ ENNReal.ofReal C ^ (5 / 4 : ℝ) * m₀ ^ (5 / 4 : ℝ) * pw (-(d * N) * (5 / 4)) * R ^ (5 / 4 : ℝ) *
          (ENNReal.ofReal K ^ (5 / 6 : ℝ) * pw (d * N * (5 / 6)) * F ^ (5 / 6 : ℝ)) :=
          mul_le_mul' h1 le_rfl
      _ = _ := by
          rw [← e, ← ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg hK.le (by norm_num)]
          ring
  -- the far term
  have hfar : ∑ y ∈ I, Z y ^ (15 / 2 : ℝ) * W y ^ (5 / 4 : ℝ) ≤
      ENNReal.ofReal ((9 ^ d) ^ (5 / 4 : ℝ)) * m₀ ^ (5 / 4 : ℝ) * ∑ y ∈ I, Z y ^ (15 / 2 : ℝ) := by
    have h1 : ∑ y ∈ I, W y ≤ 9 ^ d * m₀ :=
      (sum_measure_neighbour_le μ c (L := L) (s := L - N) (by omega)).trans
        (mul_le_mul' le_rfl (measure_mono h13))
    have h2 : ENNReal.ofReal ((9 ^ d) ^ (5 / 4 : ℝ)) = (9 ^ d : ℝ≥0∞) ^ (5 / 4 : ℝ) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [mul_comm]
    exact mul_le_mul' (ENNReal.rpow_le_rpow
      ((Finset.single_le_sum (f := W) (fun _ _ ↦ zero_le) hy).trans h1) (by norm_num)) le_rfl
  have hBe : B ^ (5 / 4 : ℝ) = ENNReal.ofReal (C ^ (5 / 4 : ℝ)) * pw (-(5 / 8 * T)) := by
    rw [hB, ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num)]
    refine congrArg _ ((pw_rpow _ (by norm_num)).trans ?_)
    congr 1
    ring
  have hK0 : (0 : ℝ) ≤ K ^ (5 / 6 : ℝ) := by positivity
  have h110 : (0 : ℝ) ≤ (9 ^ d) ^ (5 / 4 : ℝ) := by positivity
  have hcon : ENNReal.ofReal (2 * C ^ (5 / 4 : ℝ) * (K ^ (5 / 6 : ℝ) + (9 ^ d) ^ (5 / 4 : ℝ))) =
      2 * ENNReal.ofReal (C ^ (5 / 4 : ℝ)) * (ENNReal.ofReal (K ^ (5 / 6 : ℝ)) +
        ENNReal.ofReal ((9 ^ d) ^ (5 / 4 : ℝ))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hK0 h110]
    norm_num
  rw [hcon]
  set k₁ := ENNReal.ofReal (C ^ (5 / 4 : ℝ))
  set k₂ := ENNReal.ofReal (K ^ (5 / 6 : ℝ))
  set k₃ := ENNReal.ofReal ((9 ^ d) ^ (5 / 4 : ℝ))
  set P := (∑ y ∈ I, Z y ^ (30 : ℝ)) ^ (1 / 6 : ℝ)
  set Q := ∑ y ∈ I, Z y ^ (15 / 2 : ℝ)
  calc _ ≤ ∑ y ∈ I, 2 * (A ^ (5 / 4 : ℝ) * (Z y ^ (5 : ℝ) * X y ^ (5 / 4 : ℝ)) +
        B ^ (5 / 4 : ℝ) * (Z y ^ (15 / 2 : ℝ) * W y ^ (5 / 4 : ℝ))) := Finset.sum_le_sum hcell
    _ = 2 * (A ^ (5 / 4 : ℝ) * ∑ y ∈ I, Z y ^ (5 : ℝ) * X y ^ (5 / 4 : ℝ) +
        B ^ (5 / 4 : ℝ) * ∑ y ∈ I, Z y ^ (15 / 2 : ℝ) * W y ^ (5 / 4 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (P * (k₁ * k₂ * m₀ ^ (5 / 4 : ℝ) *
          (R ^ (5 / 4 : ℝ) * pw (-(5 / 12 * (d * N))) * F ^ (5 / 6 : ℝ))) +
        k₁ * pw (-(5 / 8 * T)) * (k₃ * m₀ ^ (5 / 4 : ℝ) * Q)) := by
        refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
        · refine (mul_le_mul' le_rfl hnear).trans ?_
          rw [mul_left_comm]
          exact mul_le_mul' le_rfl hnear2
        · rw [hBe]
          exact mul_le_mul' le_rfl hfar
    _ = 2 * k₁ * m₀ ^ (5 / 4 : ℝ) * (k₂ * (R ^ (5 / 4 : ℝ) * pw (-(5 / 12 * (d * N))) *
          (P * F ^ (5 / 6 : ℝ))) + k₃ * (pw (-(5 / 8 * T)) * Q)) := by ring
    _ ≤ 2 * k₁ * m₀ ^ (5 / 4 : ℝ) * ((k₂ + k₃) * (R ^ (5 / 4 : ℝ) * pw (-(5 / 12 * (d * N))) *
          (P * F ^ (5 / 6 : ℝ))) + (k₂ + k₃) * (pw (-(5 / 8 * T)) * Q)) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = 2 * k₁ * (k₂ + k₃) * m₀ ^ (5 / 4 : ℝ) * (R ^ (5 / 4 : ℝ) * pw (-(5 / 12 * (d * N))) *
          (P * F ^ (5 / 6 : ℝ)) + pw (-(5 / 8 * T)) * Q) := by ring

end ScalarMultifractal.One.Diff.Moments
