module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Window.Lower.Net.Slopes
import ScalarMultifractal.Increments.Direction.Net
import ScalarMultifractal.Increments.Direction.Point
import ScalarMultifractal.Increments.Direction.Setup

/-! # Lower bound in one window, in one direction

Proposition 11.2 (`sections/11-increments.tex:30-57`). The bound at one slope, applied on a finite net of the
unit sphere, passes to all slopes `ζ` with `|f · ζ| ≥ θ` and to all directions near `e`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal

noncomputable section

/-- The size of the net is small enough for the average of the Frobenius norms. -/
private theorem net_width_le {d ε p c δ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : 1 ≤ p)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ c / (2 * (ε⁻¹ * d))) : 2 * δ * (ε⁻¹ * d ^ (p / 2)) ^ (1 / p) ≤ c := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have h₁ : ε⁻¹ ^ (1 / p) ≤ ε⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε).2 hε1) ((div_le_one hp0).2 hp)).trans_eq (Real.rpow_one _)
  have h₂ : (d ^ (p / 2)) ^ (1 / p) ≤ d := by
    rw [← Real.rpow_mul hd0.le, show p / 2 * (1 / p) = 1 / 2 by field_simp]
    exact (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)).trans_eq (Real.rpow_one _)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  calc _ ≤ 2 * δ * (ε⁻¹ * d) := by gcongr
    _ = δ * (2 * (ε⁻¹ * d)) := by ring
    _ ≤ c := (le_div_iff₀ (by positivity)).1 hδ

/-- Proposition 11.2 (lower bound in one window, in one direction). For `θ ∈ (0, 1/4]` there are `K₆ ≥ 10` and
`c_dir ∈ (0, 1]`; for `ε_win ∈ (0, 1/500]` there are `δ ∈ (0, 1]` and `γ_win > 0`, such that for parameters in
the range and unit `e`, `e'` there is a deterministic unit `f` with, on an event of probability at least
`1 − ε_win`, `⨍_{Q ∈ 𝒞_n(□_{l−2})} |v·𝔹_{□_l,Q} ζ|^p ≥ c_dir^p 𝓢_p(l; n)` for all unit `ζ`, `v` with
`|f·ζ| ≥ θ` and `|v − e| ≤ δ`. -/
theorem window_lower_bound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ cflat : ℝ, 0 < cflat ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∃ K6 cdir : ℝ, 10 ≤ K6 ∧ 0 < cdir ∧ cdir ≤ 1 ∧
    ∀ εwin : ℝ, 0 < εwin → εwin ≤ 1 / 500 → ∃ δ γwin : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < γwin ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γwin →
      let h : ℤ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (h : ℝ) →
      let kin : ℤ := max 2 ⌈K6 * p / h⌉ * h + 2
      have hkin : 0 ≤ max 2 ⌈K6 * p / h⌉ * h :=
        mul_nonneg (le_max_of_le_left (by norm_num))
          (Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _)))
      ∀ l : ℤ, ∀ hl : n + 2 + kin ≤ l,
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      ∃ f : Vec d, Book.Ch02.vecNorm f = 1 ∧
      ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
        ENNReal.ofReal (1 - εwin) ≤ M.P.toMeasure G ∧
        ∀ ω ∈ G, ∀ ζ v : Vec d, Book.Ch02.vecNorm ζ = 1 → Book.Ch02.vecNorm v = 1 →
          θ ≤ |vecDot f ζ| → Book.Ch02.vecNorm (v - e) ≤ δ →
          ENNReal.ofReal (cdir ^ p) * structureFn M e' p l n (by omega) ≤
            ENNReal.ofReal (cellAvg (cellIndex d n (l - 2)) fun y ↦
              |vecDot v (matVecMul
                (cellMatrix M.nu_pos (by omega : n + 2 ≤ l) (z := 0) (z' := y) (by simp) ω) ζ)| ^ p) := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  obtain ⟨cflat, hcflat, H⟩ := exists_window_lower_bound_point d hd cstar hcstar κ hκ
  refine ⟨cflat, hcflat, fun θ hθ hθ4 ↦ ?_⟩
  obtain ⟨K6, cdir, hK6, hcdir, hcdir1, H⟩ := H θ hθ hθ4
  refine ⟨K6, cdir, hK6, hcdir, hcdir1, fun εwin hε hε1 ↦ ?_⟩
  let δ : ℝ := min (θ / 2) (cdir / (2 * ((εwin / 2)⁻¹ * d)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδθ : δ ≤ θ / 2 := min_le_left _ _
  obtain ⟨N, hN, hnet⟩ := qiwinlowA_exists_net d hδ
  have hN1 : (1 : ℝ) ≤ (max 1 N.card : ℕ) := by exact_mod_cast le_max_left 1 N.card
  let η : ℝ := εwin / (8 * (max 1 N.card : ℕ))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hε1, hN1])
  have hNη : N.card * (4 * η) ≤ εwin / 2 := by
    have h : (N.card : ℝ) ≤ (max 1 N.card : ℕ) := by exact_mod_cast le_max_right 1 N.card
    calc _ ≤ ((max 1 N.card : ℕ) : ℝ) * (4 * η) := by gcongr
      _ = εwin / 2 := by dsimp only [η]; field_simp; norm_num
  obtain ⟨γwin, hγwin, H⟩ := H η hη hη1
  refine ⟨δ, γwin, hδ, by linarith only [hδθ, hθ4], hγwin, ?_⟩
  intro γ hγ hγle h pflat M hM hR p hp hpc n hmol kin hkin l hl e e' he he'
  have hl₂ : n + 2 ≤ l := by omega
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 2 := ⟨l - 2, by ring⟩
  obtain ⟨hStop, f, hf, H⟩ := H γ hγ hγle M hM hR p hp hpc n hmol L (by dsimp only [kin, h] at hl; omega) hl₂ e e'
    he he'
  refine ⟨f, hf, ?_⟩
  set S := structureFn M e' p (L + 2) n hl₂
  rcases eq_or_ne S 0 with hS0 | hS0
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun ω _ ζ v _ _ _ _ ↦ ?_⟩
    · rw [measure_univ]
      exact ENNReal.ofReal_le_one.2 (by linarith only [hε])
    · rw [hS0, mul_zero]
      exact zero_le
  -- the exceptional events
  let N' := N.filter fun ζ ↦ θ / 2 ≤ |vecDot f ζ|
  let B₀ := {ω | (εwin / 2)⁻¹ * (d : ℝ) ^ (p / 2) * S.toReal < cellAvg (cellIndex d n (L + 2 - 2)) fun y ↦
    Book.Ch02.matrixFrobeniusNorm (cellMatrix (d := d) M.nu_pos hl₂ (z := 0) (z' := y)
      (by rw [sub_zero]; exact y.2) ω) ^ p}
  let B₁ (ζ : Vec d) := {ω | ¬ ENNReal.ofReal ((2 * cdir) ^ p) * S ≤
    ENNReal.ofReal (dirCellMoment M.nu_pos (L + 2) 0 n p (cellIndex d n L) e ζ ω)}
  have hB : M.P.toMeasure (B₀ ∪ ⋃ ζ ∈ N', B₁ ζ) ≤ ENNReal.ofReal εwin := by
    have h₀ : M.P.toMeasure B₀ ≤ ENNReal.ofReal (εwin / 2) :=
      measure_frobenius_average_gt_le hd hcstar M hM hR hl₂ hp he' (half_pos hε) hS0 hStop
    have h₁ : M.P.toMeasure (⋃ ζ ∈ N', B₁ ζ) ≤ ENNReal.ofReal (εwin / 2) := by
      refine (measure_biUnion_finset_le N' B₁).trans ((Finset.sum_le_card_nsmul N' _ (ENNReal.ofReal (4 * η))
        fun ζ hζ ↦ H ζ (hN ζ (Finset.mem_filter.1 hζ).1) (Finset.mem_filter.1 hζ).2).trans ?_)
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ hNη)
      gcongr
      exact Finset.filter_subset _ _
    refine (measure_union_le _ _).trans ((add_le_add h₀ h₁).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine ⟨(toMeasurable M.P.toMeasure (B₀ ∪ ⋃ ζ ∈ N', B₁ ζ))ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub (measurableSet_toMeasurable _ _), measure_toMeasurable,
      ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hB 1
  intro ω hω ζ v hζ hv hfζ hve
  have hω : ω ∉ B₀ ∪ ⋃ ζ ∈ N', B₁ ζ := fun h ↦ hω (subset_toMeasurable _ _ h)
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
  obtain ⟨ζ₀, hζ₀, hζζ₀⟩ := hnet ζ hζ
  have hfζ₀ : θ / 2 ≤ |vecDot f ζ₀| := by
    have h₁ := Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm f (ζ - ζ₀)
    have h₂ : vecDot f (ζ - ζ₀) = vecDot f ζ - vecDot f ζ₀ := by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hf, one_mul, h₂] at h₁
    linarith only [h₁, hζζ₀, hδθ, hfζ, abs_sub_abs_le_abs_sub (vecDot f ζ) (vecDot f ζ₀)]
  have hpt := not_not.1 (hω.2 ζ₀ (Finset.mem_filter.2 ⟨hζ₀, hfζ₀⟩))
  have hcentre : dirCellMoment M.nu_pos (L + 2) 0 n p (cellIndex d n L) e ζ₀ ω =
      dirCellMoment M.nu_pos (L + 2) 0 n p (cellIndex d n (L + 2 - 2)) e ζ₀ ω := by rw [add_sub_cancel_right]
  rw [hcentre, dirCellMoment_centred M.nu_pos hl₂, ← ENNReal.ofReal_toReal hStop,
    ← ENNReal.ofReal_mul (by positivity)] at hpt
  rw [← ENNReal.ofReal_toReal hStop, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (lower_bound_of_net_point (finite_cellIndex d n (L + 2 - 2)) _ (by linarith only [hp])
    hcdir ENNReal.toReal_nonneg (by positivity) hδ.le (net_width_le hd1 (half_pos hε) (by linarith only [hε1])
      (by linarith only [hp]) hδ.le (min_le_right _ _)) (not_lt.1 hω.1) he hζ hve hζζ₀ ?_)
  refine (ENNReal.ofReal_le_ofReal_iff ?_).1 hpt
  exact div_nonneg (finsum_nonneg fun _ ↦ by positivity) (Nat.cast_nonneg _)

end

end ScalarMultifractal
