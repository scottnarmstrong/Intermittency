module

public import IntermittentField.Exponents.Projections.Tail
public import IntermittentField.Exponents.Replacement.Setup
public import IntermittentField.Exponents.Replacement.Cover.Index
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Joining, Step 1: the event `E` of the three variables `Z` (08:206–207)

`exjZ M x i ω` is the variable (e.ex.Z) with `m = 0` for the cubes `x j + □_i`. The event
`{Z ≤ C (N+3)^6}` of Step 1 for `Z` the largest of three of them (the cube `W_w` and `ω`; the family `𝒯` of
Lemma 8.3 with `Q_0 = Q_*` and `ω`; the cube `U_*` and `ω'`) has probability `≥ 1 - 3 C e^{-θ (N+2)}`
(`exjchain_event`, Lemma 8.2(a) three times and a union bound), with `t = N+2` there; the threshold `γ₀`
does not depend on `θ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The centring matrix of (e.ex.Z): the average over the first cube of the shells of scale `i < · ≤ 0`. -/
@[expose] noncomputable def exjH (ω : ℤ → ShellField d) (x : Vec d) (i : ℤ) : Mat d :=
  volumeAverageMat (rotCube 1 x i) (shellBand ω i 0)

/-- The variable (e.ex.Z) with `m = 0` over the finite family of cubes `x j + □_i`. -/
@[expose] noncomputable def exjZ [NeZero d] (M : ABKModel d) {N : ℕ} (x : Fin (N + 1) → Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  1 + ⨆ j : Fin (N + 1), homogErrorS (1 / 32) 1 (x j) i
    (fun y ↦ coeffField M.nu 0 ω y - exjH ω (x 0) i) (Annealed.sigmaBar M i)

theorem exjH_skew (ω : ℤ → ShellField d) (x : Vec d) (i : ℤ) :
    matTranspose (exjH ω x i) = -exjH ω x i :=
  Weighted.matTranspose_volumeAverageMat_of_skew
    (rotCube_isDomain (one_mem _) x i).1.measurableSet (fun y _ ↦ matTranspose_shellBand ω i 0 y)

/-- Each cube of the family is controlled by `Z`. -/
theorem exjZ_ge [NeZero d] (M : ABKModel d) {N : ℕ} (x : Fin (N + 1) → Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) (j : Fin (N + 1)) :
    1 + homogErrorS (1 / 32) 1 (x j) i (fun y ↦ coeffField M.nu 0 ω y - exjH ω (x 0) i)
      (Annealed.sigmaBar M i) ≤ exjZ M x i ω :=
  add_le_add_right (le_ciSup (f := fun j : Fin (N + 1) ↦ homogErrorS (1 / 32) 1 (x j) i
    (fun y ↦ coeffField M.nu 0 ω y - exjH ω (x 0) i) (Annealed.sigmaBar M i))
    (Finite.bddAbove_range _) j) 1

/-- The size of the family `𝒯` of Lemma 8.3 is `exjN d + 1`. -/
noncomputable def exjN (d : ℕ) : ℕ := (exreplIdxFin d).card - 1

theorem exjN_succ [NeZero d] : exjN d + 1 = (exreplIdxFin d).card := by
  have : 0 < (exreplIdxFin d).card := Finset.card_pos.2
    ⟨fun _ ↦ 27, mem_exreplIdxFin.2 (mem_exreplIdx_iff.2 ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, by norm_num⟩, fun _ ↦ by norm_num⟩)⟩
  rw [exjN]
  omega

/-- An enumeration of the indices of `𝒯`. -/
noncomputable def exjIdx [NeZero d] (j : Fin (exjN d + 1)) : Fin d → ℤ :=
  ((exreplIdxFin d).equivFin.symm (Fin.cast exjN_succ j) : (exreplIdxFin d)).1

theorem exjIdx_mem [NeZero d] (j : Fin (exjN d + 1)) : exjIdx j ∈ exreplIdx d :=
  mem_exreplIdxFin.1 ((exreplIdxFin d).equivFin.symm (Fin.cast exjN_succ j)).2

theorem exjIdx_surj [NeZero d] {k : Fin d → ℤ} (hk : k ∈ exreplIdx d) : ∃ j, exjIdx j = k :=
  ⟨Fin.cast exjN_succ.symm ((exreplIdxFin d).equivFin ⟨k, mem_exreplIdxFin.2 hk⟩), by
    simp [exjIdx]⟩

/-- Two points of a cube of scale `l` are at Euclidean distance at most `√d 3^l`. -/
theorem vecNorm_sub_le_of_mem_cube (x : Vec d) (l : ℤ) {y z : Vec d} (hy : y ∈ cube x l)
    (hz : z ∈ cube x l) : vecNorm (y - z) ≤ Real.sqrt d * (3 : ℝ) ^ l := by
  rw [mem_cube_iff_norm_sub_lt] at hy hz
  refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  calc ‖y - z‖ = ‖(y - x) - (z - x)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖y - x‖ + ‖z - x‖ := norm_sub_le _ _
    _ ≤ _ := by linarith only [hy, hz]

private theorem exjchain_pull {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
    [MeasurableSpace X] {ν : Measure X} {ω : Ω → X} (hω : AEMeasurable ω μ) (hmap : μ.map ω = ν)
    (S : Set X) : μ {q | ω q ∈ S} ≤ ν S :=
  (Measure.le_map_apply hω S).trans_eq (by rw [hmap])

/-- **Step 1, the event of the three variables `Z`** (08:206–207): by Lemma 8.2(a) for the cube `W_w` (scale `L`,
centre `xW`) and `ω`, for the family `𝒯` of Lemma 8.3 with `Q_0 = x₀ + □_{i₀}` and `ω`, and for the cube
`U_* = x₀ + □_{i₀+4}` and `ω'`, where `ω, ω'` are two random shell sequences of the law of `M`. -/
theorem exjchain_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ θ : ℝ, 1 ≤ θ → ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ω ω' : Ω → ℤ → ShellField d),
      AEMeasurable ω μ → AEMeasurable ω' μ → μ.map ω = M.P.toMeasure → μ.map ω' = M.P.toMeasure →
      ∀ (L i₀ : ℤ) (xW x₀ : Vec d), L ≤ 0 → i₀ + 4 ≤ 0 → ∀ t : ℝ, 1 ≤ t →
      μ {q | C * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ xW) L (ω q) ∨
          C * (1 + t) ^ 6 < exjZ M (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ i₀ (exjIdx j)) (i₀ - 2) (ω q) ∨
          C * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ x₀) (i₀ + 4) (ω' q)} ≤
        ENNReal.ofReal (3 * C * Real.exp (-(θ * t))) := by
  set C₀ : ℝ := Real.sqrt d * 3 ^ 5 + 1 with hC₀
  have hsq : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (NeZero.one_le : 1 ≤ d))
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; nlinarith only [hsq]
  obtain ⟨γ₁, hγ₁, H₁⟩ := exproj_tail_unif d hd hcstar hC₀1 0
  obtain ⟨γ₂, hγ₂, H₂⟩ := exproj_tail_unif d hd hcstar hC₀1 (exjN d)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun θ hθ ↦ ?_⟩
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ θ hθ
  obtain ⟨C₂, hC₂, H₂⟩ := H₂ θ hθ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun γ M hM hrot hγ Ω _ μ ω ω'
    hω hω' hmω hmω' L i₀ xW x₀ hL hi t ht ↦ ?_⟩
  have h1 : γ ≤ γ₁ := hγ.trans (min_le_left _ _)
  have h2 : γ ≤ γ₂ := hγ.trans (min_le_right _ _)
  have hCm : ∀ C : ℝ, C ≤ max C₁ C₂ → ∀ (Z : ℝ), max C₁ C₂ * (1 + t) ^ 6 < Z → C * (1 + t) ^ 6 < Z :=
    fun C hC Z hZ ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (by positivity)) hZ
  have hbd : ∀ C : ℝ, C ≤ max C₁ C₂ → ENNReal.ofReal (C * Real.exp (-(θ * t))) ≤
      ENNReal.ofReal (max C₁ C₂ * Real.exp (-(θ * t))) := fun C hC ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  have hcube : ∀ (x : Vec d) (l : ℤ) (k : ℕ), k ≤ 5 → ∀ y ∈ cube x (l + k), ∀ z ∈ cube x (l + k),
      vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ l := fun x l k hk y hy z hz ↦ by
    refine (vecNorm_sub_le_of_mem_cube x _ hy hz).trans ?_
    have h3 : (0 : ℝ) < 3 ^ l := zpow_pos three_pos _
    have hk3 : (3 : ℝ) ^ k ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hk
    rw [zpow_add₀ (by norm_num), zpow_natCast, hC₀, add_mul, one_mul, mul_comm (Real.sqrt d), mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_right hk3 (Real.sqrt_nonneg d), h3,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk3 (Real.sqrt_nonneg d)) h3.le]
  have hcubeT : ∀ (x : Vec d) (l : ℤ), IsOpen (cube x l) ∧ Convex ℝ (cube x l) := fun x l ↦ by
    have := isOpenBoundedConvexDomain_rotCube (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) x l
    rw [compare_rotCube_one] at this
    exact ⟨this.1, this.2.2⟩
  have hsub : ∀ (x : Vec d) (l : ℤ), rotCube 1 x l ⊆ cube x l := fun x l ↦
    (compare_rotCube_one x l).le
  -- the three families
  have F₁ : μ {q | max C₁ C₂ * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ xW) L (ω q)} ≤
      ENNReal.ofReal (max C₁ C₂ * Real.exp (-(θ * t))) := by
    have := H₁ γ M hM hrot h1 (i := L) (m := 0) hL (U := cube xW L) (hcubeT xW L).1 (hcubeT xW L).2
      (fun y hy z hz ↦ by simpa using hcube xW L 0 (by norm_num) y (by simpa using hy) z (by simpa using hz))
      (fun _ ↦ xW) (fun _ ↦ hsub xW L) t ht
    refine ((exjchain_pull (S := {Z | C₁ * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ xW) L Z}) hω hmω).trans'
      (measure_mono fun q hq ↦ hCm _ (le_max_left _ _) _ hq)).trans (this.trans (hbd _ (le_max_left _ _)))
  have F₂ : μ {q | max C₁ C₂ * (1 + t) ^ 6 < exjZ M
      (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ i₀ (exjIdx j)) (i₀ - 2) (ω q)} ≤
      ENNReal.ofReal (max C₁ C₂ * Real.exp (-(θ * t))) := by
    have hmem : ∀ j : Fin (exjN d + 1), rotCube 1 (exreplCentre x₀ i₀ (exjIdx j)) (i₀ - 2) ⊆
        cube x₀ (i₀ - 2 + (5 : ℕ)) := fun j y hy ↦ by
      have hy := hsub _ _ hy
      rw [mem_cube_iff_norm_sub_lt] at hy ⊢
      obtain ⟨hlo, hhi⟩ : 27 ≤ ‖(fun a ↦ (exjIdx j a : ℝ) : Vec d)‖ ∧
          ‖(fun a ↦ (exjIdx j a : ℝ) : Vec d)‖ ≤ 54 := exjIdx_mem j
      have h3 : (0 : ℝ) < 3 ^ i₀ := zpow_pos three_pos _
      have hs : (3 : ℝ) ^ (i₀ - 2) = 3 ^ i₀ / 9 := by rw [zpow_sub₀ (by norm_num)]; norm_num
      have hs3 : (3 : ℝ) ^ (i₀ - 3) = 3 ^ i₀ / 27 := by rw [zpow_sub₀ (by norm_num)]; norm_num
      have hs5 : (3 : ℝ) ^ (i₀ - 2 + (5 : ℕ)) = 3 ^ i₀ * 27 := by
        rw [show i₀ - 2 + ((5 : ℕ) : ℤ) = i₀ + 3 by push_cast; ring, zpow_add₀ (by norm_num)]; norm_num
      have hc : ‖exreplCentre x₀ i₀ (exjIdx j) - x₀‖ ≤ 3 ^ i₀ / 27 * 54 := by
        rw [exreplCentre, add_sub_cancel_left, norm_smul, hs3, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hhi (by positivity)
      calc ‖y - x₀‖ ≤ ‖y - exreplCentre x₀ i₀ (exjIdx j)‖ + ‖exreplCentre x₀ i₀ (exjIdx j) - x₀‖ := by
            simpa using norm_add_le (y - exreplCentre x₀ i₀ (exjIdx j)) (exreplCentre x₀ i₀ (exjIdx j) - x₀)
        _ < _ := by rw [hs5]; rw [hs] at hy; linarith only [hy, hc, h3]
    have := H₂ γ M hM hrot h2 (i := i₀ - 2) (m := 0) (by omega) (U := cube x₀ (i₀ - 2 + (5 : ℕ)))
      (hcubeT x₀ _).1 (hcubeT x₀ _).2 (fun y hy z hz ↦ hcube x₀ _ 5 le_rfl y hy z hz)
      (fun j ↦ exreplCentre x₀ i₀ (exjIdx j)) hmem t ht
    refine ((exjchain_pull (S := {Z | C₂ * (1 + t) ^ 6 < exjZ M
      (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ i₀ (exjIdx j)) (i₀ - 2) Z}) hω hmω).trans'
      (measure_mono fun q hq ↦ hCm _ (le_max_right _ _) _ hq)).trans (this.trans (hbd _ (le_max_right _ _)))
  have F₃ : μ {q | max C₁ C₂ * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ x₀) (i₀ + 4) (ω' q)} ≤
      ENNReal.ofReal (max C₁ C₂ * Real.exp (-(θ * t))) := by
    have := H₁ γ M hM hrot h1 (i := i₀ + 4) (m := 0) hi (U := cube x₀ (i₀ + 4)) (hcubeT x₀ _).1
      (hcubeT x₀ _).2
      (fun y hy z hz ↦ by simpa using hcube x₀ (i₀ + 4) 0 (by norm_num) y (by simpa using hy) z (by simpa using hz))
      (fun _ ↦ x₀) (fun _ ↦ hsub x₀ _) t ht
    refine ((exjchain_pull (S := {Z | C₁ * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ x₀) (i₀ + 4) Z}) hω' hmω').trans'
      (measure_mono fun q hq ↦ hCm _ (le_max_left _ _) _ hq)).trans (this.trans (hbd _ (le_max_left _ _)))
  have hp : 0 ≤ max C₁ C₂ * Real.exp (-(θ * t)) :=
    mul_nonneg (lt_max_of_lt_left hC₁).le (Real.exp_pos _).le
  have hsub3 : {q | max C₁ C₂ * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ xW) L (ω q) ∨
      max C₁ C₂ * (1 + t) ^ 6 < exjZ M (fun j : Fin (exjN d + 1) ↦ exreplCentre x₀ i₀ (exjIdx j))
        (i₀ - 2) (ω q) ∨
      max C₁ C₂ * (1 + t) ^ 6 < exjZ M (N := 0) (fun _ ↦ x₀) (i₀ + 4) (ω' q)} ⊆ _ :=
    Set.Subset.rfl
  refine le_trans (measure_mono hsub3) ?_
  refine le_trans ((measure_union_le _ _).trans
      (add_le_add F₁ ((measure_union_le _ _).trans (add_le_add F₂ F₃)))) (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add hp (add_nonneg hp hp)]
  exact congrArg ENNReal.ofReal (by ring)

end IntermittentField
