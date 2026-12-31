module

public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Events
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.StrictIndex
import AnomalousScaling.Prelim.Shared.CubeFamily
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.Dilution
import QuenchedIntermittency.Ext.UpdB.ShellGoodErrors.Geometry

/-! # The error of a cube through its far tiles and a centred cube

The combination of [AZ, Lemma 5.3(c)] and Step D5.2 of `sections/13-bshells.tex`, used twice in Steps
D5.3 and D5.4: if the errors of index `w < v` of the far tiles of `□_r` are at most `H`, then
`ℰ_v(□_r) ≤ C (H + 3^{-2vL} ℰ_v(□_{r - 2L + 1}))`. -/

public section

open Homogenization
open AnomalousScaling QuenchedIntermittency.ShellTiltLaw

namespace QuenchedIntermittency.ShellGoodErrors

/-- **The far tiles and the centred cube.** -/
theorem exists_error_le_of_farTiles (d : ℕ) [NeZero d] (hd : 2 ≤ d) {v w : ℝ} (hw : 0 < w)
    (hwv : w < v) (hv : v ≤ 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ), 1 ≤ L → ∀ (r : ℤ) (a : CoeffField d),
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ y k, IsUniformlyElliptic (rotCube R y k) a) →
      ∀ σ : ℝ, 0 < σ → ∀ H : ℝ, 0 ≤ H →
      (∀ z ∈ farTiles d L r, homogErrorS w 1 ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ))
        (r - 3 * L - 3) a σ ≤ H) →
      homogErrorS v 1 0 r a σ ≤
        C * (H + (3 : ℝ) ^ (-(2 * v * L)) * homogErrorS v 1 0 (r - 2 * L + 1) a σ) := by
  have hv0 : 0 < v := hw.trans hwv
  obtain ⟨C, hC, h⟩ := exists_error_le_away d hd
  have hS := strictIndexConst_pos hv0 hwv
  have h3 : (0 : ℝ) < 3 ^ v := by positivity
  refine ⟨C * (1 + Real.sqrt (strictIndexConst v w) + 3 ^ v), one_le_mul_of_one_le_of_one_le hC
    (by linarith [Real.sqrt_nonneg (strictIndexConst v w)]), ?_⟩
  intro L hL r a ha σ hσ H hH hfar
  have hE := homogErrorS_nonneg hv0 (1 : Mat d) 0 (r - 2 * L + 1) a σ
  have h1 := h r (r - 2 * L + 1) (by omega) v hv0 hv a ha σ hσ
  have h2 : familyError (awayFamily d r (r - 2 * L + 1)) (scaleWeight v r) a σ ≤
      Real.sqrt (strictIndexConst v w) * H := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hS.le]
    refine familyError_sq_le_of_tiled (one_mem _) (x := 0) (l' := r - 3 * L - 3) (by omega)
      (ha 1 (one_mem _) 0 r) hσ hw hwv (T := farTiles d L r) (fun z hz ↦ hz.1)
      (fun t ht ↦ by rw [zero_add]; exact hfar t ht) fun k Q hQ ↦ ?_
    have h4 := hQ.1
    unfold subcubeFamily at h4
    split_ifs at h4 with hk
    · exact mem_tiledFamily_of_disjoint (by omega) hk
        (fun t ↦ cube_subset_of_not_disjoint (by omega) t) h4 hQ.2
    · exact h4.elim
  have hexp : (3 : ℝ) ^ (-(v * ((r : ℝ) - ((r - 2 * L + 1 : ℤ) : ℝ)))) =
      3 ^ v * 3 ^ (-(2 * v * L)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hexp] at h1
  refine h1.trans ?_
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h5 : 0 ≤ (3 : ℝ) ^ (-(2 * v * L)) * homogErrorS v 1 0 (r - 2 * L + 1) a σ := by positivity
  have h6 := mul_nonneg h3.le hH
  have h7 := mul_nonneg (Real.sqrt_nonneg (strictIndexConst v w)) h5
  nlinarith only [h2, h5, h6, h7, hH]

/-- **All tiles of a centred cube**: Step D5.2 on `□_p` with all its triadic subcubes of scale `l`. -/
theorem error_le_of_tiles {d : ℕ} [NeZero d] {v w : ℝ} (hw : 0 < w) (hwv : w < v) {l p : ℤ}
    (hl : l ≤ p) {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube 1 0 p) a) {σ : ℝ} (hσ : 0 < σ)
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ z ∈ cellIndex d l p,
      homogErrorS w 1 ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l a σ ≤ H) :
    homogErrorS v 1 0 p a σ ≤ Real.sqrt (strictIndexConst v w) * H := by
  have hv : 0 < v := hw.trans hwv
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (strictIndexConst_pos hv hwv).le,
    homogErrorS_eq_familyError (one_mem _) ha hv hσ]
  refine familyError_sq_le_of_tiled (one_mem _) hl ha hσ hw hwv
    (T := {z | z ∈ cellIndex d l p ∧ Disjoint (cube ((3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) l) ∅})
    (fun z hz ↦ hz.1)
    (fun t ht ↦ by rw [zero_add]; exact h t ht.1) fun k Q hQ ↦ ?_
  unfold subcubeFamily at hQ
  split_ifs at hQ with hk
  · exact mem_tiledFamily_of_disjoint (S := ∅) hl hk
      (fun t ht ↦ absurd (Set.disjoint_empty _) ht) hQ (Set.disjoint_empty _)
  · exact hQ.elim

end QuenchedIntermittency.ShellGoodErrors
