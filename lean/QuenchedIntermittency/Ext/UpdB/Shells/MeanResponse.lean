module

public import AnomalousScaling.Ext.Readout.Homogenization
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Root.Defs.Sigma
import QuenchedIntermittency.Ext.Upd.Annulus.BandResponse
import QuenchedIntermittency.Ext.Upd.Annulus.CellCases

/-! # The response on a layer, with the cancellation of the band means

The estimate (e.bsA.levels) of `sections/13-bshells.tex` (lines 98–102). The square of the band mean
is averaged over the layer before it is bounded, so the deterministic part grows linearly with the
depth.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency

/-- The response of one cell at a higher cutoff, with the square of the band mean kept. -/
theorem cell_response_with_mean {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ g → M.gamma ≤ 1 / 4 →
        ∀ {k m : ℤ}, k ≤ m → ∀ z : Fin d → ℤ, ∀ {M₀ : ℝ}, 0 ≤ M₀ →
          C * M₀ * Real.sqrt M.gamma ≤ 1 →
          ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            (∀ l : ℤ, shellSize M.gamma l Set.univ (ω l) ≤ ENNReal.ofReal M₀) →
            let E := homogErrorS (1 / 32) 1 (latticePt k z) k
              (coeffField M.nu k ω).toFun (sigmaBar M k)
            let r := ((m - k : ℤ) : ℝ)
            let p := (3 : ℝ) ^ (M.gamma * r)
            let h := (sigmaBar M k)⁻¹ *
              matrixOperatorNorm (volumeAverageMat (cube (latticePt k z) k) (shellBand ω k m))
            coarseJ (cube (latticePt k z) k) (coeffField M.nu m ω).toFun (sigmaBar M m) ≤
              C * (if E ≤ 1 then E ^ 2 + (1 + M₀) ^ 2 * M.gamma * (r + 1) * p ^ 3 + h ^ 2
                else (1 + M₀) ^ 2 * (r + 1) ^ 2 * p ^ 2 * E ^ 6) := by
  obtain ⟨Cσ, g, hCσ, hg, hcomp⟩ := sigmaBar_root_bounds d hc
  obtain ⟨D, g', hD, hg', hresp⟩ := band_response_with_mean hd hc
  obtain ⟨A, hA, hcases⟩ := band_response_sq_cases_with_mean hD
  have hA₀ := zero_le_one.trans hA
  have hD₀ := zero_le_one.trans hD
  let B := 2 * D ^ 2 + 4 * (512 * Cσ ^ 2) + 4
  have hB : 4 ≤ B := by dsimp only [B]; nlinarith only [sq_nonneg D, sq_nonneg Cσ]
  let C := max D (A * B)
  have hCD : D ≤ C := le_max_left _ _
  have hCA : A * B ≤ C := le_max_right _ _
  refine ⟨C, min g g', hD.trans hCD, lt_min hg hg', ?_⟩
  intro M hM hMg hγ₁ k m hkm z M₀ hM₀ hCγ ω hω hbound E r p h
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hr : 0 ≤ r := by dsimp only [r]; exact_mod_cast sub_nonneg.2 hkm
  have hp : 1 ≤ p := Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le hr)
  have hp₀ := zero_le_one.trans hp
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) _ _ _ _ _
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hh : 0 ≤ h := mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _)
  let θ := |sigmaBar M m / sigmaBar M k - 1|
  let cap := D * (1 + M₀) * (r + 1) * Real.sqrt M.gamma * p
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  let δ := min (θ + h) cap
  have hδ : 0 ≤ δ := le_min (add_nonneg (abs_nonneg _) hh) hcap
  have hlow : D * M₀ * Real.sqrt M.gamma ≤ 1 := le_trans (by gcongr) hCγ
  have hcase := hcases (coarseJ_nonneg (cube (latticePt k z) k) (coeffField M.nu m ω).toFun
    (sigmaBar M m)) hE hM₀ hγ (hγ₁.trans (by norm_num)) hr hp hlow hδ (min_le_right _ _)
    (hresp M hM (hMg.trans (min_le_right _ _)) hγ₁ hkm z hM₀ ω hω hbound)
  refine hcase.trans ?_
  have hθ : θ ^ 2 ≤ 512 * Cσ ^ 2 * (M.gamma * (r + 1) * p ^ 3) := by
    have hθ₁ : θ ≤ Cσ * M.gamma * (r + |Real.log M.gamma| ^ 2) * p := by
      have hh := (hcomp M hM (hMg.trans (min_le_left _ _)) k m hkm).2.2.2
      refine (le_add_of_nonneg_right (abs_nonneg _)).trans (hh.trans_eq ?_)
      simp only [p, r, Int.cast_sub]
    have hlog : (M.gamma * |Real.log M.gamma| ^ 2) ^ 2 ≤ 256 * M.gamma := by
      have hl := (Real.abs_log_mul_self_rpow_lt M.gamma (1 / 4) hγ
        (hγ₁.trans (by norm_num)) (by norm_num)).le
      have h4 := pow_le_pow_left₀ (abs_nonneg _) hl 4
      have he : (M.gamma ^ (1 / 4 : ℝ)) ^ 4 = M.gamma := by
        rw [← Real.rpow_mul_natCast hγ.le]
        norm_num
      rw [abs_mul, mul_pow, abs_of_nonneg (Real.rpow_nonneg hγ.le _), he] at h4
      norm_num at h4
      nlinarith only [mul_le_mul_of_nonneg_left h4 hγ.le]
    have hγr : M.gamma * r ≤ p := by
      have h₁ := Real.add_one_le_exp (M.gamma * r)
      have h₂ : Real.exp (M.gamma * r) ≤ p := by
        dsimp only [p]
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.2
        have h3 : 1 ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        exact le_mul_of_one_le_left (mul_nonneg hγ.le hr) h3
      linarith only [h₁, h₂]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hθ₁ 2
    refine hsq.trans ?_
    have hsum : (M.gamma * r + M.gamma * |Real.log M.gamma| ^ 2) ^ 2 ≤
        512 * (M.gamma * (r + 1) * p) := by
      have h₁ : (M.gamma * r + M.gamma * |Real.log M.gamma| ^ 2) ^ 2 ≤
          2 * (M.gamma * r) ^ 2 + 512 * M.gamma := by
        nlinarith only [sq_nonneg (M.gamma * r - M.gamma * |Real.log M.gamma| ^ 2), hlog]
      have h₂ : (M.gamma * r) ^ 2 ≤ M.gamma * r * p := by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left hγr (mul_nonneg hγ.le hr)
      have h₃ : M.gamma ≤ M.gamma * p := le_mul_of_one_le_right hγ.le hp
      nlinarith only [h₁, h₂, h₃, mul_nonneg (mul_nonneg hγ.le hr) hp₀]
    calc
      _ = Cσ ^ 2 * p ^ 2 * (M.gamma * r + M.gamma * |Real.log M.gamma| ^ 2) ^ 2 := by ring
      _ ≤ Cσ ^ 2 * p ^ 2 * (512 * (M.gamma * (r + 1) * p)) := by gcongr
      _ = _ := by ring
  have hM₁ : 1 ≤ (1 + M₀) ^ 2 := one_le_pow₀ (by linarith only [hM₀])
  by_cases hs : E ≤ 1
  · simp only [ite_eq_left hs]
    let q := (1 + M₀) ^ 2 * M.gamma * (r + 1) * p ^ 3
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    have hBq : (D * M₀ * Real.sqrt M.gamma) ^ 2 ≤ D ^ 2 * q := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
      have h₁ : M₀ ^ 2 ≤ (1 + M₀) ^ 2 := pow_le_pow_left₀ hM₀ (by linarith only) 2
      have h₂ : 1 ≤ (r + 1) * p ^ 3 :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hr]) (one_le_pow₀ hp)
      calc
        _ = D ^ 2 * (M₀ ^ 2 * M.gamma) := by ring
        _ ≤ D ^ 2 * ((1 + M₀) ^ 2 * M.gamma * ((r + 1) * p ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
          exact (mul_le_mul_of_nonneg_right h₁ hγ.le).trans
            (le_mul_of_one_le_right (by positivity) h₂)
        _ = _ := by dsimp only [q]; ring
    have hθq : θ ^ 2 ≤ 512 * Cσ ^ 2 * q := by
      refine hθ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc
        _ ≤ (1 + M₀) ^ 2 * (M.gamma * (r + 1) * p ^ 3) := le_mul_of_one_le_left (by positivity) hM₁
        _ = q := by dsimp only [q]; ring
    have hδsq : δ ^ 2 ≤ 2 * θ ^ 2 + 2 * h ^ 2 := by
      refine (pow_le_pow_left₀ hδ (min_le_left _ _) 2).trans ?_
      nlinarith only [sq_nonneg (θ - h)]
    calc
      _ ≤ A * (B * (E ^ 2 + q + h ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hA₀
        have hBδ : (D * M₀ * Real.sqrt M.gamma + δ) ^ 2 ≤
            2 * (D * M₀ * Real.sqrt M.gamma) ^ 2 + 2 * δ ^ 2 := by
          nlinarith only [sq_nonneg (D * M₀ * Real.sqrt M.gamma - δ)]
        have h₁ : E ^ 2 ≤ B * E ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hB])
        have h₂ : 4 * h ^ 2 ≤ B * h ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
        have h₃ : B * q = 2 * (D ^ 2 * q) + 4 * (512 * Cσ ^ 2 * q) + 4 * q := by
          dsimp only [B]; ring
        rw [mul_add, mul_add]
        linarith only [hBδ, h₁, h₂, h₃, hδsq, hθq, hBq, hq]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCA (by positivity)
  · simp only [ite_eq_right hs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (le_mul_of_one_le_right hA₀ (by linarith only [hB])).trans hCA

/-- An average over the lattice cells of a centred cube is an average over its descendants. -/
theorem cellAvg_eq_descendantsAverage {d : ℕ} (n : ℤ) (j : ℕ) (f : (Fin d → ℤ) → ℝ) :
    cellAvg (cellIndex d (n - j) n) (fun y ↦ f y) =
      descendantsAverage (originCube d n) j (fun P ↦ f P.index) := by
  have hj : n - (j : ℤ) ≤ n := by omega
  have hdepth : descendantsAtDepth (originCube d n) j =
      descendantsAtScale (originCube d n) (n - j) := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d n) hj]
    congr 1
    change j = (n - (n - (j : ℤ))).toNat
    omega
  rw [descendantsAverage, hdepth, sum_descendantsAtScale_originCube hj, ← ncard_cellIndex_eq hj,
    cellAvg, Nat.card_coe_set_eq, div_eq_inv_mul, finsum_set_coe_eq_finsum_mem]

/-- The layer estimate (e.bsA.levels). The hypothesis is the conclusion of the cancellation
estimate of Step A2 for the origin cube. The factor of the intensity is linear in the depth. -/
theorem layer_response_with_mean {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar)
    {Cd : ℝ} (hCd : 0 < Cd) :
    ∃ C g : ℝ, 1 ≤ C ∧ 0 < g ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 / 4 → γ ≤ g →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
        ∀ {M₀ : ℝ}, 0 ≤ M₀ → C * M₀ * Real.sqrt γ ≤ 1 →
          ∀ (n : ℤ) (j : ℕ), 2 ≤ j → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            (∀ l : ℤ, shellSize γ l Set.univ (ω l) ≤ ENNReal.ofReal M₀) →
            (∀ r : ℕ, 1 ≤ r → cellAvg (cellIndex d (n - 2 - r) n) (fun y ↦
              matrixOperatorNorm (volumeAverageMat (cube (latticePt (n - 2 - r) (y : Fin d → ℤ))
                (n - 2 - r)) (shellBand ω (n - 2 - r) (n - 2))) ^ 2) ≤
                  Cd * M₀ ^ 2 * r * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2))) →
            let Q := originCube d n
            let E (P : TriadicCube d) := homogErrorS (1 / 32) 1
              (latticePt P.scale P.index) P.scale (coeffField M.nu P.scale ω).toFun (sigmaBar M P.scale)
            let Y P := if E P ≤ 1 then E P ^ 2 / γ else 0
            let Z P := if 1 < E P then E P ^ 6 else 0
            let q := (3 : ℝ) ^ (γ * (j : ℝ))
            let J P := coarseJ (openCubeSet P) (coeffField M.nu (n - 2) ω).toFun (sigmaBar M (n - 2))
            descendantsAverage Q j J ≤ C * γ * descendantsAverage Q j Y +
              C * (1 + M₀) ^ 2 * ((j : ℝ) + 1) * q ^ 3 * γ +
              C * (1 + M₀) ^ 2 * ((j : ℝ) + 1) ^ 2 * q ^ 2 * descendantsAverage Q j Z := by
  obtain ⟨A, g, hA, hg, hcell⟩ := cell_response_with_mean hd hc
  obtain ⟨Cσ, g', -, hg', hcomp⟩ := sigmaBar_root_bounds d hc
  have hA₀ := zero_le_one.trans hA
  let S := (2 * (Real.sqrt cstar)⁻¹) ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  let C := A * (1 + Cd * S)
  have hAC : A ≤ C := le_mul_of_one_le_right hA₀ (by linarith only [mul_nonneg hCd.le hS])
  have hC₀ : 0 ≤ C := hA₀.trans hAC
  refine ⟨C, min g g', hA.trans hAC, lt_min hg hg', ?_⟩
  intro γ hγ hγ₁ hγg M hM M₀ hM₀ hCγ n j hj ω hω hbound hcan Q E Y Z q J
  have hγM : M.gamma = γ := hM.1
  let k : ℤ := n - j
  let r : ℝ := ((n - 2 - k : ℤ) : ℝ)
  have hkm : k ≤ n - 2 := by dsimp only [k]; omega
  have hr : 0 ≤ r := by dsimp only [r]; exact_mod_cast sub_nonneg.2 hkm
  have hrj : r ≤ j := by dsimp only [r, k]; push_cast; linarith only
  let p := (3 : ℝ) ^ (γ * r)
  have hp : 1 ≤ p := Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le hr)
  have hpq : p ≤ q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hrj hγ.le)
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  let H (P : TriadicCube d) := matrixOperatorNorm
    (volumeAverageMat (cube (latticePt k P.index) k) (shellBand ω k (n - 2))) ^ 2
  have hpt (P : TriadicCube d) (hP : P ∈ descendantsAtDepth Q j) :
      J P ≤ A * γ * Y P + (A * ((1 + M₀) ^ 2 * γ * (r + 1) * p ^ 3) +
        (A * (sigmaBar M k)⁻¹ ^ 2 * H P + A * ((1 + M₀) ^ 2 * (r + 1) ^ 2 * p ^ 2) * Z P)) := by
    have hk : P.scale = k := scale_eq_sub_of_mem_descendantsAtDepth hP
    have h := hcell M hM.2.1 (hγM.symm ▸ hγg.trans (min_le_left _ _)) (hγM.symm ▸ hγ₁)
      hkm P.index hM₀ (by rw [hγM]; exact le_trans (by gcongr) hCγ) ω hω (hγM.symm ▸ hbound)
    have hcube : openCubeSet P = cube (latticePt k P.index) k := by
      rw [openCubeSet_eq_cube, hk]
      rfl
    have hH : 0 ≤ H P := sq_nonneg _
    simp only [hγM, mul_pow] at h
    simp only [J, Y, Z, E, hcube, hk]
    refine h.trans ?_
    split_ifs with h₁ h₂ h₂
    · exact absurd h₂ (not_lt.2 h₁)
    · rw [mul_assoc A, mul_div_cancel₀ _ hγ.ne']
      exact le_of_eq (by simp only [H]; ring)
    · have h₃ : 0 ≤ A * ((1 + M₀) ^ 2 * γ * (r + 1) * p ^ 3) := by positivity
      have h₄ : 0 ≤ A * (sigmaBar M k)⁻¹ ^ 2 * H P := by positivity
      refine le_trans (le_of_eq ?_) (add_le_add (le_of_eq (mul_zero _).symm)
        (add_le_add h₃ (add_le_add h₄ le_rfl)))
      simp only [r, p]
      ring
    · exact absurd (lt_of_not_ge h₁) h₂
  have hHavg : (sigmaBar M k)⁻¹ ^ 2 * descendantsAverage Q j H ≤ Cd * S * (M₀ ^ 2 * r * γ * p ^ 2) := by
    by_cases hj2 : j = 2
    · subst hj2
      have hk2 : k = n - 2 := by dsimp only [k]; push_cast; ring
      have hH0 : H = fun _ ↦ 0 := by
        funext P
        have h0 : shellBand ω k (n - 2) = fun _ ↦ 0 := by
          funext x
          rw [hk2, shellBand, sub_self]
        have havg : volumeAverageMat (cube (latticePt k P.index) k)
            (fun _ ↦ (0 : Mat d)) = 0 := by
          ext a b
          simp [volumeAverageMat, volumeAverage]
        simp only [H, h0, havg, matrixOperatorNorm_zero]
        norm_num
      rw [hH0, descendantsAverage_const, mul_zero]
      positivity
    · have hrN : n - 2 - ((j - 2 : ℕ) : ℤ) = k := by dsimp only [k]; omega
      have h := hcan (j - 2) (by omega)
      rw [hrN] at h
      have heq := cellAvg_eq_descendantsAverage n j (fun y ↦ matrixOperatorNorm
        (volumeAverageMat (cube (latticePt k y) k) (shellBand ω k (n - 2))) ^ 2)
      have h' : descendantsAverage Q j H ≤ Cd * M₀ ^ 2 * r * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2)) := by
        have hrr : ((j - 2 : ℕ) : ℝ) = r := by
          dsimp only [r, k]
          rw [Nat.cast_sub hj]
          push_cast
          ring
        rw [hrr] at h
        exact heq.symm.trans_le h
      have hσk := (hcomp M hM.2.1 (hγM.symm ▸ hγg.trans (min_le_right _ _)) k k le_rfl).1
      rw [hγM] at hσk
      have hsq := pow_le_pow_left₀ (by positivity) hσk 2
      rw [mul_pow _ (Real.sqrt γ), Real.sq_sqrt hγ.le, mul_pow] at hsq
      have hpow : (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2)) = ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * p ^ 2 := by
        dsimp only [p]
        rw [← mul_pow, ← Real.rpow_add (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        dsimp only [r]
        push_cast
        ring
      rw [hpow] at h'
      calc
        _ ≤ (sigmaBar M k)⁻¹ ^ 2 *
            (Cd * M₀ ^ 2 * r * (((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2 * p ^ 2)) := by gcongr
        _ = (Cd * M₀ ^ 2 * r * p ^ 2) *
            ((sigmaBar M k)⁻¹ ^ 2 * ((3 : ℝ) ^ (γ * (k : ℝ))) ^ 2) := by ring
        _ ≤ (Cd * M₀ ^ 2 * r * p ^ 2) * (S * γ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
  refine (descendantsAverage_le_descendantsAverage Q j hpt).trans ?_
  have hYn : 0 ≤ descendantsAverage Q j Y := descendantsAverage_nonneg _ _ _ fun P _ ↦ by
    dsimp only [Y]; split_ifs <;> positivity
  have hZn : 0 ≤ descendantsAverage Q j Z := descendantsAverage_nonneg _ _ _ fun P _ ↦ by
    dsimp only [Z]
    split_ifs with h
    · exact pow_nonneg (zero_le_one.trans h.le) 6
    · exact le_rfl
  rw [descendantsAverage_add, descendantsAverage_add, descendantsAverage_add,
    descendantsAverage_mul_left, descendantsAverage_const, descendantsAverage_mul_left,
    descendantsAverage_mul_left]
  have hM₁ : M₀ ^ 2 ≤ (1 + M₀) ^ 2 := pow_le_pow_left₀ hM₀ (by linarith only) 2
  have hmean : A * ((1 + M₀) ^ 2 * γ * (r + 1) * p ^ 3) +
      A * ((sigmaBar M k)⁻¹ ^ 2 * descendantsAverage Q j H) ≤
      C * (1 + M₀) ^ 2 * ((j : ℝ) + 1) * q ^ 3 * γ := by
    calc
      _ ≤ A * ((1 + M₀) ^ 2 * γ * (r + 1) * p ^ 3) +
          A * (Cd * S * ((1 + M₀) ^ 2 * (r + 1) * γ * p ^ 3)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hHavg.trans ?_) hA₀)
        have h1 : r ≤ r + 1 := by linarith only
        have h2 : p ^ 2 ≤ p ^ 3 := pow_le_pow_right₀ hp (by norm_num)
        gcongr
      _ = C * (1 + M₀) ^ 2 * (r + 1) * p ^ 3 * γ := by dsimp only [C]; ring
      _ ≤ _ := by gcongr
  have hrare : A * ((1 + M₀) ^ 2 * (r + 1) ^ 2 * p ^ 2) * descendantsAverage Q j Z ≤
      C * (1 + M₀) ^ 2 * ((j : ℝ) + 1) ^ 2 * q ^ 2 * descendantsAverage Q j Z := by
    apply mul_le_mul_of_nonneg_right _ hZn
    calc
      _ = A * (1 + M₀) ^ 2 * (r + 1) ^ 2 * p ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hY : A * γ * descendantsAverage Q j Y ≤ C * γ * descendantsAverage Q j Y := by gcongr
  rw [mul_assoc A ((sigmaBar M k)⁻¹ ^ 2)]
  linarith only [hmean, hrare, hY]

end QuenchedIntermittency
