module

public import AnomalousScaling.Root.CountA.BandError
public import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SmoothTransport
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.Weighted.TransferB.BadPrelim
import AnomalousScaling.Weighted.TransferB.Fields

/-!
# Dilution of the near errors in the band

The near subcubes of a parent path cube are estimated by the plain
family of the child, giving `sections/07-root.tex:377–383`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions AnomalousScaling.Weighted AnomalousScaling.TwoLevel
open scoped ENNReal NNReal

namespace AnomalousScaling.Root

private theorem countA_pathCentre_lattice {d : ℕ} (T : Finset ℤ) {c i : ℤ}
    (hc : c ∈ T) (hi : c + 2 ≤ i) (z : Vec d) :
    ∃ p : Fin d → ℤ, pathCentre T i z = (3 : ℝ) ^ (c - 2) • fun j ↦ (p j : ℝ) := by
  let U := T.filter (fun t ↦ t + 2 ≤ i)
  have hcU : c ∈ U := Finset.mem_filter.2 ⟨hc, hi⟩
  have hU : U.Nonempty := ⟨c, hcU⟩
  let t := U.max' hU
  have hct := Finset.le_max' U c hcU
  let n := (t + 1 - (c - 2)).toNat
  have hn : t + 1 = c - 2 + n := by omega
  let p (j : Fin d) : ℤ := 3 ^ n * ⌊z j / (3 : ℝ) ^ (t + 1) + 1 / 2⌋
  refine ⟨p, ?_⟩
  unfold pathCentre
  rw [dite_eq_left hU]
  ext j
  change (3 : ℝ) ^ (t + 1) * (⌊z j / (3 : ℝ) ^ (t + 1) + 1 / 2⌋ : ℝ) =
    (3 : ℝ) ^ (c - 2) * (p j : ℝ)
  have hz : (3 : ℝ) ^ (t + 1) = (3 : ℝ) ^ (c - 2) * (3 : ℝ) ^ n := by
    rw [hn, zpow_add₀ three_ne_zero, zpow_natCast]
  dsimp only [p]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc, ← hz]

/-- At each band scale the full path error is bounded by the far part plus
the diluted weighted error on the child's plain family. -/
theorem exists_countA_band_dilution (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {ν : ℝ}, 0 < ν →
      ∀ (σbar : ℤ → ℝ) (T : Finset ℤ) (V : Window d), V.scale ∈ T →
      ∀ (z : Vec d) {i c₀ : ℤ}, V.scale + 2 ≤ i → 0 < σbar i →
      ∀ (ω : ℤ → ShellField d),
      let a : CoeffField d := fun x ↦ coeffField ν c₀ ω x -
        volumeAverageMat (rotCube (V.rot : Mat d) (pathCentre T i z) i) (shellBand ω i c₀)
      ENNReal.ofReal (pathError ν σbar T (V.rot : Mat d) ω z i c₀) ≤
        (C : ℝ≥0∞) * (countA_farError ν (σbar i) T V z i c₀ ω +
          ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 32 : ℝ) * ((i : ℝ) - V.scale))) *
            ENNReal.ofReal (V.error .pl (1 / 32) a (σbar i))) := by
  obtain ⟨C, hC, hD⟩ := exists_transfer_dilution d hd
  refine ⟨C, hC, ?_⟩
  intro ν hν σbar T V hV z i c₀ hi hσ ω a
  let y := pathCentre T i z
  let Q := rotCube (V.rot : Mat d) y i
  let H := volumeAverageMat Q (shellBand ω i c₀)
  let U := V.nbhd (rhoC d + 3)
  have hQ := rotCube_isDomain V.rot.2 y i
  have hHa := matTranspose_volumeAverageMat_of_skew hQ.1.measurableSet
    (fun x _ ↦ matTranspose_shellBand ω i c₀ x)
  have ha (S : Set (Vec d)) (hS : Bornology.IsBounded S) : IsUniformlyElliptic S a := by
    have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
    have hs : matTranspose (-H) = -(-H) := by
      change (-H).transpose = -(-H)
      rw [Matrix.transpose_neg, show H.transpose = -H from hHa]
    simpa only [a, H, Q, y, sub_eq_add_neg] using
      (coeffField_isUniformlyElliptic hν c₀ ω hS).add_constant_skew hs
  have hQerr : ENNReal.ofReal (pathError ν σbar T (V.rot : Mat d) ω z i c₀) =
      (∑' n : ℕ, transferWeight (1 / 32) n *
        ⨆ Q' ∈ triadicSubcubes (V.rot : Mat d) y i (i - n),
          ENNReal.ofReal (coarseJ Q' a (σbar i))) ^ (1 / 2 : ℝ) := by
    unfold pathError
    have he : (fun x ↦ coeffField ν c₀ ω x - coeffField ν i ω x) = shellBand ω i c₀ := by
      funext x
      rw [coeffField_eq_add_shellBand ν ω i c₀ x, add_sub_cancel_left]
    rw [he]
    exact ofReal_homogErrorS_eq_tsum V.rot.2 (ha Q hQ.2.1) (by norm_num) hσ
  let S : Set (Vec d) → ℝ≥0∞ := fun P ↦ ENNReal.ofReal (coarseJ P a (σbar i))
  have hs (R : Mat d) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (j : ℤ) :
      S (rotCube R x j) ≤ (∑ᶠ P ∈ triadicSubcubes R x j (j - 1), S P) / 3 ^ d := by
    have hf := finite_triadicSubcubes R x (show j - 1 ≤ j by omega)
    have h := coarseJ_rotCube_le_average hR (ha _ (rotCube_isDomain hR x j).2.1) hσ 1
    rw [Nat.cast_one, mul_one, finsum_mem_eq_finite_toFinset_sum _ hf] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, ENNReal.ofReal_div_of_pos (pow_pos three_pos _),
      ENNReal.ofReal_pow zero_le_three, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun P _ ↦ coarseJ_nonneg P a (σbar i)]
  let B : ℤ → ℝ≥0∞ := fun k ↦ ⨆ x ∈ V.family .pl k, S (rotCube (V.rot : Mat d) x k)
  have hB (k : ℤ) (_ : k ≤ V.scale - 2) (x : Vec d) (hx : x ∈ V.family .pl k) :
      S (rotCube (V.rot : Mat d) x k) ≤ B k := le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  have hD' := hD V y i (by omega) (countA_pathCentre_lattice T hV hi z) (1 / 32)
    (by norm_num) (by norm_num) S (fun _ _ _ _ ↦ ENNReal.ofReal_ne_top)
    (fun R hR x j _ ↦ hs R hR x j) B hB
  have hbs : (∑' n : ℕ, transferWeight (1 / 32) (n + 2) * B (V.scale - 2 - n)) ^
      (1 / 2 : ℝ) = ENNReal.ofReal (V.error .pl (1 / 32) a (σbar i)) := by
    rw [(V.ofReal_error .pl (by norm_num) le_rfl (ha U (rootNear_isBounded_nbhd V _))
      (fun k P hP ↦ by
        change P ∈ (fun x ↦ rotCube (V.rot : Mat d) x k) '' V.family .pl k at hP
        obtain ⟨_, hx, rfl⟩ := hP
        exact (V.rotCube_family_subset hx).trans (V.nbhd_mono (by unfold rhoC; linarith only))) hσ).2]
    rw [← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have htop : Flavor.pl.top V.scale = V.scale - 2 := rfl
    have hstep : V.scale - (V.scale - 2 - (n : ℤ)) = ((n + 2 : ℕ) : ℤ) := by omega
    rw [htop, hstep, ← mul_assoc, transferWeight, ← ENNReal.ofReal_mul
      (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by norm_num : -(2 * (1 / 32 : ℝ)) ≤ 0)))]
    rw [Int.cast_natCast]
  rw [hbs] at hD'
  exact hQerr.trans_le hD'

end AnomalousScaling.Root
