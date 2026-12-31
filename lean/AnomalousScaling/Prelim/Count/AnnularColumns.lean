module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Response
import Algsuperdiff.Section3.Provider.BadEvents.LocalMeasurability
import Algsuperdiff.Section4.Probability.ShellActiveSigma
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Annular columns of the count array

The annulus corresponding to a column contains the closures of its stopped
cubes. The observation level grows with the annulus index, as in AZ 05:278.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem count_local_entry (M : ABKModel d) {U : Set (Vec d)} (hU : IsOpen U)
    {x : Vec d} (hx : x ∈ U) {m L : ℤ} (hm : m ≤ L) (i j : Fin d) :
    Measurable[Cutoff.lowerShellLocalCompletion M L U] (fun ω : ℤ → ShellField d ↦
      coeffField M.nu m ω x i j) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hr₂ : 0 < r / 2 := half_pos hr
  have hrU' := (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrU
  refine measurable_coeffField_entry_of M.nu m x ?_ (fun k hk a b ↦ ?_) i j
  · refine ⟨Set.univ, @MeasurableSet.univ _ (Cutoff.lowerShellLocalSigma L U), ?_⟩
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    exact propext (iff_true_intro hω)
  · have hL : k ≤ L := hk.trans hm
    have hki : L - ((L - k).toNat : ℤ) = k := by omega
    let m₁ := Cutoff.lowerShellLocalSigma L U
    let m₂ := ShellField.lihLocalSigma (d := d) U
    have hcoord : @Measurable _ _ m₁ m₂ (fun ω : ℤ → ShellField d ↦ ω k) := by
      have h := Cutoff.measurable_lowerShellLocal_coordinate L U (L - k).toNat
      rw [hki] at h
      exact h
    have heval := measurable_entry_eval_lihLocalSigma hr₂ hrU' a b
    exact (heval.comp hcoord).mono (Cutoff.lowerShellLocalSigma_le_completion M L U) le_rfl

theorem count_local_error_s [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s) {U : Set (Vec d)} (hU : IsOpen U)
    {y : Vec d} {l' L : ℤ} (hQ : closure (cube y l') ⊆ U) (hL : l' - 2 ≤ L) :
    Measurable[Cutoff.lowerShellLocalCompletion M L U] (fun ω : ℤ → ShellField d ↦
      homogErrorS s 1 y l' (coeffField M.nu (l' - 2) ω) (sigmaBar M (l' - 2))) := by
  let : MeasurableSpace (ℤ → ShellField d) := Cutoff.lowerShellLocalCompletion M L U
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  refine measurable_homogErrorS_of M.nu_pos hR y l'
    (fun ω i j ↦ (continuous_coeffField M.nu (l' - 2) ω).matrix_elem i j)
    (fun ω x i j ↦ coeffField_add_swap M.nu (l' - 2) ω x i j) ?_
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain hR y l').2.1)
    hs (Annealed.sigmaBar M (l' - 2)).2
  rintro n Q ⟨z, hz, rfl⟩ x hx i j
  have hsub := perturb_subcube_subset (1 : Mat d) y (show l' - (n : ℤ) ≤ l' by omega) hz
  rw [compare_rotCube_one y l'] at hsub
  exact count_local_entry M hU (hQ (closure_mono hsub hx)) hL i j


theorem count_annulus_open (x : Vec d) (i : ℤ) :
    IsOpen {z : Vec d | 9 / 10 * (3 : ℝ) ^ (i - 1) < ‖z - x‖ ∧
        ‖z - x‖ < 11 / 10 * (3 : ℝ) ^ i} :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

theorem measurable_countZ_of_s [NeZero d] {s : ℝ} {mΩ : MeasurableSpace (ℤ → ShellField d)}
    {Cd : ℝ} (hCd : 100 ≤ Cd) (ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ) (x : Vec d) (i : ℤ)
    (h : ∀ n : ℕ, ∀ y ∈ whitneyCentres Cd T x i (i - 1 - n),
      Measurable[mΩ] (fun ω : ℤ → ShellField d ↦
        homogErrorS s 1 y (i - 1 - n) (coeffField ν (i - 1 - n - 2) ω)
          (σbar (i - 1 - n - 2)))) :
    Measurable[mΩ] (fun ω ↦ countZS s Cd ν σbar T ω x i) := by
  let : MeasurableSpace (ℤ → ShellField d) := mΩ
  unfold countZS
  refine Measurable.tsum fun n ↦ measurable_const.mul ?_
  let k := i - 1 - (n : ℤ)
  let W := whitneyCentres Cd T x i k
  let f (ω : ℤ → ShellField d) (y : Vec d) := ENNReal.ofReal
    (homogErrorS s 1 y k (coeffField ν (k - 2) ω) (σbar (k - 2)) ^ 2)
  change Measurable (fun ω ↦ ⨆ y ∈ W, f ω y)
  have he : (fun ω ↦ ⨆ y : W, f ω y) = (fun ω ↦ ⨆ y ∈ W, f ω y) :=
    funext fun ω ↦ iSup_subtype'' W (f ω)
  rw [← he]
  have : Countable W := (ncard_whitneyCentres_le hCd T x i k).1.countable.to_subtype
  exact Measurable.iSup fun y : W ↦ ENNReal.measurable_ofReal.comp ((h n y y.2).pow_const 2)


/-- The annular observables are Borel on the full shell-sequence space (any exponent `s > 0`). -/
theorem measurable_countZ_s [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s) {Cd : ℝ}
    (hCd : 100 ≤ Cd) (T : Finset ℤ) (x : Vec d) (i : ℤ) :
    Measurable (fun ω ↦ countZS s Cd M.nu (sigmaBar M) T ω x i) := by
  apply measurable_countZ_of_s hCd
  intro n y _
  let k := i - 1 - (n : ℤ)
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  refine measurable_homogErrorS_of M.nu_pos hR y k
    (fun ω a b ↦ (continuous_coeffField M.nu (k - 2) ω).matrix_elem a b)
    (fun ω z a b ↦ coeffField_add_swap M.nu (k - 2) ω z a b) ?_
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain hR y k).2.1)
    hs (Annealed.sigmaBar M (k - 2)).2
  intro _ _ _ z _ a b
  exact measurable_coeffField_entry_of M.nu (k - 2) z (Cutoff.measurableSet_lowerTailGoodSet d)
    (fun L _ a b ↦ (ShellField.measurable_eval_entry z a b).comp (measurable_pi_apply L)) a b

/-- The annular observables are Borel on the full shell-sequence space. -/
theorem measurable_countZ [NeZero d] (M : ABKModel d) {Cd : ℝ}
    (hCd : 100 ≤ Cd) (T : Finset ℤ) (x : Vec d) (i : ℤ) :
    Measurable (fun ω ↦ countZ Cd M.nu (sigmaBar M) T ω x i) :=
  measurable_countZ_s M (s := 1 / 256) (by norm_num) hCd T x i

theorem measurable_countZ_annulus_s [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s) {Cd : ℝ}
    (hCd : 100 ≤ Cd) {N : ℕ} (hN : (3 : ℝ) ^ N ≤ Cd)
    (T : Finset ℤ) (x : Vec d) (i : ℤ) :
    Measurable[Cutoff.lowerShellLocalCompletion M (i - N)
      {z : Vec d | 9 / 10 * (3 : ℝ) ^ (i - 1) < ‖z - x‖ ∧ ‖z - x‖ < 11 / 10 * (3 : ℝ) ^ i}]
      (fun ω ↦ countZS s Cd M.nu (sigmaBar M) T ω x i) := by
  apply measurable_countZ_of_s hCd
  intro n y hy
  let k := i - 1 - (n : ℤ)
  have hyQ : y ∈ cube y k := mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  have hsk : (3 : ℝ) ^ (k + N) < (3 : ℝ) ^ i := calc
    _ = (3 : ℝ) ^ N * (3 : ℝ) ^ k := by rw [zpow_add₀ three_pos.ne', zpow_natCast, mul_comm]
    _ ≤ Cd * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ ‖y - x‖ := hy.2.2.2 _ hyQ
    _ < _ := hy.2.2.1
  have hk := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hsk
  exact count_local_error_s M hs (count_annulus_open x i)
    (closure_cube_subset_of_mem_whitneyCentres hCd hy) (by omega)


theorem count_annulus_separation (x : Vec d) {i j : ℤ} (hij : i + 3 ≤ j)
    {z w : Vec d} (hz : ‖z - x‖ < 11 / 10 * (3 : ℝ) ^ i)
    (hw : 9 / 10 * (3 : ℝ) ^ (j - 1) < ‖w - x‖) :
    (3 : ℝ) ^ i ≤ ‖z - w‖ := by
  have hpow : 9 * (3 : ℝ) ^ i ≤ (3 : ℝ) ^ (j - 1) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ three_pos.ne']
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hnorm : ‖w - x‖ ≤ ‖z - w‖ + ‖z - x‖ := by
    rw [norm_sub_rev z w]
    exact norm_sub_le_norm_sub_add_norm_sub w z x
  linarith only [hpow, hnorm, hz, hw, zpow_pos (show (0 : ℝ) < 3 by norm_num) i]

/-- Within each class modulo three, the annular scalar columns are mutually independent (any exponent `s > 0`). -/
theorem iIndepFun_countZ_mod_three_s [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s) {Cd : ℝ} (hCd : 100 ≤ Cd)
    {N : ℕ} (hCdN : (3 : ℝ) ^ N ≤ Cd) (hNd : Real.sqrt d ≤ (3 : ℝ) ^ N)
    (T : Finset ℤ) (x : Vec d) (b : ℤ) :
    iIndepFun (fun i (ω : ℤ → ShellField d) ↦
      countZS s Cd M.nu (sigmaBar M) T ω x (i * 3 + b)) M.P.toMeasure := by
  let j (i : ℤ) := i * 3 + b
  let L (i : ℤ) := j i - (N : ℤ)
  let U (i : ℤ) := {z : Vec d | 9 / 10 * (3 : ℝ) ^ (j i - 1) < ‖z - x‖ ∧
    ‖z - x‖ < 11 / 10 * (3 : ℝ) ^ j i}
  have hpow (i : ℤ) : Real.sqrt d * (3 : ℝ) ^ L i ≤ (3 : ℝ) ^ j i := calc
    _ ≤ (3 : ℝ) ^ N * (3 : ℝ) ^ L i := mul_le_mul_of_nonneg_right hNd (by positivity)
    _ = _ := by
      rw [← zpow_natCast, ← zpow_add₀ three_pos.ne']
      congr 1
      dsimp [L]
      omega
  have hsep : Pairwise fun i k : ℤ ↦
      Algsuperdiff.Section4.Probability.SeparatedBy
        (Real.sqrt d * (3 : ℝ) ^ min (L i) (L k)) (U i) (U k) := by
    intro i k hne z w hz hw
    have hz' : z ∈ U i := hz
    have hw' : w ∈ U k := hw
    rcases lt_or_gt_of_ne hne with hik | hki
    · have hL : L i ≤ L k := by dsimp [L, j]; omega
      rw [min_eq_left hL]
      exact (hpow i).trans ((count_annulus_separation x (by dsimp [j]; omega) hz'.2 hw'.1).trans
        (ShellField.norm_vec_le_vecNorm _))
    · have hL : L k ≤ L i := by dsimp [L, j]; omega
      rw [min_eq_right hL]
      have h := count_annulus_separation x (by dsimp [j]; omega) hw'.2 hz'.1
      rw [norm_sub_rev w z] at h
      exact (hpow k).trans (h.trans (ShellField.norm_vec_le_vecNorm _))
  have hi := Algsuperdiff.Section4.Probability.iIndep_lowerShellLocalSigma_of_varyingLevel M L
    (fun i ↦ (count_annulus_open x (j i)).measurableSet) hsep
  have hc := Algsuperdiff.Section4.Probability.iIndep_lowerShellLocalCompletion_of_iIndep M L U hi
  exact iIndep_of_iIndep_of_le hc fun i ↦
    (measurable_countZ_annulus_s M hs hCd hCdN T x (j i)).comap_le

/-- Within each class modulo three, the annular scalar columns are mutually independent. -/
theorem iIndepFun_countZ_mod_three [NeZero d] (M : ABKModel d) {Cd : ℝ} (hCd : 100 ≤ Cd)
    {N : ℕ} (hCdN : (3 : ℝ) ^ N ≤ Cd) (hNd : Real.sqrt d ≤ (3 : ℝ) ^ N)
    (T : Finset ℤ) (x : Vec d) (b : ℤ) :
    iIndepFun (fun i (ω : ℤ → ShellField d) ↦
      countZ Cd M.nu (sigmaBar M) T ω x (i * 3 + b)) M.P.toMeasure :=
  iIndepFun_countZ_mod_three_s M (s := 1 / 256) (by norm_num) hCd hCdN hNd T x b

end AnomalousScaling
