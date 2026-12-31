module

public import AnomalousScaling.FirstOrder.OneShellA.Sign
public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The family of fields of one shell

The domains `V ∈ {□_m, W_z}` and the fields `a_{k-1}`, `a_k` and `a_k` with `j_k` negated, on
which the good event of `sections/13-first-order.tex:467-470` is taken, with the geometry of the
pair `i = (z, z')` and the identities between these fields and the matrices `T_z`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- The centres of `□_m` and of `W_z`. -/
@[expose] noncomputable def osaX (i : pairIndex d n L' L m) : Fin 2 → Vec d :=
  ![latticePt n 0, latticePt n i.1.1]

/-- The field of the sample `ω`, `ω` and `ω` with `j_k` negated, of cutoff `k - 1`, `k`, `k`,
on the domain `□_m` or `W_z`. -/
@[expose] noncomputable def osaEta (M : ABKModel d) (L m k : ℤ) (ω : ℤ → ShellField d)
    (a : Fin 3) (b : Fin 2) : CoeffField d :=
  coeffField M.nu (min (![m, L] b) (![k - 1, k, k] a)) (![ω, ω, osaNeg k ω] a)

theorem osaEta_elliptic [NeZero d] (M : ABKModel d) (i : pairIndex d n L' L m) (k : ℤ)
    (ω : ℤ → ShellField d) (a : Fin 3) (b : Fin 2) :
    IsUniformlyElliptic (cube (osaX i b) (![m, L] b)) (osaEta M L m k ω a b) :=
  coeffField_isUniformlyElliptic M.nu_pos _ _ (cube_isDomain _ _).2.1

private theorem osa_latticePt_eq {a b : ℤ} (hnb : n ≤ b) (hba : b ≤ a) {z : Fin d → ℤ}
    (hz : ∀ i, (3 : ℤ) ^ (a - n).toNat ∣ z i) :
    ∃ w : Fin d → ℤ, latticePt n z = latticePt b w := by
  choose q hq using hz
  refine ⟨fun i ↦ 3 ^ (a - b).toNat * q i, funext fun i ↦ ?_⟩
  have h : (a - n).toNat = (b - n).toNat + (a - b).toNat := by omega
  have hpow : (3 : ℝ) ^ b = 3 ^ n * 3 ^ (b - n).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ), Int.toNat_of_nonneg (by omega),
      add_sub_cancel]
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, hq i, h, pow_add]
  push_cast
  rw [hpow]
  ring

/-- The centres are in `3^{L'-2} ℤ^d`, `z ∈ □_{m-2}` and `z' - z ∈ □_{L-2}`. -/
theorem osa_geometry (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    (∀ b, ∃ w : Fin d → ℤ, osaX i b = latticePt (L' - 2) w) ∧
      (∃ w : Fin d → ℤ, latticePt n i.1.2 = latticePt (L' - 2) w) ∧
      ‖latticePt n i.1.1 - latticePt n (0 : Fin d → ℤ)‖ ≤ (3 : ℝ) ^ (m - 2) / 2 ∧
      ‖latticePt n i.1.2 - latticePt n i.1.1‖ ≤ (3 : ℝ) ^ (L - 2) / 2 := by
  have hn : n ≤ L' - 2 := by omega
  have hz := osa_latticePt_eq (a := L - 2) (b := L' - 2) hn (by omega) i.2.1.1
  have hz' : ∃ w : Fin d → ℤ, latticePt n i.1.2 = latticePt (L' - 2) w := by
    refine osa_latticePt_eq (a := L' - 2) hn le_rfl fun k ↦ ?_
    have h1 := i.2.2.1 k
    have h2 : (3 : ℤ) ^ (L' - 2 - n).toNat ∣ i.1.1 k :=
      (pow_dvd_pow 3 (by omega)).trans (i.2.1.1 k)
    simpa using dvd_add h1 h2
  have hnorm : ∀ (l : ℤ) (w : Fin d → ℤ), w ∈ cellIndex d n l →
      ‖latticePt n w‖ ≤ (3 : ℝ) ^ l / 2 := fun l w hw ↦ by
    have h : latticePt n w ∈ cube (0 : Vec d) l := ⟨_, hw, zero_add _⟩
    rw [mem_cube_iff_norm_sub_lt, sub_zero] at h
    exact h.le
  have hzero : ∀ k : ℤ, latticePt k (0 : Fin d → ℤ) = 0 := fun k ↦ by
    funext i
    simp [latticePt]
  have h0 := hzero n
  refine ⟨fun b ↦ ?_, hz', ?_, ?_⟩
  · fin_cases b
    · exact ⟨0, h0.trans (hzero _).symm⟩
    · exact hz
  · rw [h0, sub_zero]
    exact hnorm _ _ i.2.1.2
  · have h : latticePt n i.1.2 - latticePt n i.1.1 = latticePt n (i.1.2 - i.1.1) := by
      funext k
      simp only [latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, mul_sub]
    rw [h]
    exact hnorm _ _ i.2.2.2

/-- The smallest cube `z' + □_{L'}` is one-inner in both domains, and the cubes `z' + □_t` with
`t ≤ m - 2` are one-inner in `□_m`. -/
theorem osa_isFoInner (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hL : L' + 2 ≤ L) (hm : L + 2 ≤ m)
    (i : pairIndex d n L' L m) :
    (∀ t, L' ≤ t → t ≤ m - 2 →
        IsFoInner 1 L' (osaX i 0) m (latticePt n i.1.2) t) ∧
      ∀ b, IsFoInner 1 L' (osaX i b) (![m, L] b) (latticePt n i.1.2) L' := by
  obtain ⟨-, hlat, hz, hz'⟩ := osa_geometry hs i
  have h0 : ∀ t, L' ≤ t → t ≤ m - 2 → IsFoInner 1 L' (osaX i 0) m (latticePt n i.1.2) t := by
    intro t ht htm
    refine isFoInner_of (by omega) ht htm hlat ?_
    have h3 : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h := norm_sub_le_norm_sub_add_norm_sub (latticePt n i.1.2) (latticePt n i.1.1)
      (latticePt n (0 : Fin d → ℤ))
    rw [Nat.cast_one, one_mul]
    change ‖latticePt n i.1.2 - latticePt n (0 : Fin d → ℤ)‖ ≤ _
    linarith only [h, hz, hz', h3]
  refine ⟨h0, fun b ↦ ?_⟩
  fin_cases b
  · exact h0 L' le_rfl (by omega)
  · refine isFoInner_of (by omega) le_rfl (show L' ≤ L - 2 by omega) hlat ?_
    rw [Nat.cast_one, one_mul]
    exact hz'.trans (half_le_self (zpow_nonneg zero_le_three _))

/-- A negated shell above the cutoff does not change the field. -/
theorem osa_coeffField_neg_of_lt (ν : ℝ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    {l k : ℤ} (hlk : l < k) (x : Vec d) :
    coeffField ν l (osaNeg k ω) x = coeffField ν l ω x := by
  classical
  have hω' : Cutoff.LowerTailGood (osaNeg k ω) := AnomalousScaling.Block.blk_lowerTailGood_update hω k _
  simp only [coeffField, dite_eq_left hω, dite_eq_left hω', Cutoff.coefficientCutoff_apply]
  refine congrArg _ ?_
  ext a b
  rw [Cutoff.cutoff_apply_entry, Cutoff.cutoff_apply_entry]
  refine tsum_congr fun r ↦ ?_
  change osaNeg k ω (l - r) x a b = ω (l - r) x a b
  rw [osaNeg, Function.update_of_ne (by omega)]

/-- `a_k = a_{k-1} + j_k`, and `a_{k-1} - j_k` after negating `j_k`. -/
theorem osa_coeffField_shell (ν : ℝ) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (k : ℤ) (x : Vec d) :
    coeffField ν k ω x = coeffField ν (k - 1) ω x + ω k x ∧
      coeffField ν k (osaNeg k ω) x = coeffField ν (k - 1) ω x - ω k x := by
  have hω' : Cutoff.LowerTailGood (osaNeg k ω) := AnomalousScaling.Block.blk_lowerTailGood_update hω k _
  have h : ∀ ω₀ : ℤ → ShellField d, Cutoff.LowerTailGood ω₀ →
      coeffField ν k ω₀ x = coeffField ν (k - 1) ω₀ x + ω₀ k x := fun ω₀ h₀ ↦ by
    have h := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := x) h₀
      (show k - 1 ≤ k by omega)
    have hI : Finset.Ioc (k - 1) k = {k} := by
      ext j
      rw [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hI, Finset.sum_singleton] at h
    rw [← h, add_sub_cancel]
  refine ⟨h ω hω, ?_⟩
  rw [h _ hω', osa_coeffField_neg_of_lt ν hω (by omega), osaNeg, Function.update_self,
    ShellField.negate_apply]
  exact (sub_eq_add_neg _ _).symm

variable [NeZero d]

/-- `T_z` gains or loses the term `Γ_k` of the shell `k > L`. -/
theorem osaT_shell (M : ABKModel d) (i : pairIndex d n L' L m) {k : ℤ} (hk : L < k)
    (ω : ℤ → ShellField d) :
    ∃ Γ : Mat d, osaT M i k ω = osaT M i (k - 1) ω + Γ ∧
      osaT M i k (osaNeg k ω) = osaT M i (k - 1) ω - Γ := by
  set Γ : ℤ → (ℤ → ShellField d) → Mat d := fun j ω ↦ AnomalousScaling.Block.blkShellTerm M (latticePt n 0) m
    (m - L).toNat (cube (latticePt n i.1.1) (L - 2)) j ω with hΓ
  have hsum : ∀ ω₀, osaT M i k ω₀ = osaT M i (k - 1) ω₀ + Γ k ω₀ := fun ω₀ ↦ by
    have hI : Finset.Ioc L k = insert k (Finset.Ioc L (k - 1)) := by
      ext j
      rw [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ioc]
      omega
    rw [osaT, osaT, hI, Finset.sum_insert (by rw [Finset.mem_Ioc]; omega), add_comm]
  have hne : osaT M i (k - 1) (osaNeg k ω) = osaT M i (k - 1) ω := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h : j ≠ k := by
      have := (Finset.mem_Ioc.1 hj).2
      omega
    simp only [AnomalousScaling.Block.blkShellTerm, osaNeg, Function.update_of_ne h]
  have hodd : Γ k (osaNeg k ω) = -Γ k ω := by
    simp only [hΓ, AnomalousScaling.Block.blkShellTerm, osaNeg, Function.update_self]
    rw [← smul_neg]
    refine congrArg _ ?_
    ext a b
    simp only [volumeAverageMat, volumeAverage, AnomalousScaling.Fresh.oneShellMatrix_negate,
      Matrix.neg_apply, integral_neg, mul_neg]
  refine ⟨Γ k ω, hsum ω, ?_⟩
  rw [hsum, hne, hodd]
  exact (sub_eq_add_neg _ _).symm

end AnomalousScaling.FirstOrder
