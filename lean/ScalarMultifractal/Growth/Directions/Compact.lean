module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Solution
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Growth.Directions.Inviscid
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Growth.Directions.Windows
import ScalarMultifractal.SignedPerm.Average

/-!
# Frobenius moments of the inviscid cells which meet a compact set

For a compact subset `K` of the open unit cube, the volume-weighted sum of the Frobenius moments of
the cells of scale `-k` meeting `K` is at most a constant times the inviscid structure function of
depth `k` (Lemma 6.4(c)). Large depths use windows of a fixed scale, small depths the maximum
principle and the lower bound of the structure function.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Growth

variable {d : ℕ}

private theorem frobNorm_le_sum_entries (B : Mat d) :
    frobNorm B ≤ ∑ p : Fin d × Fin d, |B p.1 p.2| := by
  rw [← SignedPerm.matrixFrobeniusNorm_eq_frobNorm, Fintype.sum_prod_type]
  exact Book.Ch02.matrixFrobeniusNorm_le_sum_abs_entries B

private theorem frobNorm_rpow_le_sum_entries (hd : 1 ≤ d) (B : Mat d) {s P : ℝ} (hs : 1 ≤ s)
    (hsP : s ≤ P) :
    frobNorm B ^ s ≤ ((d : ℝ) * d) ^ P * ∑ p : Fin d × Fin d, |B p.1 p.2| ^ s := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d × Fin d))
    (fun p ↦ B p.1 p.2) hs
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  refine (Real.rpow_le_rpow (frobNorm_nonneg B) (frobNorm_le_sum_entries B) (by linarith)).trans
    (h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le h1 h1) (by linarith)

/-- **The maximum principle for the inviscid cells of the unit cube.** For every cell of scale `-k`,
`k ≥ 0`, of the unit cube and every order `s ≥ 0`, the Frobenius moment is a.e. measurable and at
most `(d^3 3^k)^s`. -/
theorem exists_inviscid_cell_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 0 ≤ s → ∀ k : ℤ, 0 ≤ k → ∀ y ∈ cellIndex d (-k) 0,
        AEMeasurable (fun ω ↦ ENNReal.ofReal
          (frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ^ s)) M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ^ s)
          ∂M.P.toMeasure ≤ ENNReal.ofReal (((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot s hs k hk y hy ↦ ?_⟩
  have hsub : cube (latticePt (-k) y) (-k) ⊆ cube 0 0 := by
    rwa [← gndesc_cellIndex_eq (by omega : -k ≤ 0)] at hy
  refine ⟨(H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot (-k) y hsub _
    (exconv_continuous_frobNorm_rpow hs)).ennreal_ofReal, ?_⟩
  obtain ⟨α, -, hα⟩ := H2 γ hγ (hle.trans (min_le_right _ _))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hbound : ∀ᵐ ω ∂M.P.toMeasure,
      frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ≤ (d : ℝ) ^ 3 * (3 : ℝ) ^ k := by
    filter_upwards [(hα M hM hrot).1] with ω hω
    refine (frobNorm_le_sum_entries _).trans ((Finset.sum_le_sum fun p _ ↦
      ivcells_entry_bound (fun ξ ↦ (hω 0 ξ).1) hsub p.1 p.2).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, zpow_neg, inv_inv]
    have hsq : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc (d : ℝ) * d * ((3 : ℝ) ^ k * Real.sqrt d) ≤ (d : ℝ) * d * ((3 : ℝ) ^ k * d) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s) ∂M.P.toMeasure :=
        lintegral_mono_ae (hbound.mono fun ω h ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (frobNorm_nonneg _) h hs))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- A compact subset of the open unit cube lies in a closed cube `{|x|_∞ ≤ N 3^{-(j+5)}}` with
`2 N + 9 = 3^{j+5}`. -/
private theorem exists_subset_closedBall {K : Set (Vec d)} (hK : IsCompact K)
    (hsub : K ⊆ cube 0 0) :
    ∃ j N : ℕ, 2 * N + 9 = 3 ^ (j + 5) ∧ K ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (j + 5)) := by
  obtain ⟨r, hr, hKr⟩ : ∃ r : ℝ, r < 1 / 2 ∧ ∀ x ∈ K, ‖x‖ ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, by norm_num, by simp⟩
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have h := mem_cube_iff_norm_sub_lt.1 (hsub hx)
      rw [sub_zero, zpow_zero] at h
      exact ⟨‖x‖, h, fun y hy ↦ hmax hy⟩
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < 1 - 2 * r)
    (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨h, hh⟩ : Odd (3 ^ (j + 5)) := Odd.pow (by decide)
  have h5 : 3 ^ 5 ≤ 3 ^ (j + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨j, h - 4, by omega, fun x hx ↦ mem_closedBall_zero_iff.2 ((hKr x hx).trans ?_)⟩
  have hN : 2 * ((h - 4 : ℕ) : ℝ) + 9 = 3 ^ (j + 5) := by
    exact_mod_cast (by omega : 2 * (h - 4) + 9 = 3 ^ (j + 5))
  rw [le_div_iff₀ (by positivity)]
  have hp : (0 : ℝ) < 3 ^ j := by positivity
  rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ hp] at hj
  rw [pow_add] at hN ⊢
  nlinarith

/-- The entries of the cells near a compact set: the volume-weighted sum of the moments of one entry
equals the mean of the weighted sum. -/
private theorem sum_volume_mul_lintegral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : ℤ) {Y : Set (Fin d → ℤ)} (hY : Y.Finite) (g : (Fin d → ℤ) → Ω → ℝ)
    (hg : ∀ y ∈ Y, AEMeasurable (g y) μ) (hg0 : ∀ y ω, 0 ≤ g y ω) :
    ∑ y ∈ hY.toFinset, volume (cube (latticePt (-k) y) (-k)) * ∫⁻ ω, ENNReal.ofReal (g y ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ Y, (3 : ℝ) ^ (-(k * d : ℤ)) * g y ω) ∂μ := by
  have hc : (0 : ℝ) ≤ (3 : ℝ) ^ (-(k * d : ℤ)) := by positivity
  have hv : ∀ y : Fin d → ℤ, volume (cube (latticePt (-k) y) (-k)) =
      ENNReal.ofReal ((3 : ℝ) ^ (-(k * d : ℤ))) := fun y ↦ by
    rw [Cells.volume_cube_eq_ofReal, ← Real.rpow_intCast]
    congr 2
    push_cast
    ring
  simp only [finsum_mem_eq_finite_toFinset_sum _ hY]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg hc (hg0 y _), ENNReal.ofReal_mul hc]
  rw [lintegral_finsetSum' _ fun y hy ↦
    ((hg y (hY.mem_toFinset.1 hy)).ennreal_ofReal).const_mul _]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hv, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The inviscid structure functions in two directions are comparable, and the depth can be
increased. -/
private theorem exists_inviscidStructureFn_le_direction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) :
    ∃ γ0 A : ℝ, 0 < γ0 ∧ 0 < A ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 →
      Book.Ch02.vecNorm e' = 1 → ∀ (N N' : ℤ) (hN : 2 ≤ N) (hN' : N ≤ N'),
        inviscidStructureFn M e s N hN ≤
          ENNReal.ofReal A * inviscidStructureFn M e' s N' (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exists_inviscidStructureFn_directions d hd cstar hcstar P
  obtain ⟨γ2, h2, H2⟩ := exists_inviscidStructureFn_monotone d hd cstar hcstar
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc : 0 < min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)) := lt_min (by positivity) (by positivity)
  refine ⟨min γ1 γ2, (min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2)))⁻¹, lt_min h1 h2, inv_pos.2 hc,
    fun γ hγ hle M hM hrot s hs hsP e e' he he' N N' hN hN' ↦ ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  have hu := (H1 γ hγ hle1 M hM hrot s hs hsP e he N hN).2.2.2.2.2.1
  have hl := (H1 γ hγ hle1 M hM hrot s hs hsP e' he' N hN).2.2.2.2.1
  have hm := (H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot s hs e' he').1 N N' hN hN'
  refine hu.trans ?_
  have h := mul_le_mul_right (hl.trans hm)
    (ENNReal.ofReal (min (1 / (d : ℝ)) ((d : ℝ) ^ (-P / 2))))⁻¹
  rwa [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_inv_of_pos hc] at h

private theorem vecNorm_single (a : Fin d) :
    Book.Ch02.vecNorm (Pi.single a (1 : ℝ) : Vec d) = 1 := by
  simp [Book.Ch02.vecNorm]

private theorem vecDot_single_mulVec_single (B : Mat d) (a b : Fin d) :
    vecDot (Pi.single a 1) (matVecMul B (Pi.single b 1)) = B a b := by
  simp [vecDot, matVecMul, Pi.single_apply]

/-- Large depths: the bound for the cells of scale `-(t + j + 5)`. -/
private theorem exists_compact_sum_deep (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ j N : ℕ, 2 * N + 9 ≤ 3 ^ (j + 5) → ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ W : Set (Vec d), W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (j + 5)) → ∀ t : ℕ,
        ∑ y ∈ (exosc_finite_cellsIn (d := d) ((t : ℤ) + (j + 5)) W).toFinset,
          volume (cube (latticePt (-((t : ℤ) + (j + 5))) y) (-((t : ℤ) + (j + 5)))) *
            ∫⁻ ω, ENNReal.ofReal (frobNorm (inviscidCellMatrix 0
              (latticePt (-((t : ℤ) + (j + 5))) y) (-((t : ℤ) + (j + 5))) ω) ^ s) ∂M.P.toMeasure ≤
        ENNReal.ofReal C * inviscidStructureFn M e' s ((t : ℤ) + (j + 5)) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, C, h1, hC, H1⟩ := exists_lintegral_window_sum_le d hd cstar hcstar P hP
  obtain ⟨γ2, A, h2, hA, H2⟩ := exists_inviscidStructureFn_le_direction d hd cstar hcstar P
  obtain ⟨γ3, h3, H3⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min h1 (lt_min h2 h3), fun j N hN ↦ ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set K : ℝ := (2 * N + 1) ^ d * ((3 : ℝ) ^ (j + 3) * Real.sqrt d) ^ P * C ^ P with hK
  have hK0 : 0 < K := by positivity
  set D : ℝ := ((d : ℝ) * d) ^ P with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * ((d : ℝ) * d * (K * A)), by positivity, ?_⟩
  intro γ hγ hle M hM hrot s hs hsP e' he' W hW t
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hle2, hle3⟩ := hle
  have hs0 : 0 ≤ s := by linarith
  set k : ℤ := (t : ℤ) + (j + 5) with hk
  have hYf := exosc_finite_cellsIn (d := d) k W
  let B : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun y ω ↦
    inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω
  have hmeas : ∀ (p : Fin d × Fin d), ∀ y ∈ {y ∈ cellIndex d (-k) 0 |
      (cube (latticePt (-k) y) (-k) ∩ W).Nonempty},
      AEMeasurable (fun ω ↦ |B y ω p.1 p.2| ^ s) M.P.toMeasure := by
    intro p y hy
    have hsub : cube (latticePt (-k) y) (-k) ⊆ cube 0 0 := by
      have h := hy.1
      rwa [← gndesc_cellIndex_eq (by omega : -k ≤ 0)] at h
    have hc : Continuous fun Q : Mat d ↦ |Q p.1 p.2| ^ s :=
      ((continuous_apply_apply p.1 p.2).abs).rpow_const fun _ ↦ Or.inr hs0
    exact H3 γ hγ hle3 M hM hrot (-k) y hsub _ hc
  have hentry : ∀ p : Fin d × Fin d, ∑ y ∈ hYf.toFinset, volume (cube (latticePt (-k) y) (-k)) *
      ∫⁻ ω, ENNReal.ofReal (|B y ω p.1 p.2| ^ s) ∂M.P.toMeasure ≤
      ENNReal.ofReal (K * A) * inviscidStructureFn M e' s k (by omega) := by
    intro p
    rw [sum_volume_mul_lintegral_eq k hYf (fun y ω ↦ |B y ω p.1 p.2| ^ s) (hmeas p)
      fun _ _ ↦ by positivity]
    have h := H1 γ hγ hle1 M hM hrot s hs hsP j N hN W hW (Pi.single p.1 1) (Pi.single p.2 1)
      (vecNorm_single _) (vecNorm_single _) t
    simp only [vecDot_single_mulVec_single] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul hK0.le, mul_assoc (ENNReal.ofReal K)]
    exact mul_le_mul_right (H2 γ hγ hle2 M hM hrot s hs hsP (Pi.single p.1 1) e'
      (vecNorm_single _) he' ((t : ℤ) + 2) k (by omega) (by omega)) _
  have hcell : ∀ y ∈ hYf.toFinset, ∫⁻ ω, ENNReal.ofReal (frobNorm (B y ω) ^ s) ∂M.P.toMeasure ≤
      ENNReal.ofReal D * ∑ p : Fin d × Fin d,
        ∫⁻ ω, ENNReal.ofReal (|B y ω p.1 p.2| ^ s) ∂M.P.toMeasure := by
    intro y hy
    rw [← lintegral_finsetSum' _ fun p _ ↦ (hmeas p y (hYf.mem_toFinset.1 hy)).ennreal_ofReal,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ by positivity, ← ENNReal.ofReal_mul hD0.le]
    exact ENNReal.ofReal_le_ofReal (frobNorm_rpow_le_sum_entries (by omega) _ hs hsP)
  calc _ ≤ ∑ y ∈ hYf.toFinset, volume (cube (latticePt (-k) y) (-k)) * (ENNReal.ofReal D *
          ∑ p : Fin d × Fin d, ∫⁻ ω, ENNReal.ofReal (|B y ω p.1 p.2| ^ s) ∂M.P.toMeasure) :=
        Finset.sum_le_sum fun y hy ↦ mul_le_mul_right (hcell y hy) _
    _ = ENNReal.ofReal D * ∑ p : Fin d × Fin d, ∑ y ∈ hYf.toFinset,
          volume (cube (latticePt (-k) y) (-k)) *
            ∫⁻ ω, ENNReal.ofReal (|B y ω p.1 p.2| ^ s) ∂M.P.toMeasure := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ ENNReal.ofReal D * ∑ _p : Fin d × Fin d,
          ENNReal.ofReal (K * A) * inviscidStructureFn M e' s k (by omega) :=
        mul_le_mul_right (Finset.sum_le_sum fun p _ ↦ hentry p) _
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul hD0.le, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) * d),
          ← Nat.cast_mul, ENNReal.ofReal_natCast]
        ring

/-- Small depths: the total volume of the cells is at most one, so their weighted moments are at
most the bound of the maximum principle. -/
private theorem exists_compact_sum_shallow (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 0 ≤ s → ∀ k : ℤ, 0 ≤ k → ∀ W : Set (Vec d),
        ∑ y ∈ (exosc_finite_cellsIn (d := d) k W).toFinset,
          volume (cube (latticePt (-k) y) (-k)) * ∫⁻ ω, ENNReal.ofReal
            (frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ^ s) ∂M.P.toMeasure ≤
        ENNReal.ofReal (((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ0, h0, H⟩ := exists_inviscid_cell_moment_le d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot s hs k hk W ↦ ?_⟩
  have hYf := exosc_finite_cellsIn (d := d) k W
  have hcard : hYf.toFinset.card ≤ 3 ^ (d * k.toNat) := by
    have h := TwoLevel.ncard_cellIndex_eq_pow (d := d) (by omega : -k ≤ 0)
    rw [show 0 - -k = k by ring] at h
    rw [← h, ← Set.ncard_eq_toFinset_card _ hYf]
    exact Set.ncard_le_ncard (fun _ hy ↦ hy.1) (finite_cellIndex d (-k) 0)
  have hv : ∀ y : Fin d → ℤ, volume (cube (latticePt (-k) y) (-k)) =
      ((3 ^ (d * k.toNat) : ℕ) : ℝ≥0∞)⁻¹ := fun y ↦ by
    have hr : (3 : ℝ) ^ ((d : ℝ) * ((-k : ℤ) : ℝ)) = (((3 ^ (d * k.toNat) : ℕ) : ℝ))⁻¹ := by
      have hkc : (k : ℝ) = (k.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
      rw [Int.cast_neg, hkc, mul_neg, Real.rpow_neg (by norm_num), ← Nat.cast_mul,
        Real.rpow_natCast]
      push_cast
      rfl
    rw [Cells.volume_cube_eq_ofReal, hr, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  calc _ ≤ ∑ _y ∈ hYf.toFinset, ((3 ^ (d * k.toNat) : ℕ) : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [hv]
        exact mul_le_mul_right
          (H γ hγ hle M hM hrot s hs k hk y (hYf.mem_toFinset.1 hy).1).2 _
    _ = (hYf.toFinset.card * ((3 ^ (d * k.toNat) : ℕ) : ℝ≥0∞)⁻¹) *
          ENNReal.ofReal (((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 * ENNReal.ofReal (((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s) := by
        refine mul_le_mul_left ?_ _
        rw [← div_eq_mul_inv]
        exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hcard)
    _ = _ := one_mul _

/-- **The Frobenius moments of the inviscid cells meeting a compact set.** There is a threshold
`γ0 > 0` such that for every `γ ≤ γ0` and every compact subset `K` of the open unit cube there is a
constant `CK > 0`, chosen before the model, the order, the direction and the depth, such that for
every model, every order `1 ≤ s ≤ P`, every unit vector `e'` and every depth `k ≥ 2`: each Frobenius
moment of a cell of scale `-k` meeting `K` is a.e. measurable with a finite mean, and the
volume-weighted sum of these means is at most `CK` times the inviscid structure function. -/
theorem exists_compact_sum_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∃ CK : ℝ, 0 < CK ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ (k : ℤ) (hk : 2 ≤ k),
          let cells : Set (Fin d → ℤ) :=
            {y | y ∈ cellIndex d (-k) 0 ∧ (cube (latticePt (-k) y) (-k) ∩ K).Nonempty}
          (∀ y ∈ cells, AEMeasurable (fun ω ↦ ENNReal.ofReal
              (frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ^ s)) M.P.toMeasure ∧
            ∫⁻ ω, ENNReal.ofReal (frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ^ s)
              ∂M.P.toMeasure < ⊤) ∧
          ∑ᶠ y ∈ cells, volume (cube (latticePt (-k) y) (-k)) *
              ∫⁻ ω, ENNReal.ofReal (frobNorm (inviscidCellMatrix 0 (latticePt (-k) y) (-k) ω) ^ s)
                ∂M.P.toMeasure ≤
            ENNReal.ofReal CK * inviscidStructureFn M e' s k hk := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exists_compact_sum_deep d hd cstar hcstar P hP
  obtain ⟨γ2, h2, H2⟩ := exists_compact_sum_shallow d hd cstar hcstar
  obtain ⟨γ3, h3, H3⟩ := exists_inviscid_cell_moment_le d hd cstar hcstar
  obtain ⟨γ4, h4, H4⟩ := exists_inviscidStructureFn_monotone d hd cstar hcstar
  refine ⟨min (min γ1 γ2) (min γ3 γ4), lt_min (lt_min h1 h2) (lt_min h3 h4),
    fun γ hγ hle K hK hKsub ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  obtain ⟨j, N, hN, hKN⟩ := exists_subset_closedBall hK hKsub
  obtain ⟨C, hC, H1⟩ := H1 j N hN.le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set E : ℝ := ((d : ℝ) ^ 3 * (3 : ℝ) ^ ((j : ℤ) + 5)) ^ P / (3 / 4 : ℝ) ^ P with hE
  have hE0 : 0 < E := by positivity
  refine ⟨max C E, lt_max_of_lt_left hC, fun M hM hrot s hs hsP e' he' k hk ↦ ?_⟩
  intro cells
  have hs0 : 0 ≤ s := by linarith
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have h := H3 γ hγ hle3 M hM hrot s hs0 k (by omega) y hy.1
    exact ⟨h.1, h.2.trans_lt ENNReal.ofReal_lt_top⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ (exosc_finite_cellsIn (d := d) k K)]
    rcases le_or_gt ((j : ℤ) + 5) k with hkj | hkj
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = (t : ℤ) + (j + 5) := ⟨(k - (j + 5)).toNat, by omega⟩
      exact (H1 γ hγ hle1 M hM hrot s hs hsP e' he' K hKN t).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    · refine (H2 γ hγ hle2 M hM hrot s hs0 k (by omega) K).trans ?_
      have hlow := (H4 γ hγ hle4 M hM hrot s hs e' he').2 k hk
      have h31 : (1 : ℝ) ≤ (d : ℝ) ^ 3 * (3 : ℝ) ^ ((j : ℤ) + 5) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1)
          (one_le_zpow₀ (by norm_num) (by omega))
      have hreal : ((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s ≤ E * (3 / 4 : ℝ) ^ s := by
        have ha : ((d : ℝ) ^ 3 * (3 : ℝ) ^ k) ^ s ≤
            ((d : ℝ) ^ 3 * (3 : ℝ) ^ ((j : ℤ) + 5)) ^ P := by
          refine le_trans (Real.rpow_le_rpow (by positivity) ?_ hs0)
            (Real.rpow_le_rpow_of_exponent_le h31 hsP)
          exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hkj.le)
            (by positivity)
        have hb : (3 / 4 : ℝ) ^ P ≤ (3 / 4 : ℝ) ^ s :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hsP
        calc _ ≤ ((d : ℝ) ^ 3 * (3 : ℝ) ^ ((j : ℤ) + 5)) ^ P := ha
          _ = E * (3 / 4 : ℝ) ^ P := by rw [hE, div_mul_cancel₀ _ (by positivity)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hb hE0.le
      calc _ ≤ ENNReal.ofReal (E * (3 / 4 : ℝ) ^ s) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal E * ENNReal.ofReal ((3 / 4 : ℝ) ^ s) := ENNReal.ofReal_mul hE0.le
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hlow

end ScalarMultifractal.Growth
