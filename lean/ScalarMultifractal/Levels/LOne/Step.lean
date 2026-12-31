module

public import ScalarMultifractal.Levels.LOne.Local
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowCD.Energy
import IntermittentField.Exponents.Dimension.Cells
import ScalarMultifractal.Levels.LOne.Cover

/-!
# One step of the `L¹` Caccioppoli iteration

The energy in the ball of radius `ρ` is bounded by a small multiple of the energy in a slightly
larger ball and by the square of the `L¹` norm. The `L²` Caccioppoli inequality is applied at the
scale `k = i - K`, and the `L²` norm is interpolated on the triadic cells of scale `k - 2g`
(`sections/07-levels.tex:67-79`). The balls are those of the supremum norm.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

/-- A cube around the centre of a cell which meets a ball. -/
private theorem cube_subset_ball {x c : Vec d} {n k : ℤ} {ρ s : ℝ}
    (h : (cube c n ∩ Metric.ball x ρ).Nonempty) (hs : (3 : ℝ) ^ n + 3 ^ k ≤ 2 * s) :
    cube c k ⊆ Metric.ball x (ρ + s) := by
  obtain ⟨q, hq, hqx⟩ := h
  rw [Dimension.cube_eq_ball, Metric.mem_ball] at hq
  rw [Dimension.cube_eq_ball]
  intro p hp
  rw [Metric.mem_ball] at hp hqx ⊢
  have h1 := dist_triangle4 p c q x
  rw [dist_comm c q] at h1
  linarith

/-- The `L²` deviation from a constant on a cube, by the variance and the `L¹` deviation. -/
private theorem integral_sq_sub_le {c : Vec d} {k : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube c k))) (r : ℝ) :
    ∫ p in cube c k, (f p - r) ^ 2 ≤
      (∫ p in cube c k, (f p - volumeAverage (cube c k) f) ^ 2) +
        (((3 : ℝ) ^ k) ^ d)⁻¹ * (∫ p in cube c k, |f p - r|) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (cube c k)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top c k).ne
  have hv : (volume (cube c k)).toReal = ((3 : ℝ) ^ k) ^ d := TwoLevel.chain_volume_cube c k
  have hv0 : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := by positivity
  set V := ((3 : ℝ) ^ k) ^ d
  set m := volumeAverage (cube c k) f with hm
  have hfi : Integrable f (volume.restrict (cube c k)) := hf.integrable one_le_two
  have h1 : Integrable (fun p ↦ (f p - m) ^ 2) (volume.restrict (cube c k)) :=
    (hf.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun p ↦ f p - r) (volume.restrict (cube c k)) :=
    hfi.sub (integrable_const _)
  have h3 : ∫ p in cube c k, (f p - r) = V * (m - r) := by
    rw [integral_sub hfi (integrable_const _), setIntegral_const, measureReal_def, hv, hm,
      volumeAverage, hv, smul_eq_mul]
    field_simp
  have h4 : ∫ p in cube c k, (f p - r) ^ 2 =
      (∫ p in cube c k, (f p - m) ^ 2) + V * (m - r) ^ 2 := by
    have e : (fun p ↦ (f p - r) ^ 2) = fun p ↦
        (f p - m) ^ 2 + (2 * (m - r) * (f p - r) + -(m - r) ^ 2) := funext fun p ↦ by ring
    have h6 : Integrable (fun p ↦ 2 * (m - r) * (f p - r) + -(m - r) ^ 2)
        (volume.restrict (cube c k)) := (h2.const_mul _).add (integrable_const _)
    rw [e, integral_add h1 h6, integral_add (h2.const_mul _) (integrable_const _),
      integral_const_mul, h3,
      setIntegral_const, measureReal_def, hv, smul_eq_mul]
    ring
  have h5 : (V * (m - r)) ^ 2 ≤ (∫ p in cube c k, |f p - r|) ^ 2 := by
    rw [← h3, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
  rw [h4]
  refine add_le_add le_rfl ?_
  rw [inv_mul_eq_div, le_div_iff₀ hv0]
  exact (by ring : V * (m - r) ^ 2 * V = (V * (m - r)) ^ 2).trans_le h5

/-- The sum of the squares of the integrals over the cells. -/
private theorem sum_sq_integral_le {x : Vec d} {n i : ℤ} (hn : n ≤ i) (S : Set (Vec d))
    {f : Vec d → ℝ} (hf : IntegrableOn f (cube x i)) (h0 : ∀ p, 0 ≤ f p) :
    ∑ y ∈ meetingCells x n i S, (∫ p in cube (x + latticePt n y) n, f p) ^ 2 ≤
      (∫ p in cube x i, f p) ^ 2 := by
  have hsub : ∀ y ∈ meetingCells x n i S, cube (x + latticePt n y) n ⊆ cube x i :=
    fun y hy ↦ (cube_cellPartition hn x).2.1 y (mem_meetingCells.1 hy).1
  have hI : 0 ≤ ∫ p in cube x i, f p := integral_nonneg h0
  calc ∑ y ∈ meetingCells x n i S, (∫ p in cube (x + latticePt n y) n, f p) ^ 2
      ≤ ∑ y ∈ meetingCells x n i S,
          (∫ p in cube x i, f p) * ∫ p in cube (x + latticePt n y) n, f p :=
        Finset.sum_le_sum fun y hy ↦ by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right
            (setIntegral_mono_set hf (.of_forall h0) (hsub y hy).eventuallyLE)
            (integral_nonneg h0)
    _ = (∫ p in cube x i, f p) *
          ∑ y ∈ meetingCells x n i S, ∫ p in cube (x + latticePt n y) n, f p :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (sum_meetingCells_le_setIntegral hn hsub hf h0) hI

/-- **The interpolation of the `L²` norm** between the energy and the `L¹` norm. -/
private theorem interpolation {x : Vec d} {i : ℤ} {N : ℕ} {u : H1Function (cube x i)}
    {ν σ B ρ s : ℝ} (hν : 0 < ν) (hσ : 0 < σ) (hB : 0 ≤ B)
    (hcell : ∀ z ∈ cellIndex d (i - N) i,
      σ * ∫ p in cube (x + latticePt (i - N) z) (i - N), (u.toFun p -
            volumeAverage (cube (x + latticePt (i - N) z) (i - N)) u.toFun) ^ 2 ≤
        B * (ν * ∫ p in cube (x + latticePt (i - N) z) (i - N), vecNormSq (u.grad p)))
    (hs : (3 : ℝ) ^ (i - N) ≤ s) (hs0 : 0 ≤ s) (hρ : ρ + s ≤ (3 : ℝ) ^ i / 2) (r : ℝ) :
    σ * ∫ p in Metric.ball x ρ, (u.toFun p - r) ^ 2 ≤
      B * (ν * ∫ p in Metric.ball x (ρ + s), vecNormSq (u.grad p)) +
        σ * ((((3 : ℝ) ^ (i - N)) ^ d)⁻¹ * (∫ p in cube x i, |u.toFun p - r|) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = i - N := ⟨_, rfl⟩
  rw [← hm] at hcell hs ⊢
  have hmi : m ≤ i := by lia
  have hsub := (cube_cellPartition hmi x).2.1
  have hball {t : ℝ} (ht : t ≤ (3 : ℝ) ^ i / 2) : Metric.ball x t ⊆ cube x i := by
    rw [Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball ht
  have hsq : IntegrableOn (fun p ↦ (u.toFun p - r) ^ 2) (cube x i) :=
    (u.memL2.sub (memLp_const r)).integrable_sq
  have habs : IntegrableOn (fun p ↦ |u.toFun p - r|) (cube x i) :=
    ((u.memL2.integrable one_le_two).sub (integrable_const r)).abs
  have hgr := TwoLevel.twoCD_integrable_vecNormSq_grad u
  set I := meetingCells x m i (Metric.ball x ρ) with hI
  have h1 := setIntegral_le_sum_meetingCells hmi (hball (by linarith : ρ ≤ (3 : ℝ) ^ i / 2)) hsq
    fun p ↦ sq_nonneg _
  have h2 := sum_meetingCells_le_setIntegral (x := x) hmi (S := Metric.ball x ρ)
    (V := Metric.ball x (ρ + s))
    (fun y hy ↦ cube_subset_ball (mem_meetingCells.1 hy).2 (by linarith))
    (hgr.mono_set (hball hρ)) fun p ↦ vecNormSq_nonneg _
  have h3 := sum_sq_integral_le hmi (Metric.ball x ρ) habs fun p ↦ abs_nonneg _
  rw [← hI] at h1 h2 h3
  calc σ * ∫ p in Metric.ball x ρ, (u.toFun p - r) ^ 2
      ≤ σ * ∑ y ∈ I, ∫ p in cube (x + latticePt m y) m, (u.toFun p - r) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 hσ.le
    _ = ∑ y ∈ I, σ * ∫ p in cube (x + latticePt m y) m, (u.toFun p - r) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ y ∈ I, (B * ν * (∫ p in cube (x + latticePt m y) m, vecNormSq (u.grad p)) +
          σ * (((3 : ℝ) ^ m) ^ d)⁻¹ *
            (∫ p in cube (x + latticePt m y) m, |u.toFun p - r|) ^ 2) := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hy' := (mem_meetingCells.1 hy).1
        have h4 := mul_le_mul_of_nonneg_left (integral_sq_sub_le
          (u.memL2.mono_measure (Measure.restrict_mono (hsub y hy') le_rfl)) r) hσ.le
        have h5 := hcell y hy'
        rw [mul_add] at h4
        rw [mul_assoc B, mul_assoc σ]
        exact h4.trans (add_le_add h5 le_rfl)
    _ = B * ν * (∑ y ∈ I, ∫ p in cube (x + latticePt m y) m, vecNormSq (u.grad p)) +
          σ * (((3 : ℝ) ^ m) ^ d)⁻¹ *
            ∑ y ∈ I, (∫ p in cube (x + latticePt m y) m, |u.toFun p - r|) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ B * ν * (∫ p in Metric.ball x (ρ + s), vecNormSq (u.grad p)) +
          σ * (((3 : ℝ) ^ m) ^ d)⁻¹ * (∫ p in cube x i, |u.toFun p - r|) ^ 2 := by gcongr
    _ = _ := by ring

/-- **The covering by cores** of the `L²` Caccioppoli inequality. -/
private theorem covering {x : Vec d} {i : ℤ} {K : ℕ} {u : H1Function (cube x i)}
    {ν A ρ r : ℝ} (hν : 0 < ν) (hA : 0 ≤ A)
    (hcore : ∀ y : Vec d, cube y (i - K) ⊆ cube x i →
      ν * ∫ p in cube y (i - K - 2), vecNormSq (u.grad p) ≤
        A * ∫ p in cube y (i - K), (u.toFun p - r) ^ 2)
    (hρ : ρ + (3 : ℝ) ^ (i - K) ≤ (3 : ℝ) ^ i / 2) :
    ν * ∫ p in Metric.ball x ρ, vecNormSq (u.grad p) ≤
      3 ^ (d * (K + 2)) * (A * ∫ p in Metric.ball x (ρ + (3 : ℝ) ^ (i - K)),
        (u.toFun p - r) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  have hball {t : ℝ} (ht : t ≤ (3 : ℝ) ^ i / 2) : Metric.ball x t ⊆ cube x i := by
    rw [Dimension.cube_eq_ball]
    exact Metric.ball_subset_ball ht
  have h3k : (0 : ℝ) < (3 : ℝ) ^ (i - K) := zpow_pos three_pos _
  have hsq : IntegrableOn (fun p ↦ (u.toFun p - r) ^ 2) (cube x i) :=
    (u.memL2.sub (memLp_const r)).integrable_sq
  have hcard := card_meetingCells_le x i (K + 2) (Metric.ball x ρ)
  rw [show i - ((K + 2 : ℕ) : ℤ) = i - K - 2 by push_cast; ring] at hcard
  have h1 := setIntegral_le_sum_meetingCells (n := i - K - 2) (by lia)
    (hball (by linarith : ρ ≤ (3 : ℝ) ^ i / 2)) (TwoLevel.twoCD_integrable_vecNormSq_grad u)
    fun p ↦ vecNormSq_nonneg _
  have hle : (3 : ℝ) ^ (i - K - 2) ≤ 3 ^ (i - (K : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by lia)
  set I := meetingCells x (i - K - 2) i (Metric.ball x ρ)
  set J := ∫ p in Metric.ball x (ρ + (3 : ℝ) ^ (i - K)), (u.toFun p - r) ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun p ↦ sq_nonneg _
  calc ν * ∫ p in Metric.ball x ρ, vecNormSq (u.grad p)
      ≤ ν * ∑ y ∈ I, ∫ p in cube (x + latticePt (i - K - 2) y) (i - K - 2), vecNormSq (u.grad p) :=
        mul_le_mul_of_nonneg_left h1 hν.le
    _ = ∑ y ∈ I, ν * ∫ p in cube (x + latticePt (i - K - 2) y) (i - K - 2),
          vecNormSq (u.grad p) := Finset.mul_sum _ _ _
    _ ≤ ∑ _y ∈ I, A * J := Finset.sum_le_sum fun y hy ↦ by
        have h2 : cube (x + latticePt (i - K - 2) y) (i - K) ⊆
            Metric.ball x (ρ + (3 : ℝ) ^ (i - K)) :=
          cube_subset_ball (mem_meetingCells.1 hy).2 (by linarith)
        exact (hcore _ (h2.trans (hball hρ))).trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (hsq.mono_set (hball hρ)) (.of_forall fun p ↦ sq_nonneg _)
            h2.eventuallyLE) hA)
    _ = I.card * (A * J) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

/-- The powers in the first coefficient. -/
private theorem first_coefficient {d K g : ℕ} {i : ℤ} {C₁ C₂ Z : ℝ} (h1 : 0 < C₁) (h2 : 0 < C₂)
    (hZ : 1 ≤ Z) :
    3 ^ (d * (K + 2)) * (C₁ * 3 ^ K * Z ^ 4 * ((3 : ℝ) ^ (-(i - K))) ^ 2) *
      (C₂ * ((3 : ℝ) ^ ((1 / 32 : ℝ) * (K + 2 * g : ℕ)) * Z) ^ 2 *
        ((3 : ℝ) ^ (i - (K + 2 * g : ℕ))) ^ 2) ≤
      3 ^ (2 * d) * C₁ * C₂ * 3 ^ ((2 * d + 3) * K) * Z ^ 6 * ((3 : ℝ) ^ g)⁻¹ ^ 3 := by
  set t := (3 : ℝ) ^ ((1 / 32 : ℝ) * (K + 2 * g : ℕ)) with ht
  have ht2 : t ^ 2 ≤ 3 ^ K * 3 ^ g := by
    rw [ht, ← Real.rpow_mul_natCast (by norm_num), ← pow_add, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have e : (3 : ℝ) ^ (-(i - K)) * (3 : ℝ) ^ (i - (K + 2 * g : ℕ)) = ((3 : ℝ) ^ g)⁻¹ ^ 2 := by
    rw [← zpow_add₀ (by norm_num), inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  calc _ = 3 ^ (d * (K + 2)) * C₁ * C₂ * 3 ^ K * Z ^ 6 * t ^ 2 *
        ((3 : ℝ) ^ (-(i - K)) * (3 : ℝ) ^ (i - (K + 2 * g : ℕ))) ^ 2 := by ring
    _ ≤ 3 ^ (d * (K + 2)) * C₁ * C₂ * 3 ^ K * Z ^ 6 * (3 ^ K * 3 ^ g) *
        (((3 : ℝ) ^ g)⁻¹ ^ 2) ^ 2 := by rw [e]; gcongr
    _ = 3 ^ (2 * d) * C₁ * C₂ * 3 ^ ((d + 2) * K) * Z ^ 6 * ((3 : ℝ) ^ g)⁻¹ ^ 3 := by
        have : (3 : ℝ) ^ g ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ _ := by gcongr <;> first | omega | norm_num

/-- The powers in the second coefficient. -/
private theorem second_coefficient {d K g : ℕ} {i : ℤ} {C₁ Z : ℝ} :
    3 ^ (d * (K + 2)) * (C₁ * 3 ^ K * Z ^ 4 * ((3 : ℝ) ^ (-(i - K))) ^ 2) *
      (((3 : ℝ) ^ (i - (K + 2 * g : ℕ))) ^ d)⁻¹ =
      3 ^ (2 * d) * C₁ * 3 ^ ((2 * d + 3) * K) * Z ^ 4 * ((3 : ℝ) ^ g) ^ (2 * d) *
        (((3 : ℝ) ^ (-i)) ^ 2 * (((3 : ℝ) ^ i) ^ d)⁻¹) := by
  have e1 : (3 : ℝ) ^ (-(i - K)) = 3 ^ (-i) * 3 ^ K := by
    rw [neg_sub, sub_eq_add_neg, add_comm, zpow_add₀ (by norm_num), zpow_natCast]
  have e2 : ((3 : ℝ) ^ (i - (K + 2 * g : ℕ)))⁻¹ = 3 ^ K * (3 ^ g) ^ 2 * ((3 : ℝ) ^ i)⁻¹ := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, inv_div, pow_add, mul_comm 2 g, pow_mul,
      div_eq_mul_inv]
  rw [← inv_pow, e1, e2, ← inv_pow]
  ring

/-- **One step of the iteration.** -/
theorem exists_energy_step (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x i) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (cube x i), IsDivFormWeakSolutionOn a (cube x i) u 0 →
      ∀ (K g : ℕ) (ρ r : ℝ), ρ + 2 * (3 : ℝ) ^ (i - K) ≤ (3 : ℝ) ^ i / 2 →
        ν * ∫ p in Metric.ball x ρ, vecNormSq (u.grad p) ≤
          C * 3 ^ ((2 * d + 3) * K) * Z ^ 6 * ((3 : ℝ) ^ g)⁻¹ ^ 3 *
            (ν * ∫ p in Metric.ball x (ρ + 2 * (3 : ℝ) ^ (i - K)), vecNormSq (u.grad p)) +
          C * 3 ^ ((2 * d + 3) * K) * Z ^ 4 * ((3 : ℝ) ^ g) ^ (2 * d) *
            (σ * (((3 : ℝ) ^ (-i)) ^ 2 * (((3 : ℝ) ^ i) ^ d)⁻¹ *
              (∫ p in cube x i, |u.toFun p - r|) ^ 2)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, hC₁, H₁⟩ := exists_energy_core_le d hd
  obtain ⟨C₂, hC₂, H₂⟩ := exists_oscillation_cell_le d
  refine ⟨3 ^ (2 * d) * C₁ * (C₂ + 1), by positivity,
    fun x i a ha ν hν hs H hH σ Z hσ hZ u hu K g ρ r hρ ↦ ?_⟩
  have hE0 := homogErrorS_nonneg (s := 1 / 32) (by norm_num) 1 x i (fun p ↦ a p - H) σ
  have hZ1 : 1 ≤ Z := by linarith
  have h3k : (0 : ℝ) < (3 : ℝ) ^ (i - K) := zpow_pos three_pos _
  set A := C₁ * 3 ^ K * Z ^ 4 * ((3 : ℝ) ^ (-(i - K))) ^ 2 with hA
  set B := C₂ * ((3 : ℝ) ^ ((1 / 32 : ℝ) * (K + 2 * g : ℕ)) * Z) ^ 2 *
    ((3 : ℝ) ^ (i - (K + 2 * g : ℕ))) ^ 2 with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have s1 := covering (r := r) (ρ := ρ) hν (by positivity : 0 ≤ A * σ) (fun y hy ↦
    (H₁ x i a ha ν hν hs H hH σ Z hσ hZ u hu y K hy r).trans_eq (by rw [hA]; ring)) (by linarith)
  have hle : (3 : ℝ) ^ (i - (K + 2 * g : ℕ)) ≤ 3 ^ (i - (K : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by push_cast; lia)
  have s2 := interpolation (N := K + 2 * g) (ρ := ρ + (3 : ℝ) ^ (i - K)) (s := (3 : ℝ) ^ (i - K))
    hν hσ hB0 (H₂ x i a ha ν hν hs H hH σ Z hσ hZ u hu (K + 2 * g)) hle h3k.le (by linarith) r
  rw [add_assoc, ← two_mul] at s2
  set Φ := ν * ∫ p in Metric.ball x (ρ + 2 * (3 : ℝ) ^ (i - K)), vecNormSq (u.grad p)
  have hΦ : 0 ≤ Φ := mul_nonneg hν.le (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  set J := (∫ p in cube x i, |u.toFun p - r|) ^ 2
  have hJ : 0 ≤ J := sq_nonneg _
  have c1 := first_coefficient (d := d) (K := K) (g := g) (i := i) hC₁ hC₂ hZ1
  have c2 := second_coefficient (d := d) (K := K) (g := g) (i := i) (C₁ := C₁) (Z := Z)
  rw [← hA, ← hB] at c1
  rw [← hA] at c2
  have hD : (0 : ℝ) ≤ 3 ^ (2 * d) * C₁ * 3 ^ ((2 * d + 3) * K) * Z ^ 4 := by positivity
  calc ν * ∫ p in Metric.ball x ρ, vecNormSq (u.grad p)
      ≤ 3 ^ (d * (K + 2)) * A * (σ * ∫ p in Metric.ball x (ρ + (3 : ℝ) ^ (i - K)),
          (u.toFun p - r) ^ 2) := s1.trans_eq (by ring)
    _ ≤ 3 ^ (d * (K + 2)) * A * (B * Φ + σ * ((((3 : ℝ) ^ (i - (K + 2 * g : ℕ))) ^ d)⁻¹ * J)) :=
        mul_le_mul_of_nonneg_left s2 (by positivity)
    _ = 3 ^ (d * (K + 2)) * A * B * Φ +
          3 ^ (d * (K + 2)) * A * (((3 : ℝ) ^ (i - (K + 2 * g : ℕ))) ^ d)⁻¹ * (σ * J) := by ring
    _ ≤ _ := by
        rw [c2]
        refine add_le_add (mul_le_mul_of_nonneg_right (c1.trans ?_) hΦ) ?_
        · gcongr
          linarith
        · have h : (0 : ℝ) ≤ 3 ^ (2 * d) * C₁ * C₂ * 3 ^ ((2 * d + 3) * K) * Z ^ 4 *
            ((3 : ℝ) ^ g) ^ (2 * d) * (((3 : ℝ) ^ (-i)) ^ 2 * (((3 : ℝ) ^ i) ^ d)⁻¹) *
              (σ * J) := by positivity
          linarith

end ScalarMultifractal.Levels.LOne
