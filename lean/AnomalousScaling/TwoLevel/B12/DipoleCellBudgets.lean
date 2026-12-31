module

public import AnomalousScaling.TwoLevel.B12.GridPairing
public import AnomalousScaling.TwoLevel.B12.DipoleDifference
public import AnomalousScaling.TwoLevel.Dipole.Bound
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Deterministic masses for the two lower-band terms

The dipole difference uses the exterior energy estimate and a geometric
sum. The parent dipole uses the weighted cell sum of AZ 09:371.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Real

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Cauchy–Schwarz on the cells, followed by the disjoint partition of the parent. -/
theorem twoLevel_parentGrid_sq_integral_le {m k : ℤ} (hkm : k ≤ m) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (openCubeSet (originCube d m)))) :
    ∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
        (∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), f x) ^ 2 ≤
      ((3 : ℝ) ^ k) ^ d * ∫ x in openCubeSet (originCube d m), f x ^ 2 := by
  let s := (descendantsAtScale (originCube d m) k).image TriadicCube.index
  let cell (z : Fin d → ℤ) := openCubeSet (⟨k, z⟩ : TriadicCube d)
  have he (z : Fin d → ℤ) : volume.real (cell z) = ((3 : ℝ) ^ k) ^ d := by
    rw [measureReal_def, volume_openCubeSet_toReal]
    rfl
  calc
    _ ≤ ∑ z ∈ s, ((3 : ℝ) ^ k) ^ d * ∫ x in cell z, f x ^ 2 := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have h := azDipole_sq_setIntegral_le
        (isBounded_openCubeSet ⟨k, z⟩).measure_lt_top.ne
        (hf.mono_measure (Measure.restrict_mono
          ((twoLevel_parentGrid_partition hkm).2.1 z hz) le_rfl))
      change (∫ x in cell z, f x) ^ 2 ≤ volume.real (cell z) * ∫ x in cell z, f x ^ 2 at h
      rw [he z] at h
      exact h
    _ = _ := by
      rw [← Finset.mul_sum, integral_twoLevel_parentGrid hkm hf.integrable_sq]

private theorem twoLevel_sum_Ioc_zpow_gap_le (c L : ℤ) :
    ∑ k ∈ Finset.Ioc c L, (3 : ℝ) ^ (k - L) ≤ 2 := by
  classical
  let s := Finset.Ioc c L
  let n (k : ℤ) := (L - k).toNat
  have hn (k : ℤ) (hk : k ∈ s) : (n k : ℤ) = L - k :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Ioc.1 hk).2)
  have hinj : Set.InjOn n (s : Set ℤ) := by
    intro k hk l hl hkl
    have hh := congrArg (fun t : ℕ ↦ (t : ℤ)) hkl
    rw [hn k hk, hn l hl] at hh
    omega
  have hpow (k : ℤ) (hk : k ∈ s) : (3 : ℝ) ^ (k - L) = (1 / 3 : ℝ) ^ n k := by
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, inv_pow, ← zpow_natCast, ← zpow_neg, hn k hk, neg_sub]
  have hsum : ∑ k ∈ s, (3 : ℝ) ^ (k - L) = ∑ n' ∈ s.image n, (1 / 3 : ℝ) ^ n' := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl hpow
  rw [hsum]
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).sum_le_tsum
    _ (fun _ _ ↦ by positivity)).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)]
  norm_num

/-- The weighted mass budget for an (L^2) test field with the dipole-difference energy scale. -/
theorem twoLevel_parentGrid_weighted_sq_integral_le [NeZero d] {c L m : ℤ} (hLm : L ≤ m)
    {γ E : ℝ} (hγ : 0 ≤ γ) (hE : 0 ≤ E) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (openCubeSet (originCube d m))))
    (henergy : ∫ x in openCubeSet (originCube d m), f x ^ 2 ≤ E * (3 : ℝ) ^ (-((d : ℤ) * L))) :
    ∑ k ∈ Finset.Ioc c L, ((3 : ℝ) ^ (γ * k)) ^ 2 *
        ∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
          (∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), f x) ^ 2 ≤
      2 * E * ((3 : ℝ) ^ (γ * L)) ^ 2 := by
  let B := E * ((3 : ℝ) ^ (γ * L)) ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hd : (1 : ℤ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  calc
    _ ≤ ∑ k ∈ Finset.Ioc c L, B * (3 : ℝ) ^ (k - L) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkL := (Finset.mem_Ioc.1 hk).2
      have hw : ((3 : ℝ) ^ (γ * k)) ^ 2 ≤ ((3 : ℝ) ^ (γ * L)) ^ 2 := by
        have hkl : (k : ℝ) ≤ L := by exact_mod_cast hkL
        exact pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hkl hγ)) 2
      have he := (twoLevel_parentGrid_sq_integral_le (hkL.trans hLm) hf).trans
        (mul_le_mul_of_nonneg_left henergy (by positivity))
      have hpow : ((3 : ℝ) ^ k) ^ d * (3 : ℝ) ^ (-((d : ℤ) * L)) ≤ (3 : ℝ) ^ (k - L) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have hmul := mul_le_mul_of_nonpos_right hd (sub_nonpos.2 hkL)
        nlinarith only [hmul]
      refine (mul_le_mul hw he (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans ?_
      calc
        _ = B * (((3 : ℝ) ^ k) ^ d * (3 : ℝ) ^ (-((d : ℤ) * L))) := by dsimp only [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hB
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (twoLevel_sum_Ioc_zpow_gap_le c L) hB).trans_eq (by
        dsimp only [B]; ring)

/-- The weighted mass budget for the parent dipole, with the grid restricted to its parent. -/
theorem exists_twoLevel_parentDipole_cellBudget (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L' L m : ℤ}, L' ≤ m - 2 → L' ≤ L → L ≤ m - 1 →
      ∀ {z : Vec d}, ‖z‖ ≤ 2 / 3 * (3 : ℝ) ^ (m - 2) → ∀ {e : Vec d}, vecNormSq e = 1 →
      let U := openCubeSet (originCube d m)
      ∀ (φ : H10Function U),
        (∀ v : H10Function U, ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
          ∫ x in cube z L', 12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot e (x - z) * v x) →
        ∀ {γ : ℝ}, 0 ≤ γ → ∀ c : ℤ,
        ∑ k ∈ Finset.Ioc c L, ((3 : ℝ) ^ (γ * k)) ^ 2 *
            ∑ a ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
              (∫ x in openCubeSet (⟨k, a⟩ : TriadicCube d), vecNorm (φ.toH1Function.grad x)) ^ 2 ≤
          C * ((3 : ℝ) ^ (γ * L)) ^ 2 * (1 + (L - L' : ℝ)) ^ 3 := by
  obtain ⟨C, hC, h⟩ := azDipole_bound d
  refine ⟨C, hC, ?_⟩
  intro L' L m hm hL hLm z hz e he U φ hφ γ hγ c
  have hsum := (h L' m hm z hz e he φ hφ).2.2.2.2 γ hγ L hL hLm
    (Finset.Ioc c L) (fun k hk ↦ (Finset.mem_Ioc.1 hk).2)
    (fun k ↦ (descendantsAtScale (originCube d m) k).image TriadicCube.index)
  have heq (k : ℤ) : (3 : ℝ) ^ (2 * γ * k) = ((3 : ℝ) ^ (γ * k)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
    congr 1
    ring
  simp only [heq] at hsum
  refine le_trans (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hsum
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [Set.inter_eq_left.2
    ((twoLevel_parentGrid_partition ((Finset.mem_Ioc.1 hk).2.trans (by omega))).2.1 a ha)]
  exact le_of_eq (by simp only [Algsuperdiff.Section3.Provider.Diffusivity.Corrector.vecNorm_eq_sqrt_vecNormSq])

end AnomalousScaling.TwoLevel
