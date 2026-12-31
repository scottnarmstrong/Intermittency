module

public import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Common.Sobolev.Basic.Test
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Local summability of distribution increments gives a pathwise distributional limit. -/

public section

open Filter Topology TopologicalSpace Set
open scoped ENNReal Distributions

namespace MatrixChaos.RandDist

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Test (d : ℕ) := TestFunction (⊤ : Opens (Space d)) ℝ ⊤
private abbrev Tests (d : ℕ) := Fin d → Fin d → Test d
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Dist (d : ℕ) := Distribution (⊤ : Opens (Space d)) (Mat d) ⊤

variable {d : ℕ}

private theorem tsupport_single_subset {K : Set (Space d)} {φ : Test d} (hφ : tsupport φ ⊆ K)
    (i j a b : Fin d) : tsupport ((Pi.single i (Pi.single j φ) : Tests d) a b) ⊆ K := by
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      simpa using hφ
    · simp [Pi.single_eq_of_ne hb]
  · simp [Pi.single_eq_of_ne ha]

private theorem edist_entry_le {s : ℝ} {M M' : Dist d} {k : ℕ}
    (i j : Fin d) {φ : Test d} (hφ : tsupport φ ⊆ supportBall d k) :
    edist (M φ i j) (M' φ i j) ≤
      sobolevNormSq s (Pi.single i (Pi.single j φ)) ^ (1 / 2 : ℝ) *
        sobolevNegNorm s (fun Φ =>
          matPairing (testSmul (cutoff d k) Φ) M - matPairing (testSmul (cutoff d k) Φ) M') := by
  let Φ : Tests d := Pi.single i (Pi.single j φ)
  have hΦ := tsupport_single_subset hφ i j
  have h := enorm_le_sobolevNegNorm (s := s)
    (L := fun Ψ => matPairing (testSmul (cutoff d k) Ψ) M -
      matPairing (testSmul (cutoff d k) Ψ) M')
    (fun c Ψ => by simp only [testSmul_smul, matPairing_smul, mul_sub]) Φ
  rw [testSmul_cutoff_eq k Φ hΦ, matPairing_single, matPairing_single] at h
  simpa only [edist_eq_enorm_sub] using h

private theorem iSup_derivative_sq_single (i j : Fin d) (φ : Test d) (m : ℕ) :
    (∑ a, ∑ b, ∑ l ∈ Finset.range (m + 1),
      (⨆ x, ‖iteratedFDeriv ℝ l ((Pi.single i (Pi.single j φ) : Tests d) a b) x‖) ^ 2) =
      ∑ l ∈ Finset.range (m + 1), (⨆ x, ‖iteratedFDeriv ℝ l φ x‖) ^ 2 := by
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

private theorem continuous_of_sobolev_control {s : ℝ} {k : ℕ} (C₀ : ℝ≥0∞) (hC₀ : C₀ ≠ ⊤)
    (A : Test d →ₗ[ℝ] ℝ) (i j : Fin d)
    (hA : ∀ φ : Test d, tsupport φ ⊆ supportBall d k →
      ‖A φ‖ₑ ≤ sobolevNormSq s (Pi.single i (Pi.single j φ)) ^ (1 / 2 : ℝ) * C₀)
    {K : Compacts (Space d)} (hK : (K : Set (Space d)) ⊆ supportBall d k) :
    Continuous (A ∘ TestFunction.ofSupportedIn (n := ⊤) (F := ℝ)
      (Ω := (⊤ : Opens (Space d))) (K := K) (subset_univ _)) := by
  let F := A.comp (TestFunction.ofSupportedInCLM ℝ (n := ⊤) (F := ℝ)
    (Ω := (⊤ : Opens (Space d))) (K := K) (subset_univ _)).toLinearMap
  change Continuous F
  apply (uniformContinuous_of_continuousAt_zero F ?_).continuous
  obtain ⟨m, C, hC⟩ := sobolevNormSq_le_seminorm (d := d) s K.isCompact
  let Q (l : ℕ) := ContDiffMapSupportedIn.seminorm ℝ (Space d) ℝ ⊤ K l
  let J (f : ContDiffMapSupportedIn (Space d) ℝ ⊤ K) : ℝ :=
    max C 0 * ∑ l ∈ Finset.range (m + 1), (Q l f) ^ 2
  have hJ : Continuous J := continuous_const.mul (continuous_finsetSum _ fun l _ =>
    ((ContDiffMapSupportedIn.withSeminorms ℝ (Space d) ℝ ⊤ K).continuous_seminorm l).pow 2)
  have hJ0 : J 0 = 0 := by simp [J]
  have hb (f : ContDiffMapSupportedIn (Space d) ℝ ⊤ K) :
      ‖F f‖ₑ ≤ ENNReal.ofReal (J f) ^ (1 / 2 : ℝ) * C₀ := by
    let φ : Test d := TestFunction.ofSupportedIn (subset_univ _) f
    have hφ : tsupport φ ⊆ K := f.tsupport_subset
    have hSob := hC _ (tsupport_single_subset hφ i j)
    rw [iSup_derivative_sq_single] at hSob
    refine (hA φ (hφ.trans hK)).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.rpow_le_rpow (hSob.trans ?_) (by norm_num)
    apply ENNReal.ofReal_le_ofReal
    change C * _ ≤ max C 0 * _
    calc
      C * ∑ l ∈ Finset.range (m + 1), (⨆ x, ‖iteratedFDeriv ℝ l φ x‖) ^ 2 ≤
          max C 0 * ∑ l ∈ Finset.range (m + 1), (⨆ x, ‖iteratedFDeriv ℝ l φ x‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        refine Finset.sum_le_sum fun l _ => pow_le_pow_left₀ ?_ ?_ 2
        · exact le_ciSup_of_le (f := fun x => ‖iteratedFDeriv ℝ l φ x‖)
            (by
              obtain ⟨B, hB⟩ := f.bounded_iteratedFDeriv (i := l) (by simp)
              exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩)
            (0 : Space d) (norm_nonneg _)
        · exact ciSup_le fun x => f.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
  rw [ContinuousAt, map_zero, tendsto_iff_edist_tendsto_0]
  simp only [edist_zero_right]
  have hW : Tendsto (fun f => ENNReal.ofReal (J f) ^ (1 / 2 : ℝ) * C₀) (𝓝 0) (𝓝 0) := by
    have hh := ((ENNReal.continuous_rpow_const (y := 1 / 2)).comp (ENNReal.continuous_ofReal.comp hJ)).tendsto 0
    simpa [hJ0, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using
      ENNReal.Tendsto.mul_const hh (b := C₀) (Or.inr hC₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun _ => zero_le) hb

/-- If the localized Sobolev increments of a sequence of distributions are summable on
each ball, its test pairings have a common distributional limit. -/
theorem exists_distribution_of_summable {s : ℝ}
    (U : ℕ → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤)
    (h : ∀ k : ℕ, (∑' n : ℕ, sobolevNegNorm s (fun Φ =>
      matPairing (testSmul (cutoff d k) Φ) (U (n + k)) -
        matPairing (testSmul (cutoff d k) Φ) (U (n + k + 1)))) ≠ ⊤) :
    ∃ V : Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤,
      ∀ Φ, Tendsto (fun n => matPairing Φ (U n)) atTop (𝓝 (matPairing Φ V)) := by
  let D (k n : ℕ) : ℝ≥0∞ := sobolevNegNorm s (fun Φ =>
    matPairing (testSmul (cutoff d k) Φ) (U (n + k)) -
      matPairing (testSmul (cutoff d k) Φ) (U (n + k + 1)))
  have hb (k : ℕ) (i j : Fin d) {φ : Test d} (hφ : tsupport φ ⊆ supportBall d k) (n : ℕ) :
      edist (U (n + k) φ i j) (U (n + 1 + k) φ i j) ≤
        sobolevNormSq s (Pi.single i (Pi.single j φ)) ^ (1 / 2 : ℝ) * D k n := by
    rw [show n + 1 + k = n + k + 1 by omega]
    exact edist_entry_le i j hφ
  have ht (φ : Test d) (i j : Fin d) :
      ∃ a : ℝ, Tendsto (fun n => U n φ i j) atTop (𝓝 a) := by
    obtain ⟨k, hk⟩ := subset_supportBall φ.hasCompactSupport
    let b := sobolevNormSq s (Pi.single i (Pi.single j φ)) ^ (1 / 2 : ℝ)
    have hfin : (∑' n : ℕ, b * D k n) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (sobolevNormSq_lt_top _ _).ne) (h k)
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_edist_le_of_tsum_ne_top _ (hb k i j hk) hfin)
    exact ⟨a, (tendsto_add_atTop_iff_nat (f := fun n => U n φ i j) k).mp ha⟩
  choose v hv using ht
  let A (i j : Fin d) : Test d →ₗ[ℝ] ℝ :=
    { toFun := fun φ => v φ i j
      map_add' := fun φ ψ => tendsto_nhds_unique (hv (φ + ψ) i j) (by
        simpa only [map_add, Matrix.add_apply] using (hv φ i j).add (hv ψ i j))
      map_smul' := fun c φ => tendsto_nhds_unique (hv (c • φ) i j) (by
        simpa only [map_smul, Matrix.smul_apply, RingHom.id_apply] using (hv φ i j).const_smul c) }
  have hA (i j : Fin d) : Continuous (A i j) := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hK
    obtain ⟨k, hk⟩ := subset_supportBall K.isCompact
    let B := A i j -
      (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i ∘L (U k)).toLinearMap
    have hB (φ : Test d) (hφ : tsupport φ ⊆ supportBall d k) :
        ‖B φ‖ₑ ≤ sobolevNormSq s (Pi.single i (Pi.single j φ)) ^ (1 / 2 : ℝ) * ∑' n, D k n := by
      have hh := edist_le_tsum_of_edist_le_of_tendsto₀ _ (hb k i j hφ)
        ((tendsto_add_atTop_iff_nat (f := fun n => U n φ i j) k).mpr (hv φ i j))
      rw [ENNReal.tsum_mul_left] at hh
      change ‖v φ i j - U k φ i j‖ₑ ≤ _
      simpa only [Nat.zero_add, edist_comm, edist_eq_enorm_sub] using hh
    have hcB := continuous_of_sobolev_control (∑' n, D k n) (h k) B i j hB hk
    have hcU := ((U k).continuous.comp (TestFunction.continuous_ofSupportedIn hK))
    have hc := hcB.add ((continuous_apply j).comp ((continuous_apply i).comp hcU))
    exact hc.congr fun f => sub_add_cancel _ _
  let V : Dist d := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    ⟨A i j, hA i j⟩
  refine ⟨V, fun Φ => ?_⟩
  unfold matPairing
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hv (Φ i j) i j

end MatrixChaos.RandDist
