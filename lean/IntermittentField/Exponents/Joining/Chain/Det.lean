module

public import IntermittentField.Exponents.Projections.Coefficients
public import IntermittentField.Exponents.Replacement.Bilinear.Final
public import IntermittentField.Exponents.Replacement.Setup
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# Joining, Step 1: the deterministic chain (e.ex.chain), squared form (08:211–217)

For `u` solving the equation of `a` and `v` the equation of `a'` in `D`, with `u - v ∈ H^1_0(D)` and `a = a'` outside
`Q_* = x₀ + □_{i₀}`, the oscillation of `u` on a window `W = xW + □_L ⊆ Q_*` is bounded by that of `v` on
`U_* = x₀ + □_{i₀+4}`:
`σ₁ |W| M(W;u)² ≤ C Z^{10} |x₀ + □_{i₀+2}| σ₃ M(U_*;v)²`
(Lemma 8.2(b) on `W`, Lemma 8.3, Lemma 8.2(b) on `U_*`), where `Z` bounds the three error variables.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)

namespace IntermittentField

variable {d : ℕ}

theorem exjchain_avg {U : Set (Vec d)} {V ν : ℝ} (hV : (volume U).toReal = V) (hVp : 0 < V)
    (f : Vec d → ℝ) : V * (ν * volumeAverage U f) = ∫ x in U, ν * f x := by
  rw [volumeAverage, hV, integral_const_mul]
  field_simp

theorem exjchain_osc_sq (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Vec d)), IsOpenBoundedConvexDomain D → ∀ (xW x₀ : Vec d) (L i₀ : ℤ),
      rotCube 1 xW L ⊆ cube x₀ i₀ → cube x₀ (i₀ + 4) ⊆ D → ∀ ν : ℝ, 0 < ν →
      ∀ a a' : CoeffField d, IsUniformlyElliptic D a → IsUniformlyElliptic D a' →
      (∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, symmPart (a' p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, p ∉ cube x₀ i₀ → a p = a' p) →
      ∀ u v : H1Function D, IsDivFormWeakSolutionOn a D u 0 → IsDivFormWeakSolutionOn a' D v 0 →
      (∃ w : H10Function D, w.toH1Function = u - v) →
      ∀ H₁ H₂ H₃ : Mat d, matTranspose H₁ = -H₁ → matTranspose H₂ = -H₂ → matTranspose H₃ = -H₃ →
      ∀ σ₁ σ₂ σ₃ Z : ℝ, 0 < σ₁ → 0 < σ₂ → 0 < σ₃ →
      1 + homogErrorS (1 / 32) 1 xW L (fun p ↦ a p - H₁) σ₁ ≤ Z →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ i₀ k) (i₀ - 2)
        (fun p ↦ a p - H₂) σ₂ ≤ Z) →
      1 + homogErrorS (1 / 32) 1 x₀ (i₀ + 4) (fun p ↦ a' p - H₃) σ₃ ≤ Z →
      σ₁ * ((3 : ℝ) ^ L) ^ d * cubeOscillation (rotCube 1 xW L) L u.toFun ^ 2 ≤
        C * Z ^ 10 * ((3 : ℝ) ^ (i₀ + 2)) ^ d * σ₃ *
          cubeOscillation (rotCube 1 x₀ (i₀ + 4)) (i₀ + 4) v.toFun ^ 2 := by
  obtain ⟨C₁, hC₁, H1⟩ := exproj_osc (d := d)
  obtain ⟨C₂, hC₂, H2⟩ := exrepl_energy d hd
  obtain ⟨C₃, hC₃, H3⟩ := exproj_cacc (d := d)
  refine ⟨C₁ * C₂ * C₃, by positivity, fun D hD xW x₀ L i₀ hWQ hUD ν hν a a' haD ha'D hsa hsa' hag u v hu hv
    hw H₁ H₂ H₃ hH₁ hH₂ hH₃ σ₁ σ₂ σ₃ Z hσ₁ hσ₂ hσ₃ hZ₁ hZ₂ hZ₃ ↦ ?_⟩
  have hcubeD : ∀ l, l ≤ i₀ + 4 → cube x₀ l ⊆ D := fun l hl ↦ (AnomalousScaling.TwoLevel.chainA_cube_subset x₀ hl).trans hUD
  have hWD : rotCube (1 : Mat d) xW L ⊆ D := hWQ.trans (hcubeD _ (by omega))
  have hWopen : IsOpen (rotCube (1 : Mat d) xW L) := (rotCube_isDomain (one_mem _) xW L).1
  have hint : ∀ h : H1Function D, IntegrableOn (fun x ↦ ν * vecNormSq (h.grad x)) D := fun h ↦
    (exrepl_integrable_dot h.grad_memVectorL2 h.grad_memVectorL2).const_mul ν
  have hnn : ∀ h : H1Function D, ∀ x, 0 ≤ ν * vecNormSq (h.grad x) := fun h x ↦
    mul_nonneg hν.le (vecNormSq_nonneg _)
  have hvol : ∀ (x : Vec d) (l : ℤ), (volume (rotCube (1 : Mat d) x l)).toReal = ((3 : ℝ) ^ l) ^ d :=
    fun x l ↦ by rw [compare_rotCube_one]; exact TwoLevel.chain_volume_cube x l
  have hTe : rotCube (1 : Mat d) x₀ (i₀ + 4 - 2) = cube x₀ (i₀ + 2) := by
    rw [compare_rotCube_one]; congr 1; ring
  have hTD : rotCube (1 : Mat d) x₀ (i₀ + 4 - 2) ⊆ D := by rw [hTe]; exact hcubeD _ (by omega)
  have hVW : 0 < ((3 : ℝ) ^ L) ^ d := by positivity
  have hVT : 0 < ((3 : ℝ) ^ (i₀ + 2)) ^ d := by positivity
  -- Lemma 8.2(b) on `W`
  have hA := H1 xW L a (compare_isUniformlyElliptic_mono haD hWD) ν hν
    (ae_restrict_of_ae_restrict_of_subset hWD hsa) H₁ hH₁ σ₁ Z hσ₁ hZ₁ (u.restrict hWopen hWD)
    (isDivFormWeakSolutionOn_restrict hWopen hWD hu)
  have hIW := exjchain_avg (hvol xW L) hVW (ν := ν) fun p ↦ vecNormSq (u.grad p)
  -- Lemma 8.3
  have hC := H2 D hD x₀ i₀ (fun y hy ↦ hcubeD (i₀ + 2) (by omega) hy) ν hν a a' haD hsa hag u v hu hv hw
    H₂ hH₂ σ₂ Z hσ₂ hZ₂
  -- Lemma 8.2(b) on `U_*`
  have hUopen : IsOpen (rotCube (1 : Mat d) x₀ (i₀ + 4)) := (rotCube_isDomain (one_mem _) x₀ _).1
  have hUD' : rotCube (1 : Mat d) x₀ (i₀ + 4) ⊆ D := by rw [compare_rotCube_one]; exact hUD
  have hE := H3 x₀ (i₀ + 4) a' (compare_isUniformlyElliptic_mono ha'D hUD') ν hν
    (ae_restrict_of_ae_restrict_of_subset hUD' hsa') H₃ hH₃ σ₃ Z hσ₃ hZ₃ (v.restrict hUopen hUD')
    (isDivFormWeakSolutionOn_restrict hUopen hUD' hv) x₀
    (by rw [sub_self, norm_zero]; positivity)
  have hIT := exjchain_avg (U := rotCube (1 : Mat d) x₀ (i₀ + 4 - 2)) (by rw [hvol, show i₀ + 4 - 2 = i₀ + 2 by ring]) hVT (ν := ν)
    fun p ↦ vecNormSq (v.grad p)
  have hB : ∫ x in rotCube (1 : Mat d) xW L, ν * vecNormSq (u.grad x) ≤
      ∫ x in cube x₀ i₀, ν * vecNormSq (u.grad x) :=
    setIntegral_mono_set ((hint u).mono_set (hcubeD i₀ (by omega))) (Filter.Eventually.of_forall (hnn u))
      (Filter.Eventually.of_forall hWQ)
  have hD' : ∫ x in exreplAnnulus x₀ i₀, ν * vecNormSq (v.grad x) ≤
      ∫ x in rotCube (1 : Mat d) x₀ (i₀ + 4 - 2), ν * vecNormSq (v.grad x) :=
    setIntegral_mono_set ((hint v).mono_set hTD) (Filter.Eventually.of_forall (hnn v))
      (Filter.Eventually.of_forall (by rw [hTe]; exact exreplAnnulus_subset x₀ i₀))
  have hZ0 : 0 ≤ Z ^ 2 := by positivity
  have hZ4 : 0 ≤ Z ^ 4 := by positivity
  change σ₁ * cubeOscillation (rotCube 1 xW L) L u.toFun ^ 2 ≤ _ at hA
  change _ ≤ C₃ * Z ^ 4 * σ₃ * cubeOscillation (rotCube 1 x₀ (i₀ + 4)) (i₀ + 4) v.toFun ^ 2 at hE
  calc σ₁ * ((3 : ℝ) ^ L) ^ d * cubeOscillation (rotCube 1 xW L) L u.toFun ^ 2
      = ((3 : ℝ) ^ L) ^ d * (σ₁ * cubeOscillation (rotCube 1 xW L) L u.toFun ^ 2) := by ring
    _ ≤ ((3 : ℝ) ^ L) ^ d * (C₁ * Z ^ 2 * (ν * volumeAverage (rotCube (1 : Mat d) xW L)
          fun p ↦ vecNormSq (u.grad p))) := mul_le_mul_of_nonneg_left hA hVW.le
    _ = C₁ * Z ^ 2 * ∫ x in rotCube (1 : Mat d) xW L, ν * vecNormSq (u.grad x) := by
          rw [← hIW]; ring
    _ ≤ C₁ * Z ^ 2 * (C₂ * Z ^ 4 * ∫ x in exreplAnnulus x₀ i₀, ν * vecNormSq (v.grad x)) :=
          mul_le_mul_of_nonneg_left (hB.trans hC) (by positivity)
    _ ≤ C₁ * Z ^ 2 * (C₂ * Z ^ 4 * (((3 : ℝ) ^ (i₀ + 2)) ^ d * (ν * volumeAverage
          (rotCube (1 : Mat d) x₀ (i₀ + 4 - 2)) fun p ↦ vecNormSq (v.grad p)))) := by
          rw [hIT]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD' (by positivity)) (by positivity)
    _ ≤ C₁ * Z ^ 2 * (C₂ * Z ^ 4 * (((3 : ℝ) ^ (i₀ + 2)) ^ d * (C₃ * Z ^ 4 * σ₃ *
          cubeOscillation (rotCube 1 x₀ (i₀ + 4)) (i₀ + 4) v.toFun ^ 2))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hE hVT.le) (by positivity)) (by positivity)
    _ = _ := by ring

end IntermittentField
