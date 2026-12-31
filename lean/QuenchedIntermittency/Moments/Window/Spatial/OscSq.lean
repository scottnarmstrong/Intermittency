module

public import QuenchedIntermittency.Moments.Annuli.Main
public import IntermittentField.Exponents.Projections.Coefficients
public import IntermittentField.Exponents.Replacement.Setup
import IntermittentField.Exponents.Joining.Chain.Det
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Model.Core.Facts

/-!
# Proposition 5.4(b), Step 1: the deterministic chain for `r` windows, squared form

`sections/03-moments.tex:96`. For `u`, `v` solving the equations of `a`, `a'` in `V = z + □_m` with `u - v ∈ H¹₀(V)`,
`a = a'` off the cubes `Q_α = x_α + □_i` and windows `W_β = xW_β + □_L ⊆ Q_β`: (11.12) on `W_β`
(`IntermittentField.exproj_osc`), Lemma 5.2 (`qiann_energy_annuli`) and (11.13) on each `U_{*,α} = x_α + □_{i+4}`
(`IntermittentField.exproj_cacc`) give `σ₁ |W| M(W_β;u)² ≤ C Z₁² ∑_α Z₂α⁴ Z₃α⁴ |x_α + □_{i+2}| σ₃ M(U_{*,α};v)²`
for variables `Z₁ β`, `Z₂ α`, `Z₃ α` bounding the three kinds of errors.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)

namespace QuenchedIntermittency.Moments

variable {d : ℕ}

/-- The squared deterministic chain for `r` windows (`ι` indexes both the windows and the cubes `Q_α`, `W_β ⊆ Q_β`). -/
theorem qiwinB2_osc_sq (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m i L : ℤ) (ι : Type) [Fintype ι] (x xW : ι → Vec d),
      (∀ α, cube (x α) (i + 4) ⊆ cube z m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (i + 2)) →
      (∀ α, rotCube 1 (xW α) L ⊆ cube (x α) i) → ∀ ν : ℝ, 0 < ν →
      ∀ a a' : CoeffField d, IsUniformlyElliptic (cube z m) a → IsUniformlyElliptic (cube z m) a' →
      (∀ᵐ p ∂volume.restrict (cube z m), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z m), symmPart (a' p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z m), (∀ α, p ∉ cube (x α) i) → a p = a' p) →
      ∀ u v : H1Function (cube z m),
      IsDivFormWeakSolutionOn a (cube z m) u 0 → IsDivFormWeakSolutionOn a' (cube z m) v 0 →
      (∃ w : H10Function (cube z m), w.toH1Function = u - v) →
      ∀ H₁ H₂ H₃ : ι → Mat d, (∀ α, matTranspose (H₁ α) = -H₁ α) → (∀ α, matTranspose (H₂ α) = -H₂ α) →
      (∀ α, matTranspose (H₃ α) = -H₃ α) → ∀ σ₁ σ₂ σ₃ Z₁ Z₂ Z₃ : ι → ℝ,
      (∀ α, 0 < σ₁ α) → (∀ α, 0 < σ₂ α) → (∀ α, 0 < σ₃ α) →
      (∀ α, 1 + homogErrorS (1 / 32) 1 (xW α) L (fun p ↦ a p - H₁ α) (σ₁ α) ≤ Z₁ α) →
      (∀ α, ∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre (x α) i k) (i - 2)
        (fun p ↦ a p - H₂ α) (σ₂ α) ≤ Z₂ α) →
      (∀ α, 1 + homogErrorS (1 / 32) 1 (x α) (i + 4) (fun p ↦ a' p - H₃ α) (σ₃ α) ≤ Z₃ α) →
      ∀ β, σ₁ β * ((3 : ℝ) ^ L) ^ d * cubeOscillation (rotCube 1 (xW β) L) L u.toFun ^ 2 ≤
        C * Z₁ β ^ 2 * ∑ α, Z₂ α ^ 4 * (Z₃ α ^ 4 * ((3 : ℝ) ^ (i + 2)) ^ d * σ₃ α *
          cubeOscillation (rotCube 1 (x α) (i + 4)) (i + 4) v.toFun ^ 2) := by
  obtain ⟨C₁, hC₁, H1⟩ := exproj_osc (d := d)
  obtain ⟨C₂, hC₂, H2⟩ := qiann_energy_annuli.{0} d hd
  obtain ⟨C₃, hC₃, H3⟩ := exproj_cacc (d := d)
  refine ⟨C₁ * C₂ * C₃, by positivity, fun z m i L ι _ x xW hU hdisj hWQ ν hν a a' haD ha'D hsa hsa' hag u v hu hv
    hw H₁ H₂ H₃ hH₁ hH₂ hH₃ σ₁ σ₂ σ₃ Z₁ Z₂ Z₃ hσ₁ hσ₂ hσ₃ hZ₁ hZ₂ hZ₃ β ↦ ?_⟩
  have hcubeD : ∀ α l, l ≤ i + 4 → cube (x α) l ⊆ cube z m := fun α l hl ↦
    (AnomalousScaling.TwoLevel.chainA_cube_subset (x α) hl).trans (hU α)
  have hWD : rotCube (1 : Mat d) (xW β) L ⊆ cube z m := (hWQ β).trans (hcubeD β i (by omega))
  have hWopen : IsOpen (rotCube (1 : Mat d) (xW β) L) := (rotCube_isDomain (one_mem _) (xW β) L).1
  have hint : ∀ h : H1Function (cube z m), IntegrableOn (fun x ↦ ν * vecNormSq (h.grad x)) (cube z m) :=
    fun h ↦ (exrepl_integrable_dot h.grad_memVectorL2 h.grad_memVectorL2).const_mul ν
  have hnn : ∀ h : H1Function (cube z m), ∀ x, 0 ≤ ν * vecNormSq (h.grad x) := fun h x ↦
    mul_nonneg hν.le (vecNormSq_nonneg _)
  have hvol : ∀ (y : Vec d) (l : ℤ), (volume (rotCube (1 : Mat d) y l)).toReal = ((3 : ℝ) ^ l) ^ d :=
    fun y l ↦ by rw [compare_rotCube_one]; exact TwoLevel.chain_volume_cube y l
  have hVW : 0 < ((3 : ℝ) ^ L) ^ d := by positivity
  -- (11.12) on `W_β`
  have hA := H1 (xW β) L a (compare_isUniformlyElliptic_mono haD hWD) ν hν
    (ae_restrict_of_ae_restrict_of_subset hWD hsa) (H₁ β) (hH₁ β) (σ₁ β) (Z₁ β) (hσ₁ β) (hZ₁ β)
    (u.restrict hWopen hWD) (isDivFormWeakSolutionOn_restrict hWopen hWD hu)
  have hIW := IntermittentField.exjchain_avg (hvol (xW β) L) hVW (ν := ν) fun p ↦ vecNormSq (u.grad p)
  -- Lemma 5.2
  have hC := H2 z m i ι x (fun α ↦ (hcubeD α (i + 2) (by omega))) hdisj ν hν a a' haD hsa
    (by filter_upwards [hag] with p hp using hp) u v hu hv hw H₂ hH₂ σ₂ Z₂ hσ₂
    (fun α k hk ↦ hZ₂ α k hk)
  obtain ⟨-, -, hCe⟩ := hC
  have hnn2 : 0 ≤ ∫ p in cube z m \ ⋃ α, cube (x α) (i + 2), ν * vecNormSq ((u - v).grad p) :=
    setIntegral_nonneg ((measurableSet_cube _ _).diff (MeasurableSet.iUnion fun α ↦ measurableSet_cube _ _))
      fun p _ ↦ hnn (u - v) p
  have hB : ∫ p in rotCube (1 : Mat d) (xW β) L, ν * vecNormSq (u.grad p) ≤
      ∑ α, ∫ p in cube (x α) i, ν * vecNormSq (u.grad p) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun α ↦ ∫ p in cube (x α) i, ν * vecNormSq (u.grad p))
      (fun α _ ↦ setIntegral_nonneg (measurableSet_cube _ _) fun p _ ↦ hnn u p) (Finset.mem_univ β))
    exact setIntegral_mono_set ((hint u).mono_set (hcubeD β i (by omega))) (Filter.Eventually.of_forall (hnn u))
      (Filter.Eventually.of_forall (hWQ β))
  -- (11.13) on `U_{*,α}`
  have hD : ∀ α, ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p) ≤
      ((3 : ℝ) ^ (i + 2)) ^ d * (C₃ * Z₃ α ^ 4 * σ₃ α *
        cubeOscillation (rotCube 1 (x α) (i + 4)) (i + 4) v.toFun ^ 2) := by
    intro α
    have hUopen : IsOpen (rotCube (1 : Mat d) (x α) (i + 4)) := (rotCube_isDomain (one_mem _) (x α) _).1
    have hUD' : rotCube (1 : Mat d) (x α) (i + 4) ⊆ cube z m := by
      rw [compare_rotCube_one]; exact hU α
    have hi2 : i + 4 - 2 = i + 2 := by ring
    have hTe : rotCube (1 : Mat d) (x α) (i + 4 - 2) = cube (x α) (i + 2) := by
      rw [compare_rotCube_one, hi2]
    have hTD : rotCube (1 : Mat d) (x α) (i + 4 - 2) ⊆ cube z m := by rw [hTe]; exact hcubeD α _ (by omega)
    have hE := H3 (x α) (i + 4) a' (compare_isUniformlyElliptic_mono ha'D hUD') ν hν
      (ae_restrict_of_ae_restrict_of_subset hUD' hsa') (H₃ α) (hH₃ α) (σ₃ α) (Z₃ α) (hσ₃ α) (hZ₃ α)
      (v.restrict hUopen hUD') (isDivFormWeakSolutionOn_restrict hUopen hUD' hv) (x α)
      (by rw [sub_self, norm_zero]; positivity)
    change _ ≤ C₃ * Z₃ α ^ 4 * σ₃ α * cubeOscillation (rotCube 1 (x α) (i + 4)) (i + 4) v.toFun ^ 2 at hE
    have hIT := IntermittentField.exjchain_avg (U := rotCube (1 : Mat d) (x α) (i + 4 - 2))
      (by rw [hvol, hi2]) (by positivity : 0 < ((3 : ℝ) ^ (i + 2)) ^ d) (ν := ν)
      fun p ↦ vecNormSq (v.grad p)
    refine le_trans (setIntegral_mono_set ((hint v).mono_set hTD) (Filter.Eventually.of_forall (hnn v))
      (Filter.Eventually.of_forall (by rw [hTe]; exact exreplAnnulus_subset (x α) i))) ?_
    rw [← hIT, hi2]
    rw [hi2] at hE
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hZ₁0 : 0 ≤ Z₁ β ^ 2 := by positivity
  change σ₁ β * cubeOscillation (rotCube 1 (xW β) L) L u.toFun ^ 2 ≤ _ at hA
  calc σ₁ β * ((3 : ℝ) ^ L) ^ d * cubeOscillation (rotCube 1 (xW β) L) L u.toFun ^ 2
      = ((3 : ℝ) ^ L) ^ d * (σ₁ β * cubeOscillation (rotCube 1 (xW β) L) L u.toFun ^ 2) := by ring
    _ ≤ ((3 : ℝ) ^ L) ^ d * (C₁ * Z₁ β ^ 2 * (ν * volumeAverage (rotCube (1 : Mat d) (xW β) L)
          fun p ↦ vecNormSq (u.grad p))) := mul_le_mul_of_nonneg_left hA hVW.le
    _ = C₁ * Z₁ β ^ 2 * ∫ p in rotCube (1 : Mat d) (xW β) L, ν * vecNormSq (u.grad p) := by
          rw [← hIW]; ring
    _ ≤ C₁ * Z₁ β ^ 2 * (C₂ * ∑ α, Z₂ α ^ 4 * ∫ p in exreplAnnulus (x α) i, ν * vecNormSq (v.grad p)) :=
          mul_le_mul_of_nonneg_left ((hB.trans (le_add_of_nonneg_right hnn2)).trans hCe) (by positivity)
    _ ≤ C₁ * Z₁ β ^ 2 * (C₂ * ∑ α, Z₂ α ^ 4 * (((3 : ℝ) ^ (i + 2)) ^ d * (C₃ * Z₃ α ^ 4 * σ₃ α *
          cubeOscillation (rotCube 1 (x α) (i + 4)) (i + 4) v.toFun ^ 2))) := by
          gcongr with α _
          exact hD α
    _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring

end QuenchedIntermittency.Moments
