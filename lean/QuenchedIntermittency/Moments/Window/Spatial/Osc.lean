module

public import QuenchedIntermittency.Moments.Window.Spatial.OscSq
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Exponents.Conventions.Ratio

/-!
# Proposition 5.4(b), Step 1: the deterministic chain for `r` windows

`sections/03-moments.tex:96`: `M(W_β; u)² ≤ C Z_β² ∑_α (Z_α Z'_α)⁴ M(U_{*,α}; v)²`, from `qiwinB2_osc_sq` and the
ratios `σ̄_{l+j_d+4} ≤ 2 · 3^{γ (j_d+4)} σ̄_l` of the effective diffusivities (`IntermittentField.exconv_ratio`), with
`C` depending only on `d`, `c_*` and `j_d`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace QuenchedIntermittency.Moments

/-- **The oscillation chain** (the first display of Proposition 5.4(b), Step 1), for windows
`W_β = xW_β + □_l ⊆ Q_β = x_β + □_{l+j_d}`, `U_{*,α} = x_α + □_{l+j_d+4} ⊆ □_m`, with `σ̄` the diffusivities of the
model. -/
theorem qiwinB2_osc (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m l : ℤ) (ι : Type) [Fintype ι] (x xW : ι → Vec d),
      (∀ α, cube (x α) (l + jd + 4) ⊆ cube z m) →
      Pairwise (Function.onFun Disjoint fun α ↦ cube (x α) (l + jd + 2)) →
      (∀ α, rotCube 1 (xW α) l ⊆ cube (x α) (l + jd)) → ∀ ν : ℝ, 0 < ν →
      ∀ a a' : CoeffField d, IsUniformlyElliptic (cube z m) a → IsUniformlyElliptic (cube z m) a' →
      (∀ᵐ p ∂volume.restrict (cube z m), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z m), symmPart (a' p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict (cube z m), (∀ α, p ∉ cube (x α) (l + jd)) → a p = a' p) →
      ∀ u v : H1Function (cube z m),
      IsDivFormWeakSolutionOn a (cube z m) u 0 → IsDivFormWeakSolutionOn a' (cube z m) v 0 →
      (∃ w : H10Function (cube z m), w.toH1Function = u - v) →
      ∀ H₁ H₂ H₃ : ι → Mat d, (∀ α, matTranspose (H₁ α) = -H₁ α) → (∀ α, matTranspose (H₂ α) = -H₂ α) →
      (∀ α, matTranspose (H₃ α) = -H₃ α) → ∀ Z₁ Z₂ Z₃ : ι → ℝ,
      (∀ α, 1 + homogErrorS (1 / 32) 1 (xW α) l (fun p ↦ a p - H₁ α) (sigmaBar M l) ≤ Z₁ α) →
      (∀ α, ∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre (x α) (l + jd) k) (l + jd - 2)
        (fun p ↦ a p - H₂ α) (sigmaBar M (l + jd - 2)) ≤ Z₂ α) →
      (∀ α, 1 + homogErrorS (1 / 32) 1 (x α) (l + jd + 4) (fun p ↦ a' p - H₃ α)
        (sigmaBar M (l + jd + 4)) ≤ Z₃ α) →
      ∀ β, cubeOscillation (rotCube 1 (xW β) l) l u.toFun ^ 2 ≤
        C * Z₁ β ^ 2 * ∑ α, (Z₂ α * Z₃ α) ^ 4 *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := qiwinB2_osc_sq d hd
  obtain ⟨γ₀, hγ₀, HR⟩ := exconv_ratio d hd cstar hcstar
  set K : ℝ := 2 * (3 : ℝ) ^ ((d : ℝ) * (jd + 2) + (jd + 4)) with hK
  refine ⟨C₀ * K, min γ₀ 1, by positivity, lt_min hγ₀ one_pos,
    fun γ hγ hle M hM hrot z m l ι _ x xW hU hdisj hWQ ν hν a a' haD ha'D hsa hsa' hag u v hu hv hw H₁ H₂ H₃
    hH₁ hH₂ hH₃ Z₁ Z₂ Z₃ hZ₁ hZ₂ hZ₃ β ↦ ?_⟩
  have hγ1 : γ ≤ 1 := hle.trans (min_le_right _ _)
  have hσ : ∀ k : ℤ, 0 < sigmaBar M k := fun k ↦ (Annealed.sigmaBar M k).2
  have hsq := H z m (l + jd) l ι x xW hU hdisj hWQ ν hν a a' haD ha'D hsa hsa' hag u v hu hv hw H₁ H₂ H₃ hH₁ hH₂ hH₃
    (fun _ ↦ sigmaBar M l) (fun _ ↦ sigmaBar M (l + jd - 2)) (fun _ ↦ sigmaBar M (l + jd + 4)) Z₁ Z₂ Z₃
    (fun _ ↦ hσ _) (fun _ ↦ hσ _) (fun _ ↦ hσ _) hZ₁ hZ₂ hZ₃ β
  have hratio := (HR γ hγ (hle.trans (min_le_left _ _)) M hM hrot (l + jd + 4) l (by omega)).1
  set T : ℝ := (3 : ℝ) ^ (γ * (((l + jd + 4 : ℤ) : ℝ) - l)) with hT
  have hpw : ∀ k : ℤ, ((3 : ℝ) ^ k) ^ d = (3 : ℝ) ^ ((k : ℝ) * d) := fun k ↦ by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hVW : 0 < ((3 : ℝ) ^ l) ^ d := by positivity
  have hVT : 0 < ((3 : ℝ) ^ (l + jd + 2)) ^ d := by positivity
  have key : ((3 : ℝ) ^ (l + jd + 2)) ^ d * (2 * T) ≤
      ((3 : ℝ) ^ l) ^ d * K := by
    rw [hpw, hpw, hT, hK]
    have e1 : (3 : ℝ) ^ (((l + jd + 2 : ℤ) : ℝ) * d) = (3 : ℝ) ^ ((l : ℝ) * d) *
        (3 : ℝ) ^ (((jd : ℝ) + 2) * d) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have e3 : (3 : ℝ) ^ (((jd : ℝ) + 2) * d) * (3 : ℝ) ^ (γ * (((l + jd + 4 : ℤ) : ℝ) - l)) ≤
        (3 : ℝ) ^ (((d : ℝ) * (jd + 2) + (jd + 4))) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      nlinarith only [hγ1, hγ, (by positivity : (0 : ℝ) ≤ jd)]
    calc _ = (3 : ℝ) ^ ((l : ℝ) * d) * 2 * ((3 : ℝ) ^ (((jd : ℝ) + 2) * d) *
          (3 : ℝ) ^ (γ * (((l + jd + 4 : ℤ) : ℝ) - l))) := by rw [e1]; ring
      _ ≤ (3 : ℝ) ^ ((l : ℝ) * d) * 2 * (3 : ℝ) ^ (((d : ℝ) * (jd + 2) + (jd + 4))) := by gcongr
      _ = _ := by ring
  have hoW : 0 ≤ cubeOscillation (rotCube 1 (xW β) l) l u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  set oW := cubeOscillation (rotCube 1 (xW β) l) l u.toFun
  have hσ1 := hσ l
  have hsum : ∑ α, Z₂ α ^ 4 * (Z₃ α ^ 4 * ((3 : ℝ) ^ (l + jd + 2)) ^ d * sigmaBar M (l + jd + 4) *
      cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2) ≤
      (sigmaBar M l * ((3 : ℝ) ^ l) ^ d) * (K * ∑ α, (Z₂ α * Z₃ α) ^ 4 *
        cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    calc Z₂ α ^ 4 * (Z₃ α ^ 4 * ((3 : ℝ) ^ (l + jd + 2)) ^ d * sigmaBar M (l + jd + 4) *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2)
        ≤ Z₂ α ^ 4 * (Z₃ α ^ 4 * ((3 : ℝ) ^ (l + jd + 2)) ^ d * (2 * T * sigmaBar M l) *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2) := by gcongr
      _ = sigmaBar M l * (((3 : ℝ) ^ (l + jd + 2)) ^ d * (2 * T)) * ((Z₂ α * Z₃ α) ^ 4 *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2) := by ring
      _ ≤ sigmaBar M l * (((3 : ℝ) ^ l) ^ d * K) * ((Z₂ α * Z₃ α) ^ 4 *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2) := by gcongr
      _ = _ := by ring
  have hcancel : (sigmaBar M l * ((3 : ℝ) ^ l) ^ d) * oW ^ 2 ≤ (sigmaBar M l * ((3 : ℝ) ^ l) ^ d) *
      (C₀ * Z₁ β ^ 2 * (K * ∑ α, (Z₂ α * Z₃ α) ^ 4 *
        cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2)) := by
    calc (sigmaBar M l * ((3 : ℝ) ^ l) ^ d) * oW ^ 2 = sigmaBar M l * ((3 : ℝ) ^ l) ^ d * oW ^ 2 := rfl
      _ ≤ C₀ * Z₁ β ^ 2 * ∑ α, Z₂ α ^ 4 * (Z₃ α ^ 4 * ((3 : ℝ) ^ (l + jd + 2)) ^ d * sigmaBar M (l + jd + 4) *
          cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2) := hsq
      _ ≤ C₀ * Z₁ β ^ 2 * ((sigmaBar M l * ((3 : ℝ) ^ l) ^ d) * (K * ∑ α, (Z₂ α * Z₃ α) ^ 4 *
        cubeOscillation (rotCube 1 (x α) (l + jd + 4)) (l + jd + 4) v.toFun ^ 2)) := by gcongr
      _ = _ := by ring
  have := le_of_mul_le_mul_left hcancel (by positivity)
  calc oW ^ 2 ≤ _ := this
    _ = _ := by ring

end QuenchedIntermittency.Moments
