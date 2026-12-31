module

public import IntermittentField.Exponents.Joining.Chain.Det
public import IntermittentField.Exponents.Conventions.Ratio
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Defs.ShellBand

/-!
# Joining, Step 1: (e.ex.chain) (08:217–219)

`M(W_w;u) ≤ C Z^5 3^{(d+γ) g/2} M(U_*;v)`, from the squared chain (`exjchain_osc_sq`) and the ratios of the
effective diffusivities `σ̄_{l_*+j_d+4} ≤ 2 · 3^{γ (g + j_d + 4)} σ̄_L` (`exconv_ratio`, e.ex.ratio).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

/-- (e.ex.chain): `L` the scale of the window `W = xW + □_L`, `g ≥ 0`, `l_* = L + g`,
`Q_* = x₀ + □_{l_*+j_d}`, `U_* = x₀ + □_{l_*+j_d+4}`; `σ_l = sigmaBar M l`. -/
theorem exjchain_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (jd : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (D : Set (Vec d)), IsOpenBoundedConvexDomain D → ∀ (xW x₀ : Vec d) (L g : ℤ), 0 ≤ g →
      rotCube 1 xW L ⊆ cube x₀ (L + g + jd) → cube x₀ (L + g + jd + 4) ⊆ D → ∀ ν : ℝ, 0 < ν →
      ∀ a a' : CoeffField d, IsUniformlyElliptic D a → IsUniformlyElliptic D a' →
      (∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, symmPart (a' p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, p ∉ cube x₀ (L + g + jd) → a p = a' p) →
      ∀ u v : H1Function D, IsDivFormWeakSolutionOn a D u 0 → IsDivFormWeakSolutionOn a' D v 0 →
      (∃ w : H10Function D, w.toH1Function = u - v) →
      ∀ H₁ H₂ H₃ : Mat d, matTranspose H₁ = -H₁ → matTranspose H₂ = -H₂ → matTranspose H₃ = -H₃ →
      ∀ Z : ℝ,
      1 + homogErrorS (1 / 32) 1 xW L (fun p ↦ a p - H₁) (sigmaBar M L) ≤ Z →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ (L + g + jd) k) (L + g + jd - 2)
        (fun p ↦ a p - H₂) (sigmaBar M (L + g + jd - 2)) ≤ Z) →
      1 + homogErrorS (1 / 32) 1 x₀ (L + g + jd + 4) (fun p ↦ a' p - H₃)
        (sigmaBar M (L + g + jd + 4)) ≤ Z →
      cubeOscillation (rotCube 1 xW L) L u.toFun ≤
        C * Z ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2) *
          cubeOscillation (rotCube 1 x₀ (L + g + jd + 4)) (L + g + jd + 4) v.toFun := by
  obtain ⟨C₀, hC₀, H⟩ := exjchain_osc_sq d hd
  obtain ⟨γ₀, hγ₀, HR⟩ := exconv_ratio d hd cstar hcstar
  set K : ℝ := 2 * (3 : ℝ) ^ ((d : ℝ) * (jd + 2) + (jd + 4)) with hK
  refine ⟨Real.sqrt (C₀ * K), min γ₀ 1, Real.sqrt_pos.2 (by positivity), lt_min hγ₀ one_pos,
    fun γ hγ hle M hM hrot D hD xW x₀ L g hg hWQ hUD ν hν a a' haD ha'D hsa hsa' hag u v hu hv hw H₁ H₂ H₃
    hH₁ hH₂ hH₃ Z hZ₁ hZ₂ hZ₃ ↦ ?_⟩
  have hγ1 : γ ≤ 1 := hle.trans (min_le_right _ _)
  have hσ : ∀ m : ℤ, 0 < sigmaBar M m := fun m ↦ (Annealed.sigmaBar M m).2
  have hsq := H D hD xW x₀ L (L + g + jd) hWQ hUD ν hν a a' haD ha'D hsa hsa' hag u v hu hv hw
    H₁ H₂ H₃ hH₁ hH₂ hH₃ (sigmaBar M L) (sigmaBar M (L + g + jd - 2)) (sigmaBar M (L + g + jd + 4)) Z
    (hσ _) (hσ _) (hσ _) hZ₁ hZ₂ hZ₃
  have hratio := (HR γ hγ (hle.trans (min_le_left _ _)) M hM hrot (L + g + jd + 4) L (by omega)).1
  set T : ℝ := (3 : ℝ) ^ (γ * (((L + g + jd + 4 : ℤ) : ℝ) - L)) with hT
  have hpw : ∀ m : ℤ, ((3 : ℝ) ^ m) ^ d = (3 : ℝ) ^ ((m : ℝ) * d) := fun m ↦ by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hVW : 0 < ((3 : ℝ) ^ L) ^ d := by positivity
  have hVT : 0 < ((3 : ℝ) ^ (L + g + jd + 2)) ^ d := by positivity
  have key : ((3 : ℝ) ^ (L + g + jd + 2)) ^ d * (2 * T) ≤
      ((3 : ℝ) ^ L) ^ d * (K * (3 : ℝ) ^ (((d : ℝ) + γ) * g)) := by
    rw [hpw, hpw, hT, hK]
    have e1 : (3 : ℝ) ^ (((L + g + jd + 2 : ℤ) : ℝ) * d) = (3 : ℝ) ^ ((L : ℝ) * d) *
        (3 : ℝ) ^ (((g : ℝ) + jd + 2) * d) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have e2 : (3 : ℝ) ^ (((d : ℝ) * (jd + 2) + (jd + 4))) * (3 : ℝ) ^ (((d : ℝ) + γ) * g) =
        (3 : ℝ) ^ (((d : ℝ) * (jd + 2) + (jd + 4)) + ((d : ℝ) + γ) * g) := by
      exact (Real.rpow_add (by norm_num) _ _).symm
    have hg' : (0 : ℝ) ≤ g := by exact_mod_cast hg
    have e3 : (3 : ℝ) ^ (((g : ℝ) + jd + 2) * d) * (3 : ℝ) ^ (γ * (((L + g + jd + 4 : ℤ) : ℝ) - L)) ≤
        (3 : ℝ) ^ (((d : ℝ) * (jd + 2) + (jd + 4)) + ((d : ℝ) + γ) * g) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      nlinarith only [hγ1, hγ, (by positivity : (0 : ℝ) ≤ jd)]
    calc _ = (3 : ℝ) ^ ((L : ℝ) * d) * 2 * ((3 : ℝ) ^ (((g : ℝ) + jd + 2) * d) *
          (3 : ℝ) ^ (γ * (((L + g + jd + 4 : ℤ) : ℝ) - L))) := by rw [e1]; ring
      _ ≤ (3 : ℝ) ^ ((L : ℝ) * d) * 2 * (3 : ℝ) ^ (((d : ℝ) * (jd + 2) + (jd + 4)) +
          ((d : ℝ) + γ) * g) := by gcongr
      _ = _ := by rw [← e2]; ring
  have hZ1 : 1 ≤ Z := by
    have := homogErrorS_nonneg (d := d) (s := 1 / 32) (R := 1) (x := xW) (l := L)
      (a := fun p ↦ a p - H₁) (σ := sigmaBar M L) (by norm_num) ..
    linarith only [this, hZ₁]
  have hoW : 0 ≤ cubeOscillation (rotCube 1 xW L) L u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hoU : 0 ≤ cubeOscillation (rotCube 1 x₀ (L + g + jd + 4)) (L + g + jd + 4) v.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  set oW := cubeOscillation (rotCube 1 xW L) L u.toFun
  set oU := cubeOscillation (rotCube 1 x₀ (L + g + jd + 4)) (L + g + jd + 4) v.toFun
  have hσ1 := hσ L
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hcancel : (sigmaBar M L * ((3 : ℝ) ^ L) ^ d) * oW ^ 2 ≤ (sigmaBar M L * ((3 : ℝ) ^ L) ^ d) *
      (C₀ * K * Z ^ 10 * (3 : ℝ) ^ (((d : ℝ) + γ) * g) * oU ^ 2) := by
    calc (sigmaBar M L * ((3 : ℝ) ^ L) ^ d) * oW ^ 2
        ≤ C₀ * Z ^ 10 * ((3 : ℝ) ^ (L + g + jd + 2)) ^ d * sigmaBar M (L + g + jd + 4) * oU ^ 2 := hsq
      _ ≤ C₀ * Z ^ 10 * ((3 : ℝ) ^ (L + g + jd + 2)) ^ d * (2 * T * sigmaBar M L) * oU ^ 2 := by gcongr
      _ = sigmaBar M L * ((((3 : ℝ) ^ (L + g + jd + 2)) ^ d * (2 * T)) * (C₀ * Z ^ 10 * oU ^ 2)) := by ring
      _ ≤ sigmaBar M L * ((((3 : ℝ) ^ L) ^ d * (K * (3 : ℝ) ^ (((d : ℝ) + γ) * g))) *
          (C₀ * Z ^ 10 * oU ^ 2)) := by gcongr
      _ = _ := by ring
  have hsq2 := le_of_mul_le_mul_left hcancel (by positivity)
  have hZ5 : 0 ≤ Z ^ 5 := by positivity
  rw [← pow_le_pow_iff_left₀ hoW (by positivity) (two_ne_zero)]
  calc oW ^ 2 ≤ _ := hsq2
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
        ← Real.rpow_natCast ((3 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
      push_cast
      rw [show (((d : ℝ) + γ) * g / 2 * 2) = ((d : ℝ) + γ) * g by ring]

end IntermittentField
