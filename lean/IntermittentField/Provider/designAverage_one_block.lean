module

public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform
public import IntermittentField.Frozen.Defs.designAverage
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.generator
import IntermittentField.Frozen.designAverage_eq_integral_designLaw
import IntermittentField.Propagation.Step.Main
import IntermittentField.Propagation.OneBlock.Norm
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.molecularRatio

/-! Proof of `IntermittentField.designAverage_one_block` (Theorem 4.4(1), `e.oneblock`):
`‖f‖_* ≤ 16 M₀⁴ max_l sup |D^l f|` (`04:143`–`04:145`) and `pgstep_one_step` at `N = 1`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

open IntermittentField

variable {d : ℕ}

theorem designAverage_one_block (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.IsUniform → D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * blockLength κ γ ≤ m →
    ∀ (hDm : D.ambient + 2 ≤ m) (hDL : D.ambient + 2 ≤ m - blockLength κ γ)
      (hL : ∀ j, D.slot j + 2 ≤ m - blockLength κ γ)
      (hL' : ∀ j, D.slot j + 2 ≤ m - blockLength κ γ - j₀ * blockLength κ γ),
    ∀ (f Lf : (Fin r → Mat d) →ᵇ ℝ) (M₀ Bf : ℝ), ContDiff ℝ 4 ⇑f → 1 ≤ M₀ →
      (∀ U, M₀ < Real.sqrt (∑ j, matInner (U j) (U j)) → f U = 0) →
      (∀ l : ℕ, l ≤ 4 → ∀ U (v : Fin l → Fin r → Mat d), |iteratedFDeriv ℝ l (⇑f) U v| ≤
        Bf * ∏ i, Real.sqrt (∑ j, matInner (v i j) (v i j))) →
      ⇑Lf = generator ⇑f →
      ENNReal.ofReal |designAverage M D m hDm f - designAverage M D (m - blockLength κ γ) hDL f -
          Real.log (profile M.nu γ cstar m / profile M.nu γ cstar (m - blockLength κ γ)) *
            designAverage M D (m - blockLength κ γ) hDL Lf| ≤
        ENNReal.ofReal (C * K * M₀ ^ 4 * Bf * γ) *
          ∑ j, (structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j) +
            structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)) := by
  obtain ⟨Hstar, hH, J₁, hcore⟩ := pgstep_one_step d hd cstar hcstar κ hκ
  refine ⟨Hstar, hH, J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := hcore J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨16 * |C|, γ₀, hγ₀, fun R hR γ hγ hγle hHR M hM hRot nflat hflat m hm e' he' r D K _ hK hnf
    hamb hDm hDL hL hL' f Lf M₀ Bf hf hM₀ hsupp hBf hLf ↦ ?_⟩
  obtain ⟨hB0, hn⟩ := pgone_norm_le hf hM₀ hsupp hBf
  have hne : pgsemiNorm (fun W : Fin 1 → Fin r → Mat d ↦ f (W 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  have hnr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal (by positivity)] at hnr
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have key := (H R hR γ hγ hγle hHR M hM hRot nflat hflat m hm e' he' r D K hK hnf hamb hDm hDL hL hL').1
    f hf hne
  have e1 : ∀ s (hs : D.ambient + 2 ≤ s), designAverage M D s hs f = ∫ U, f U ∂designLaw M D s hs :=
    fun s hs ↦ (designAverage_eq_integral_designLaw M D s hs f).2
  have e2 : designAverage M D (m - blockLength κ γ) hDL Lf =
      ∫ U, generator ⇑f U ∂designLaw M D (m - blockLength κ γ) hDL := by
    rw [(designAverage_eq_integral_designLaw M D _ hDL Lf).2, ← hLf]
  rw [e1, e1, e2]
  refine key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hγ0 : 0 ≤ γ := hγ.le
  calc C * K * (pgsemiNorm fun W : Fin 1 → Fin r → Mat d ↦ f (W 0)).toReal * γ
      ≤ |C| * K * (16 * M₀ ^ 4 * Bf) * γ := by
        gcongr
        exact le_abs_self C
    _ = 16 * |C| * K * M₀ ^ 4 * Bf * γ := by ring

end

end IntermittentField.Provider
