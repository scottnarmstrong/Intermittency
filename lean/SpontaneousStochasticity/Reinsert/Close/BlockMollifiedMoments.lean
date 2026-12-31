module

public import SpontaneousStochasticity.Reinsert.Close.JointFields
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.BaseOscillation
import SpontaneousStochasticity.Reinsert.Close.BaseMollifiedMoment
import SpontaneousStochasticity.Reinsert.Close.FirstCommutatorMoment
import SpontaneousStochasticity.Reinsert.Close.FirstForcingProducts
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
public import Homogenization.Ambient.CoefficientFieldHilbert
public import SpontaneousStochasticity.Reinsert.Commutator
import SpontaneousStochasticity.Reinsert.ShellInputs

/-! # Mollified gradients and first-order shell terms on the block -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Radial
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_mollified_shell_gauge_mem {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {J : Ω → ℝ≥0∞} {q C : ℝ} (hq : 0 < q)
    (hJ : AEMeasurable J μ) (hB : (∫⁻ ω, (J ω) ^ q ∂μ) ^ q⁻¹ ≤ ENNReal.ofReal C) :
    MemLp J (ENNReal.ofReal q) μ ∧ eLpNorm J (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C := by
  have hn : eLpNorm J (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
      ENNReal.ofReal_ne_top hJ.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hq.le, enorm_eq_self, one_div] using hB
  exact ⟨memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top), hn⟩

private theorem reinsertion_upper_decay_le_one {h₀ : ℤ} (h₀n : 0 ≤ h₀) :
    (3 : ℝ) ^ (-h₀) ≤ 1 := by
  rw [← zpow_zero (3 : ℝ)]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- For each harmonic block potential the actual mollified gradient
has its order-32 bound. Pairing its oscillation with either derivative
gauge gives an order-ten normalized commutator, and pairing the
mollified gradient with the lower stream gives the leading order-ten
forcing term of sections/05-contraction.tex:329–330. -/
theorem exists_reinsertion_block_mollified_moments (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (sign : Option Bool) (F : ShellGradientL2 P),
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω 0) e F →
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    let K : ShellSequence d → CoeffField d := fun ω => finiteShellIncrement ω m (m + h₀)
    let B : ShellSequence d → CoeffField d := fun ω => finiteShellIncrement ω (m + h₀) (m + h)
    let g := Energy.blockGradientRealization e F
    let V := fun ω => ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (g ω y)
    let R := fun (H : ShellSequence d → CoeffField d) ω => σ⁻¹ •
      ∫ y in Q, radialMollifier ζ m (-y) • HilbertVec.ofVec (matVecMul (H ω y - H ω 0) (g ω y))
    let P₀ := fun ω => matToHilbertOperator d (σ⁻¹ • K ω 0) (V ω)
    (MemLp V 32 P.toMeasure ∧ eLpNorm V 32 P.toMeasure ≤ ENNReal.ofReal C) ∧
    (MemLp (R K) 10 P.toMeasure ∧ eLpNorm (R K) 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ)) ∧
    (MemLp (R B) 10 P.toMeasure ∧ eLpNorm (R B) 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ)) ∧
    (MemLp P₀ 10 P.toMeasure ∧
      eLpNorm P₀ 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ)))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Co, g₁, hCo, hg₁, h32, HO⟩ := exists_reinsertion_base_oscillations d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ := reinsertion_shell_inputs d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cs, hCs, HS⟩ := HS (160 / 11) (by norm_num)
  obtain ⟨Cv, hCv, HV⟩ := exists_reinsertion_base_mollified_moment ζ hζ hζc hζs
  obtain ⟨Cr, hCr, HR⟩ := exists_reinsertion_first_commutator_moment ζ hζ hζc hζs
  let C := 1 + Cv * Co + Cr * Cs * Co + (d : ℝ) * Cs * (Cv * Co)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min g₁ g₂, hC, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h σ e he sign F hF Q K B g V R P₀
  obtain ⟨u, _, hu, hO, hOb⟩ := HO γ (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e 0 he
    sign F hF
  have hg := reinsertion_block_gradient_joint e F
  obtain ⟨hv, hvb⟩ := HV m u g hg hu hO
  have hvb' : eLpNorm V 32 P.toMeasure ≤ ENNReal.ofReal (Cv * Co) := by
    rw [ENNReal.ofReal_mul hCv]
    exact hvb.trans (mul_le_mul_right hOb _)
  obtain ⟨hlm, hlb, hum, hub, hS, hSb⟩ :=
    HS γ c1 (hγ.trans (min_le_right _ _)) hr P hP ν m h₀ hb 0 m le_rfl (by omega)
  obtain ⟨hKL, hKb⟩ := reinsertion_mollified_shell_gauge_mem (by norm_num) hlm hlb
  obtain ⟨hBL, hBb⟩ := reinsertion_mollified_shell_gauge_mem (by norm_num) hum hub
  have hBv : eLpNorm (fun ω => forcingHolderGauge m σ Q (B ω))
      (ENNReal.ofReal (160 / 11)) P.toMeasure ≤ ENNReal.ofReal (Cs * Real.sqrt γ) :=
    hBb.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (mul_nonneg hCs.le (Real.sqrt_nonneg _))
      (reinsertion_upper_decay_le_one (by have := hb.2.2.2.2.1; omega))))
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hRK, hRKb⟩ := HR m σ hσ u g K hg (reinsertion_finite_field_joint m (m + h₀))
    (fun ω => reinsertion_finite_band_contDiff ω m (m + h₀)) hu hO hKL
  obtain ⟨hRB, hRBb⟩ := HR m σ hσ u g B hg (reinsertion_finite_field_joint (m + h₀) (m + h))
    (fun ω => reinsertion_finite_band_contDiff ω (m + h₀) (m + h)) hu hO hBL
  obtain ⟨hP₀, hP₀b⟩ := reinsertion_first_leading_product_moment m σ hσ K
    (fun ω => (reinsertion_finite_band_contDiff ω m (m + h₀)).continuous)
    (reinsertion_finite_field_joint m (m + h₀)) V hv hS
  have hCrC : Cr * Cs * Co ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg hCv hCo.le, mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCs.le)
      (mul_nonneg hCv hCo.le)]
  have hRbound (b : ℝ≥0∞) (hb : b ≤ ENNReal.ofReal (Cs * Real.sqrt γ)) :
      ENNReal.ofReal Cr * b * eLpNorm
          (fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (u ω).toFun) 32 P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt γ) := by
    calc
      _ ≤ ENNReal.ofReal Cr * ENNReal.ofReal (Cs * Real.sqrt γ) * ENNReal.ofReal Co :=
        mul_le_mul' (mul_le_mul_right hb _) hOb
      _ = ENNReal.ofReal (Cr * Cs * Co * Real.sqrt γ) := by
        rw [← ENNReal.ofReal_mul hCr, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCrC (Real.sqrt_nonneg _))
  refine ⟨⟨hv, hvb'.trans (ENNReal.ofReal_le_ofReal ?_)⟩,
    ⟨hRK, hRKb.trans (hRbound _ hKb)⟩,
    ⟨hRB, hRBb.trans (hRbound _ hBv)⟩, hP₀, hP₀b.trans ?_⟩
  · dsimp only [C]
    nlinarith only [mul_nonneg (mul_nonneg hCr hCs.le) hCo.le,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCs.le) (mul_nonneg hCv hCo.le)]
  · calc
      _ ≤ (d : ℝ≥0∞) * ENNReal.ofReal (Cs * Real.sqrt (γ * (h₀ : ℝ))) *
          ENNReal.ofReal (Cv * Co) := mul_le_mul' (mul_le_mul_right hSb _) hvb'
      _ = ENNReal.ofReal ((d : ℝ) * Cs * (Cv * Co) * Real.sqrt (γ * (h₀ : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        dsimp only [C]
        nlinarith only [mul_nonneg hCv hCo.le, mul_nonneg (mul_nonneg hCr hCs.le) hCo.le]

end SpontaneousStochasticity.Reinsert
