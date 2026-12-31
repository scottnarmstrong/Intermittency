module

public import SpontaneousStochasticity.Reinsert.Close.FirstOrder
public import SpontaneousStochasticity.Reinsert.Close.SignedShellMoments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The probability bound for the localized reinsertion load factor -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Blocks Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open scoped ENNReal

private theorem reinsertion_load_factor_product {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ≥0∞} (hX : MemLp X 6 μ) (hY : MemLp Y 6 μ) :
    MemLp (X * Y) 3 μ ∧ eLpNorm (X * Y) 3 μ ≤ eLpNorm X 6 μ * eLpNorm Y 6 μ := by
  have hm := hX.aestronglyMeasurable.aemeasurable.mul hY.aestronglyMeasurable.aemeasurable
  have hn : eLpNorm (X * Y) 3 μ ≤ eLpNorm X 6 μ * eLpNorm Y 6 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hY.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, enorm_eq_self, Pi.mul_apply] using
      ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr (p := 3) (q := 6) (r := 6)
        (by norm_num) (by norm_num) (by norm_num) μ
        hX.aestronglyMeasurable.aemeasurable hY.aestronglyMeasurable.aemeasurable
  exact ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top hX.eLpNorm_lt_top hY.eLpNorm_lt_top)), hn⟩

/-- The factor on the right of sections/05-contraction.tex:364 has the
order-three probability bound, expressed in units of effective diffusivity. -/
theorem exists_reinsertion_cutoff_load_factor_moment (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let Q := openCube z ((3 : ℝ) ^ m)
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let K (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 m (m + h₀)
    let B (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∃ (u : Option Bool → OmegaReg d γ → H1Function V) (G : Bool → OmegaReg d γ → Vec d → Vec d),
      let δ (s : Bool) ω := u (some s) ω - u none ω
      (∀ᵐ ω ∂μ, (∀ s, Energy.isBlockPotentialOn e (F s) (T ω).1 (u s ω)) ∧
        ∀ s, Set.EqOn (G s ω) (reinsertionFirstLoad V s (K ω) (B ω)
          (u (some s) ω).toFun (δ s ω).toFun) V) ∧
      ∀ s : Bool,
      let L (ω : OmegaReg d γ) :=
        (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm Q (K ω)) + forcingHolderGauge m σ Q (K ω)) *
          Pairing.holderPairNorm m β σ V (δ s ω).toFun (G s ω)
      MemLp L 3 μ ∧ eLpNorm L 3 μ ≤ ENNReal.ofReal (C * γ * (h₀ : ℝ)) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C₁, g₁, hC₁, hg₁, h32, H⟩ :=
    exists_reinsertion_first_order_bound d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ :=
    reinsertion_signed_shell_moments d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨C₂, hC₂, HS⟩ := HS 6 (by norm_num)
  refine ⟨2 * C₂ * C₁, min g₁ g₂, by positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he F hF adjoint μ T Q V K B
  obtain ⟨u, G, hu, hN⟩ := H γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he F hF adjoint
  obtain ⟨⟨hK, hKn⟩, _, ⟨hS, hSn⟩⟩ :=
    HS γ c1 (hγ.trans (min_le_right _ _)) hr P hP ν m h₀ hb z m adjoint le_rfl (by omega)
  rw [ENNReal.ofReal_ofNat] at hK hKn hS hSn
  let X (ω : OmegaReg d γ) := ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm Q (K ω))
  let Y (ω : OmegaReg d γ) := forcingHolderGauge m σ Q (K ω)
  have hX : AEMeasurable X μ := aemeasurable_const.mul (hS.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hXn : eLpNorm X 6 μ ≤ ENNReal.ofReal σ⁻¹ * eLpNorm (fun ω => skewSupNorm Q (K ω)) 6 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 6
      (g := fun ω => skewSupNorm Q (K ω)) (c := ENNReal.ofReal σ⁻¹) hX.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      simp only [X, enorm_eq_self, ← ofReal_norm]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)) _
  have hXp : MemLp X 6 μ := memLp_iff.mpr (hXn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.eLpNorm_lt_top))
  have hZ := MemLp.add hXp hK
  refine ⟨u, G, hu, ?_⟩
  intro s L
  let N (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (u (some s) ω - u none ω).toFun (G s ω)
  obtain ⟨hL, hLn⟩ := reinsertion_load_factor_product hZ (hN s).2.1
  let a := Real.sqrt (γ * (h₀ : ℝ))
  have ha : Real.sqrt γ ≤ a :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hb.2.2.2.2.1))
  have hb₀ : 0 ≤ γ * (h₀ : ℝ) := mul_nonneg hg.le (by exact_mod_cast hb.2.2.2.2.1.trans' (by norm_num))
  have hZb : eLpNorm (X + Y) 6 μ ≤ ENNReal.ofReal (C₂ * a) + ENNReal.ofReal (C₂ * a) :=
    (eLpNorm_add_le (by norm_num)).trans (add_le_add (hXn.trans hSn)
      (hKn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hC₂.le))))
  have hNb : eLpNorm N 6 μ ≤ ENNReal.ofReal (C₁ * a) :=
    (le_add_of_nonneg_left zero_le).trans (hN s).2.2
  refine ⟨hL, hLn.trans ((mul_le_mul' hZb hNb).trans_eq ?_)⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  linear_combination (2 * C₂ * C₁) * Real.sq_sqrt hb₀

end SpontaneousStochasticity.Reinsert
