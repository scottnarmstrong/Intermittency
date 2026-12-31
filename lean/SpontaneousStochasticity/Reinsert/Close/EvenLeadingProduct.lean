module

public import SpontaneousStochasticity.Reinsert.Close.FirstMollified
import SpontaneousStochasticity.Reinsert.MollifiedProduct
import SpontaneousStochasticity.Reinsert.ShellInputs
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The leading product in the even mollified forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Blocks Radial Algsuperdiff.Section3.Cutoff Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_lower_band_center_le_sup {d : ℕ} (z : Vec d) (m : ℤ)
    (k : CoeffField d) (hk : Continuous k) :
    matrixOperatorNorm (k z) ≤ skewSupNorm (openCube z ((3 : ℝ) ^ m)) k := by
  let Q := openCube z ((3 : ℝ) ^ m)
  have hQ := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ m)
  have hz : z ∈ Q := by
    change z ∈ openCube z ((3 : ℝ) ^ m)
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hc := ShellField.continuous_matrixOperatorNorm.comp hk
  obtain ⟨C, hC⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hbd : BddAbove (Set.range fun x : Q => matrixOperatorNorm (k x.1)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self _).trans (hC x.1 (subset_closure x.2))
  exact le_ciSup hbd ⟨z, hz⟩

private theorem reinsertion_even_lower_matrix_moment {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (z : Vec d) (m : ℤ) (σ t : ℝ) (hσ : 0 < σ) (ht : ‖t‖ = 1)
    (k : Ω → CoeffField d) (hk : ∀ ω, Continuous (k ω))
    (hkm : Measurable (fun ω => k ω z)) :
    let S (ω : Ω) := skewSupNorm (openCube z ((3 : ℝ) ^ m)) (k ω)
    MemLp S 8 μ →
    let A (ω : Ω) := t • (σ⁻¹ • k ω z)
    AEStronglyMeasurable A μ ∧ MemLp (fun ω => matrixFrobeniusNorm (A ω)) 8 μ ∧
      eLpNorm (fun ω => matrixFrobeniusNorm (A ω)) 8 μ ≤
        (d : ℝ≥0∞) * (ENNReal.ofReal σ⁻¹ * eLpNorm S 8 μ) := by
  intro S hS A
  have hm : Measurable A := (hkm.const_smul σ⁻¹).const_smul t
  have hn : Continuous (matrixFrobeniusNorm (d := d)) := by
    unfold matrixFrobeniusNorm matrixFrobeniusNormSq
    fun_prop
  have hscale (ω : Ω) : matrixOperatorNorm (A ω) = σ⁻¹ * matrixOperatorNorm (k ω z) := by
    change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • (σ⁻¹ • k ω z))‖ = _
    rw [map_smul, map_smul, norm_smul, norm_smul, ht, one_mul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
    rfl
  have hde : ENNReal.ofReal ((d : ℝ) * σ⁻¹) = (d : ℝ≥0∞) * ENNReal.ofReal σ⁻¹ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hb (ω : Ω) : ‖matrixFrobeniusNorm (A ω)‖ₑ ≤
      ENNReal.ofReal ((d : ℝ) * σ⁻¹) * ‖S ω‖ₑ := by
    rw [Real.enorm_eq_ofReal (matrixFrobeniusNorm_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm _).trans ?_
    rw [hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((reinsertion_lower_band_center_le_sup z m (k ω) (hk ω)).trans (Real.le_norm_self _)) (by positivity)
  have hl := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (μ := μ) 8
    (g := S) (c := ENNReal.ofReal ((d : ℝ) * σ⁻¹)) (hn.measurable.comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact ⟨hm.aestronglyMeasurable,
    memLp_iff.mpr (hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.eLpNorm_lt_top)),
    hl.trans_eq (by rw [hde, mul_assoc])⟩

/-- The order-four, second-order bound for the normalized product of
the lower band and the mollified odd correction at sections/05-contraction.tex:346. -/
theorem exists_reinsertion_even_leading_product (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    ∀ adjoint : Bool,
    let G := if adjoint then Ft else F
    let t := if adjoint then -(1 : ℝ) else 1
    let W (s : Bool) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (z - y) •
      (shellRealization (G (some s)) ω y - shellRealization (G none) ω y)
    let Wodd := (1 / 2 : ℝ) • (W false - W true)
    let L (ω : ShellSequence d) := matToHilbertOperator d
      (t • (σ⁻¹ • finiteShellIncrement ω m (m + h₀) z)) (Wodd ω)
    MemLp L 4 P.toMeasure ∧ eLpNorm L 4 P.toMeasure ≤ ENNReal.ofReal (C * γ * (h₀ : ℝ)) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C₁, g₁, hC₁, hg₁, h32, H⟩ :=
    exists_reinsertion_first_mollified_gradients d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass
      Creg hreg K1 cH henergy
  obtain ⟨g₂, hg₂, _, _, _, HS⟩ := reinsertion_shell_inputs d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨C₂, hC₂, HS⟩ := HS 8 (by norm_num)
  let C := (d : ℝ) * C₂ * C₁
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨C, min g₁ g₂, by dsimp only [C]; positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h σ e z he F Ft hF hFt adjoint G t W Wodd L
  let k (ω : ShellSequence d) : CoeffField d := finiteShellIncrement ω m (m + h₀)
  obtain ⟨_, _, _, _, hS, hSn⟩ :=
    HS γ c1 (hγ.trans (min_le_right _ _)) hr P hP ν m h₀ hb z m le_rfl (by omega)
  rw [ENNReal.ofReal_ofNat] at hS hSn
  obtain ⟨_, hV, hVn⟩ := H γ (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he F Ft hF hFt adjoint
  have ht : ‖t‖ = 1 := by cases adjoint <;> simp [t]
  have hkm : Measurable (fun ω => k ω z) := measurable_finite_increment_eval _ _ _
  obtain ⟨hAm, hAp, hAn⟩ := reinsertion_even_lower_matrix_moment z m σ t
    (effectiveDiffusivity P hP m ν).2 ht k (fun ω => continuous_finite_increment ω _ _) hkm hS
  have ht₈ : (8 : ℝ).HolderTriple 8 4 := by norm_num [Real.holderTriple_iff]
  let : ENNReal.HolderTriple 8 8 4 := by simpa only [ENNReal.ofReal_ofNat] using ht₈.ennrealOfReal
  obtain ⟨hLp, hLn⟩ := reinsertion_mollified_matrix_moment
    (p := 8) (q := 8) (r := 4) hAm hAp (hV.mono_exponent (by norm_num))
  have hV₈ := (eLpNorm_le_eLpNorm_of_exponent_le (p := 8) (q := 10) (by norm_num)).trans hVn
  refine ⟨hLp, hLn.trans ((mul_le_mul' (hAn.trans (mul_le_mul_right hSn _)) hV₈).trans_eq ?_)⟩
  have hx : 0 ≤ γ * (h₀ : ℝ) := mul_nonneg hr.1.le (by exact_mod_cast (show 0 ≤ h₀ by have := hb.2.2.2.2.1; omega))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  rw [show (d : ℝ) * (C₂ * Real.sqrt (γ * (h₀ : ℝ))) * (C₁ * Real.sqrt (γ * (h₀ : ℝ))) =
    (d : ℝ) * C₂ * C₁ * (Real.sqrt (γ * (h₀ : ℝ))) ^ 2 by ring, Real.sq_sqrt hx]
  ring

end SpontaneousStochasticity.Reinsert
