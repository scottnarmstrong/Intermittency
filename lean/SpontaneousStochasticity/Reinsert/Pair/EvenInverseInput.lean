module

public import SpontaneousStochasticity.Reinsert.Close.JointFields
public import SpontaneousStochasticity.Radial.Mollifier
public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Reinsert.Pair.EvenForcingIdentity
import SpontaneousStochasticity.Reinsert.Pair.ClippingProduct
import SpontaneousStochasticity.Reinsert.Pair.ShellCommutators
import SpontaneousStochasticity.Reinsert.Pair.StationaryCutoffFlux
import SpontaneousStochasticity.Reinsert.Close.BlockTrueFlux
import SpontaneousStochasticity.Reinsert.Close.FirstForcingProducts
import SpontaneousStochasticity.Reinsert.Close.EvenLeadingProduct
import SpontaneousStochasticity.Reinsert.Close.EvenCarriers
import SpontaneousStochasticity.Reinsert.RadialProbabilityKernel
import SpontaneousStochasticity.Compare.Clipping
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceGeometry
import Algsuperdiff.Section3.Cutoff.ShellIndependence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The normalized forcing for the even comparison -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Interfaces.Compare Grad Radial
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise Convolution

/-- An eligible energy block satisfies the comparison inverse block bounds. -/
theorem reinsertion_even_comparison_block {γ cstar cH K1 Creg c1 : ℝ}
    {ν : {v : ℝ // 0 < v}} {m h₀ : ℤ} (hcH : 0 < cH) (hcH₁ : cH ≤ 1)
    (hg : 0 < γ) (hg₁ : γ ≤ 1 / 32)
    (hb : Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀) :
    IsComparisonBlock γ c1 h₀ := by
  obtain ⟨_, hc, hcb, hh, hh₀, hh₁⟩ := hb
  have hK : 1 ≤ contractionBlockK K1 Creg cH :=
    (one_le_inv₀ hcH).2 hcH₁ |>.trans ((le_max_right Creg cH⁻¹).trans (le_max_right K1 _))
  exact ⟨hg, hg₁, hc, hcb.trans ((inv_le_one₀ (zero_lt_one.trans_le hK)).2 hK), hh, hh₀, hh₁⟩

private theorem reinsertion_even_moment_add {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω}
    {f g : Ω → E} {C D x : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hx : 0 ≤ x)
    (hf : eLpNorm f 4 μ ≤ ENNReal.ofReal (C * x))
    (hg : eLpNorm g 4 μ ≤ ENNReal.ofReal (D * x)) :
    eLpNorm (f + g) 4 μ ≤ ENNReal.ofReal ((C + D) * x) := by
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg hC hx) (mul_nonneg hD hx)]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hf hg)

private theorem reinsertion_even_clipping_measurable {d : ℕ} {γ cstar c1 : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h₀ : ℤ) (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hψ : IsComparisonBump ψ) :
    let B := Blocks.normalizedUpperBlock P hP ν m (Blocks.blockWidth c1 γ) h₀
    Measurable (fun ω => B ω 0 - clippedComparisonSkew hd ψ B ω 0) := by
  intro B
  let h := Blocks.blockWidth c1 γ
  let σ : ℝ := effectiveDiffusivity P hP m ν
  have h₁ : Measurable (fun ω => B ω 0) :=
    ((reinsertion_finite_field_joint (d := d) (m + h₀) (m + h)).comp
      (measurable_id.prodMk measurable_const)).const_smul σ⁻¹
  obtain ⟨φ, L, heq, _, hφ⟩ := SpontaneousStochasticity.Compare.comparison_bump_lipschitz hψ
  have h₂ : Measurable (fun ω => clippedComparisonSkew hd ψ B ω 0) := by
    dsimp only [B]
    rw [SpontaneousStochasticity.Compare.clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h₀ hd heq]
    exact (SpontaneousStochasticity.Compare.clippedUpperBlock_measurable_upper
      hP ν m h h₀ hd hφ.continuous 0).mono
      (Algsuperdiff.Section3.Cutoff.shellIndexSigma_le_borel _) le_rfl
  exact h₁.sub h₂

/-- After summing the five even forcing terms, the stationary inverse
bounds the mollified even gradient by γh₀ in (L^4), as in
sections/05-contraction.tex:346. -/
theorem exists_reinsertion_even_inverse_input (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1)
    (ψ : ℝ → ℝ) (hψ : IsComparisonBump ψ) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    let W (s : Bool) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (-y) •
      (shellRealization (F (some s)) ω y - shellRealization (F none) ω y)
    let We := (1 / 2 : ℝ) • (W false + W true)
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let κ := reinsertionBlockSkew (d := d) m h h₀
    let Φ (s : Option Bool) := shellSkewFlux ν.1 (κ s) (fun ω => HilbertVec.ofVec e + F s ω)
    let η := volume.withDensity (fun y => ENNReal.ofReal (radialMollifier ζ m (-y)))
    IsProbabilityMeasure η ∧ ∃ hΦ : ∀ s, MemLp (Φ s) 2 P.toMeasure,
      let V (s : Bool) := F (some s) - F none
      let J (s : Bool) := σ⁻¹ • ((hΦ (some s)).toLp (Φ (some s)) - (hΦ none).toLp (Φ none))
      let Ve := (1 / 2 : ℝ) • (V false + V true)
      let Je := (1 / 2 : ℝ) • (J false + J true)
      let Vavg (ω : ShellSequence d) := ∫ y, shellRealization Ve ω y ∂η
      let Javg (ω : ShellSequence d) := ∫ y, shellRealization Je ω y ∂η
      let B := clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h₀)
      let H (ω : ShellSequence d) := Javg ω -
        matToHilbertOperator d (1 + B ω 0) (Vavg ω)
      Ve ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
        Je ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)ᗮ ∧
        Vavg =ᵐ[P.toMeasure] We ∧ MemLp H 4 P.toMeasure ∧
        eLpNorm H 4 P.toMeasure ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨CL, g₁, hCL, hg₁, h32, HL⟩ := exists_reinsertion_even_leading_product
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨CR, g₂, hCR, hg₂, _, HR⟩ := exists_reinsertion_even_shell_commutators
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨CD, g₃, hCD, hg₃, _, HD⟩ := exists_reinsertion_stationary_even_cutoff_flux
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨CA, g₄, hCA, hg₄, _, HA⟩ := exists_reinsertion_first_clipping_tail d cstar hd hcstar
  obtain ⟨CW, g₅, hCW, hg₅, _, HW⟩ := exists_reinsertion_first_mollified_gradients
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨g₆, hg₆, _, HF⟩ := exists_reinsertion_true_flux_integrable d cstar hd hcstar Creg hreg K1 cH henergy
  let γ₀ := min (min g₁ g₂) (min (min g₃ g₄) (min g₅ g₆))
  let Csum := CL + CR + CD + CR + CA * CW
  refine ⟨Csum, γ₀, by dsimp only [Csum]; positivity,
    lt_min (lt_min hg₁ hg₂) (lt_min (lt_min hg₃ hg₄) (lt_min hg₅ hg₆)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h e he F Ft hF hFt W We σ κ Φ η
  have hg₁' : γ ≤ g₁ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hg₂' : γ ≤ g₂ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hg₃' : γ ≤ g₃ := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hg₄' : γ ≤ g₄ := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hg₅' : γ ≤ g₅ := hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg₆' : γ ≤ g₆ := hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcomp := reinsertion_even_comparison_block henergy.1 henergy.2.1 hr.1 (hg₁'.trans h32) hb
  have hh₀ : 1 ≤ h₀ := hb.2.2.2.2.1
  have hh₀h : 4 * h₀ ≤ h := hb.2.2.2.2.2
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  let B := Blocks.normalizedUpperBlock P hP ν m h h₀
  let Btr := clippedComparisonSkew hd ψ B
  let k := fun y => radialMollifier ζ m (-y)
  have hz x (hx : (1 / 2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra hf
    exact (not_lt_of_ge hx) (hζs (subset_tsupport _ hf))
  obtain ⟨hη, _⟩ := reinsertion_radial_probability_kernel ζ m hζ.continuous hζc hζn @hζr hz hζmass
  let : IsProbabilityMeasure η := hη
  have hΦ (s : Option Bool) : MemLp (Φ s) 2 P.toMeasure :=
    HF γ hg₆' hr P hP ν m c1 h₀ hb e he s (F s) (hF s)
  let V (s : Bool) := F (some s) - F none
  let J (s : Bool) := σ⁻¹ • ((hΦ (some s)).toLp (Φ (some s)) - (hΦ none).toLp (Φ none))
  let Ve := (1 / 2 : ℝ) • (V false + V true)
  let Je := (1 / 2 : ℝ) • (J false + J true)
  obtain ⟨hVe, hJe⟩ := reinsertion_even_correction_carriers ν.1 σ e κ F hF hΦ
  let Vavg (ω : ShellSequence d) := ∫ y, shellRealization Ve ω y ∂η
  let Javg (ω : ShellSequence d) := ∫ y, shellRealization Je ω y ∂η
  let H (ω : ShellSequence d) := Javg ω - matToHilbertOperator d (1 + Btr ω 0) (Vavg ω)
  obtain ⟨hW, heq⟩ := reinsertion_even_forcing_identity hP hr.1 m h h₀ (by omega) (by omega)
    ν.1 σ hσ e ζ hζ hζc hζn hζs F (fun ω => Btr ω 0) hη hΦ
  obtain ⟨hLp, hLn⟩ := HL γ hg₁' hr P hP ν m c1 h₀ hb e 0 he F Ft hF hFt false
  simp only [Bool.false_eq_true, ite_false, zero_sub, one_smul] at hLp hLn
  obtain ⟨hRKp, hRKn⟩ := HR γ hr.1 hg₂' hr P hP ν m c1 h₀ hb e he F hF true
  obtain ⟨hRBp, hRBn⟩ := HR γ hr.1 hg₂' hr P hP ν m c1 h₀ hb e he F hF false
  simp only [ite_true, Bool.false_eq_true, ite_false] at hRKp hRKn hRBp hRBn
  obtain ⟨hDp, hDn⟩ := HD γ hr.1 hg₃' hr P hP ν m c1 h₀ hb e 0 he F hF
  simp only [zero_sub] at hDp hDn
  obtain ⟨hCLp, hCLn⟩ := HA γ c1 hr.1 hg₄' P hP ν m h₀ hcomp ψ hψ
  let A (ω : ShellSequence d) := B ω 0 - Btr ω 0
  have hAm : Measurable A := reinsertion_even_clipping_measurable (c1 := c1) hP ν m h₀ hd hψ
  obtain ⟨hWp, _⟩ := HW γ hg₅' hr P hP ν m c1 h₀ hb e 0 he F Ft hF hFt false
  simp only [Bool.false_eq_true, ite_false, zero_sub] at hWp
  let x := γ * (h₀ : ℝ)
  have hx : 0 ≤ x := mul_nonneg hr.1.le (by exact_mod_cast (show 0 ≤ h₀ by omega))
  have h₈ : (8 : ℝ≥0∞) ≤ ENNReal.ofReal (160 / 11) := by norm_num
  have hW₈ (s : Bool) : MemLp (W s) 8 P.toMeasure ∧
      eLpNorm (W s) 8 P.toMeasure ≤ ENNReal.ofReal (CW * Real.sqrt x) :=
    ⟨(hWp s).1.mono_exponent (by norm_num),
      (eLpNorm_le_eLpNorm_of_exponent_le (p := 8) (q := 10) (by norm_num)).trans (hWp s).2⟩
  obtain ⟨hAp, hAn⟩ := reinsertion_even_clipping_product hr.1.le (by exact_mod_cast hh₀)
    hCA.le hCW.le A hAm (hCLp.mono_exponent h₈)
    ((eLpNorm_le_eLpNorm_of_exponent_le h₈).trans hCLn) _ _ (hW₈ false).1 (hW₈ true).1
    (hW₈ false).2 (hW₈ true).2
  let a (ω : ShellSequence d) y := ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω y
  let b (ω : ShellSequence d) y := finiteShellIncrement ω (m + h₀) (m + h) y
  let K (ω : ShellSequence d) y := finiteShellIncrement ω m (m + h₀) y
  let w (s : Bool) (ω : ShellSequence d) y :=
    shellRealization (F (some s)) ω y - shellRealization (F none) ω y
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
  let Q' := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
  let L (ω : ShellSequence d) := matToHilbertOperator d (σ⁻¹ • K ω 0)
    (((1 / 2 : ℝ) • (W false - W true)) ω)
  let R (D : ShellSequence d → CoeffField d) (t : ℝ) (ω : ShellSequence d) := σ⁻¹ • ∫ y in Q, k y •
    matToHilbertOperator d (D ω y - D ω 0) ((1 / 2 : ℝ) • (w false ω y + t • w true ω y))
  let D (ω : ShellSequence d) := σ⁻¹ • ∫ y in Q', k y •
    matToHilbertOperator d (a ω y - scalarMatrix σ) ((1 / 2 : ℝ) • (w false ω y + w true ω y))
  let Cclip (ω : ShellSequence d) := matToHilbertOperator d (A ω) (We ω)
  have hDe : D = (fun ω : ShellSequence d => σ⁻¹ • ∫ y in Q', k y •
      HilbertVec.ofVec (matVecMul (a ω y - scalarMatrix σ) ((1 / 2 : ℝ) •
        (((shellRealization (F (some false)) ω y).toVec - (shellRealization (F none) ω y).toVec) +
         ((shellRealization (F (some true)) ω y).toVec - (shellRealization (F none) ω y).toVec))))) := rfl
  have hD₄ : MemLp D 4 P.toMeasure := hDe.symm ▸ hDp
  have hD₄n : eLpNorm D 4 P.toMeasure ≤ ENNReal.ofReal (CD * x) := hDe.symm ▸ hDn
  have hL₄ : MemLp L 4 P.toMeasure := hLp
  have hL₄n : eLpNorm L 4 P.toMeasure ≤ ENNReal.ofReal (CL * x) := by
    simpa only [mul_assoc] using hLn
  have hG : MemLp (L + R K (-1) + D + R b 1 + Cclip) 4 P.toMeasure :=
    (((hL₄.add hRKp).add hD₄).add hRBp).add hAp
  have h₁ := reinsertion_even_moment_add hCL.le hCR.le hx hL₄n hRKn
  have h₂ := reinsertion_even_moment_add (add_nonneg hCL.le hCR.le) hCD.le hx h₁ hD₄n
  have h₃ := reinsertion_even_moment_add (by positivity) hCR.le hx h₂ hRBn
  have h₄ := reinsertion_even_moment_add (by positivity) (mul_nonneg hCA.le hCW.le) hx h₃ hAn
  have hHe : H =ᵐ[P.toMeasure] L + R K (-1) + D + R b 1 + Cclip := heq
  exact ⟨hη, hΦ, hVe, hJe, hW, hG.ae_eq hHe.symm, (eLpNorm_congr_ae hHe).trans_le h₄⟩

end SpontaneousStochasticity.Reinsert
