module

public import SpontaneousStochasticity.Energy.MollifiedEquation
public import SpontaneousStochasticity.Energy.ComparisonInverse
public import SpontaneousStochasticity.Compare.InterfaceEquation
import SpontaneousStochasticity.Compare.InterfaceBump
import SpontaneousStochasticity.Compare.InterfaceGeometry
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The two signed loads in the mollified stationary equation -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Grad Interfaces.Energy Interfaces.Compare
open scoped ENNReal

/-- Subtract the comparison corrector equation and use the exact flux
residual and truncation load at the origin. This gives sections/06-rate.tex:205
and its order-64 inverse bound in :210. -/
theorem block_mollified_residual_inverse (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cstar : ℝ), 0 < cstar →
      ∀ ψ, IsComparisonBump ψ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
        ∀ {γ c1 : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
        IsComparisonBlock γ c1 h0 →
        let h := Blocks.blockWidth c1 γ
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let B := Blocks.normalizedUpperBlock P hP ν m h h0
        let Btr := clippedComparisonSkew hd ψ B
        ∀ (adjoint : Bool) (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
        ∀ {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}, ∀ hκ : Blocks.IsStationarySkewField P κ ρ,
        ∀ (F : ShellGradientL2 P),
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        ∀ hD : MemLp (fun ω => blockNormalizedEnergy ν.1 σ (openCube (0 : Vec d) ((3 : ℝ) ^ (m + h)))
          (blockGradientRealization e F ω)) 64 P.toMeasure,
        ∀ {k : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable k →
        let Φ := shellSkewFlux ν.1 κ (fun ω => HilbertVec.ofVec e + F ω)
        let hΦ := block_true_flux_memLp_two hP hκ ν.1 σ ν.2 (effectiveDiffusivity P hP m ν).2
          e F (m + h) hD
        let J := blockStationaryAverage hP k (hΦ.toLp Φ)
        let G := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e) + blockStationaryAverage hP k F
        let R := fun ω => σ⁻¹ • J ω -
          (G ω + matToHilbertOperator d (comparisonOrient adjoint (B ω 0)) (G ω))
        let S := fun ω =>
          matToHilbertOperator d (comparisonOrient adjoint (B ω 0) - comparisonOrient adjoint (Btr ω 0)) (G ω)
        MemLp R 64 P.toMeasure → MemLp S 64 P.toMeasure →
        MemLp (⇑G) 64 P.toMeasure ∧
          eLpNorm G 64 P.toMeasure ≤ ENNReal.ofReal C *
            (1 + eLpNorm R 64 P.toMeasure + eLpNorm S 64 P.toMeasure) := by
  obtain ⟨C, hC, HC⟩ := block_mollified_inverse d hd
  refine ⟨C, hC, ?_⟩
  intro cstar hcstar ψ hψ
  obtain ⟨γ₀, hg₀, hg₀32, H⟩ := HC cstar hcstar ψ hψ
  refine ⟨γ₀, hg₀, hg₀32, ?_⟩
  intro γ c1 hγ hsmall P hP ν m h0 hblock h σ B Btr adjoint e he κ ρ hκ F hF hD k hk
    Φ hΦ J G R S hR hS
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨φ, L, hφeq, _, hLip⟩ := Compare.comparison_bump_lipschitz hψ
  have hrange : ∀ t ≥ 0, φ t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => hφeq ht ▸ hψ.2.1 t ht
  have hzero : ∀ t ≥ 1, φ t = 0 :=
    fun t ht => (hφeq (zero_le_one.trans ht)).trans (hψ.2.2.2 t ht)
  let K := Compare.clippedUpperBlockOperator hP ν m h h0 hd hLip.continuous hrange hzero
  let sgn : ℝ := if adjoint then -1 else 1
  have hsgn : |sgn| = 1 := by cases adjoint <;> norm_num [sgn]
  let Ft := Compare.comparisonCorrector hP ν m h h0 hd hLip.continuous hrange hzero sgn hsgn e
  have hclip : Btr = Compare.clippedUpperBlock P hP ν m h h0 hd φ :=
    Compare.clippedComparisonSkew_eq_clippedUpperBlock hP ν m h h0 hd hφeq
  have hb (ω : ShellSequence d) :
      comparisonOrient adjoint (Btr ω 0) = sgn • Compare.clippedUpperBlock P hP ν m h h0 hd φ ω 0 := by
    rw [hclip, Compare.comparisonOrient_clippedUpperBlock]
  have ht := Compare.comparisonCorrector_spec hP ν m h h0 hd hLip.continuous hrange hzero sgn hsgn e
  have hFt : IsShellStationaryGradient P (fun ω =>
      σ • (1 : Mat d) + σ • comparisonOrient adjoint (Btr ω 0)) e Ft := by
    simpa only [hb, smul_smul] using
      Compare.comparisonCorrector_isShellStationaryGradient hP ν m h h0 hd hLip.continuous
        hrange hzero sgn hsgn e
  have hm := block_mollified_comparison_equation hP hκ ν.1 σ ν.2 hσ e F Ft (m + h)
    hF hD hk K sgn ht
  let H₀ := σ⁻¹ • J - (G + sgn • shellBoundedCoefficientOperator K G)
  let V := blockStationaryAverage hP k F - Ft
  have hR₂ : MemLp R 2 P.toMeasure := hR.mono_exponent (by norm_num)
  have hS₂ : MemLp S 2 P.toMeasure := hS.mono_exponent (by norm_num)
  let R₀ := hR₂.toLp R
  let S₀ := hS₂.toLp S
  let W := sgn • shellBoundedCoefficientOperator K G
  have hW : (⇑W : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun ω => matToHilbertOperator d (comparisonOrient adjoint (Btr ω 0)) (G ω) := by
    filter_upwards [Lp.coeFn_smul sgn (shellBoundedCoefficientOperator K G),
      ae_shellBoundedCoefficientOperator_apply K G,
      Compare.ae_clippedUpperBlockOperator hP ν m h h0 hd hLip.continuous hrange hzero]
      with ω h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, h₃, hb]
    change sgn • matToHilbertOperator d _ _ = matToHilbertOperatorLinear d (sgn • _) _
    rw [map_smul, smul_apply]
    rfl
  have hH : H₀ = R₀ + S₀ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (σ⁻¹ • J) (G + W), Lp.coeFn_smul σ⁻¹ J, Lp.coeFn_add G W,
      hW, Lp.coeFn_add R₀ S₀, hR₂.coeFn_toLp, hS₂.coeFn_toLp]
      with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change H₀ ω = (R₀ + S₀) ω
    rw [show H₀ = σ⁻¹ • J - (G + W) from rfl, h₁, Pi.sub_apply, h₂, Pi.smul_apply,
      h₃, Pi.add_apply, h₄, h₅, Pi.add_apply, h₆, h₇]
    dsimp only [R, S]
    change σ⁻¹ • J ω - (G ω + matToHilbertOperatorLinear d (comparisonOrient adjoint (Btr ω 0)) (G ω)) =
      (σ⁻¹ • J ω - (G ω + matToHilbertOperatorLinear d (comparisonOrient adjoint (B ω 0)) (G ω))) +
        matToHilbertOperatorLinear d
          (comparisonOrient adjoint (B ω 0) - comparisonOrient adjoint (Btr ω 0)) (G ω)
    rw [map_sub, sub_apply]
    abel
  have hV : isComparisonStationarySolution P Btr 1 adjoint (R₀ + S₀) V := by
    rw [hclip]
    apply (Compare.comparisonStationarySolution_iff_signed hP ν m h h0 hd hLip.continuous
      hrange hzero adjoint (R₀ + S₀) V).mpr
    change Compare.IsComparisonSolution K sgn (R₀ + S₀) V
    exact hH ▸ hm
  obtain ⟨hGn, hGb⟩ := H hγ hsmall P hP ν m h0 hblock adjoint e he Ft V R₀ S₀ hFt hV
    (hR.ae_eq hR₂.coeFn_toLp.symm) (hS.ae_eq hS₂.coeFn_toLp.symm)
  have hG : (⇑G : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun ω => HilbertVec.ofVec e + Ft ω + V ω := by
    let E := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e)
    let M := blockStationaryAverage hP k F
    filter_upwards [Lp.coeFn_add E M, Lp.coeFn_const 2 P.toMeasure (HilbertVec.ofVec e),
      Lp.coeFn_sub M Ft] with ω h₁ h₂ h₃
    change (E + M) ω = _
    rw [h₁, Pi.add_apply, h₂, show V = M - Ft from rfl, h₃, Pi.sub_apply]
    dsimp only [Function.const_apply]
    abel
  refine ⟨hGn.ae_eq hG.symm, ?_⟩
  have hRn : eLpNorm (⇑R₀) 64 P.toMeasure = eLpNorm R 64 P.toMeasure :=
    eLpNorm_congr_ae hR₂.coeFn_toLp
  have hSn : eLpNorm (⇑S₀) 64 P.toMeasure = eLpNorm S 64 P.toMeasure :=
    eLpNorm_congr_ae hS₂.coeFn_toLp
  rw [hRn, hSn] at hGb
  rw [eLpNorm_congr_ae hG]
  exact hGb

end SpontaneousStochasticity.Energy
