module

public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
public import SpontaneousStochasticity.FractionalNecas.OpenCube
import SpontaneousStochasticity.Reinsert.Close.PhysicalEnergy
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Cellprob.RegularLaw

/-! # The uniform radial-energy input for each signed correction -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge FractionalNecas
open scoped ENNReal

private theorem reinsertion_energy_skew_mem {d : ℕ} (m h h₀ : ℤ) (sign : Option Bool) :
    reinsertionBlockSkew (d := d) m h h₀ sign ∈ Energy.blockSkewChoices d m h h₀ := by
  simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases sign with _ | (_ | _)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem reinsertion_regular_gradient_joint {d : ℕ} {γ : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (e : Vec d) (F : ShellGradientL2 P)
    {T : OmegaReg d γ → ShellSequence d} (hT : Measurable T) :
    Measurable (Function.uncurry (fun ω x =>
      HilbertVec.ofVec (Energy.blockGradientRealization e F (T ω) x))) := by
  have he : (fun ω x => HilbertVec.ofVec (Energy.blockGradientRealization e F (T ω) x)) =
      fun ω x => HilbertVec.ofVec e + shellRealization F (T ω) x := by
    funext ω x
    change HilbertVec.ofVec (e + (shellRealization F (T ω) x).toVec) = _
    rw [← HilbertVec.ofVecL_apply, map_add, HilbertVec.ofVecL_apply, HilbertVec.ofVecL_apply,
      HilbertVec.ofVec_toVec]
  rw [he]
  have hpair : Measurable (fun p : OmegaReg d γ × Vec d => (T p.1, p.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  have hF := (measurable_shellRealization (Lp.stronglyMeasurable F).measurable).comp hpair
  exact measurable_const.add hF

/-- On the regular sample law the signed correction energy is bounded
uniformly through order 64, in particular at order 20 in the first
radial budget of sections/05-contraction.tex:331. -/
theorem exists_reinsertion_regular_correction_energy (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), m ≤ j → j ≤ m + 3 →
    ∀ (reverse adjoint : Bool) (F F₀ : ShellGradientL2 P),
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ (some reverse) ω 0) e F →
      IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ none ω 0) e F₀ →
    let r := (3 : ℝ) ^ j
    let U := openCube z r
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    ∀ (u v : OmegaReg d γ → H1Function U),
      (∀ᵐ ω ∂μ, Energy.isBlockPotentialOn e F (T ω).1 (u ω) ∧
        Energy.isBlockPotentialOn e F₀ (T ω).1 (v ω)) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≤ 64 →
      let D := fun ω => (ENNReal.ofReal (ν.1 / σ)) ^ (1 / 2 : ℝ) *
        eLpNorm (fun x => HilbertVec.ofVec ((u ω - v ω).grad x)) 2 (necasCubeMeasure z r)
      MemLp D p μ ∧ eLpNorm D p μ ≤ 2 * ENNReal.ofReal (contractionBlockK K1 Creg cH) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨γ₀, hg₀, h32, _, _, HE⟩ :=
    SpontaneousStochasticity.Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH henergy Creg hreg
  refine ⟨γ₀, hg₀, h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h σ e z he j hmj hj reverse adjoint F F₀ hF hF₀ r U μ T u v huv
    p hp hp64 D
  let κ := reinsertionBlockSkew (d := d) m h h₀ (some reverse)
  let κ₀ := reinsertionBlockSkew (d := d) m h h₀ none
  have hmh : j ≤ m + h := by have := hb.2.2.2.1; omega
  have H := HE γ hγ hr P hP ν m c1 h₀ hb
  obtain ⟨hE, hEn⟩ := H κ (reinsertion_energy_skew_mem m h h₀ _) false e he z (j : ℝ)
    (by exact_mod_cast hmj) (by exact_mod_cast hmh) F hF
  obtain ⟨hE₀, hEn₀⟩ := H κ₀ (reinsertion_energy_skew_mem m h h₀ _) false e he z (j : ℝ)
    (by exact_mod_cast hmj) (by exact_mod_cast hmh) F₀ hF₀
  rw [Real.rpow_intCast] at hE hEn hE₀ hEn₀
  have hmap := reinsertion_regular_orientation_preserving P hP adjoint
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let W := (Subtype.val : OmegaReg d γ → ShellSequence d) ∘ T
  let g (ω : OmegaReg d γ) := Energy.blockGradientRealization e F (W ω)
  let g₀ (ω : OmegaReg d γ) := Energy.blockGradientRealization e F₀ (W ω)
  let B (G : OmegaReg d γ → Vec d → Vec d) (ω : OmegaReg d γ) := Energy.blockNormalizedEnergy ν.1 σ U (G ω)
  have hp₁ : MemLp (B g) p μ := (hE.comp_measurePreserving hmap).mono_exponent hp64
  have hp₂ : MemLp (B g₀) p μ := (hE₀.comp_measurePreserving hmap).mono_exponent hp64
  have hn₁ : eLpNorm (B g) p μ ≤ ENNReal.ofReal (contractionBlockK K1 Creg cH) := by
    have H := (eLpNorm_le_eLpNorm_of_exponent_le (f := Energy.blockNormalizedEnergy ν.1 σ U ∘
      Energy.blockGradientRealization e F) hp64).trans hEn
    exact (eLpNorm_comp_measurePreserving (g := Energy.blockNormalizedEnergy ν.1 σ U ∘
      Energy.blockGradientRealization e F) (p := p) (hE.mono_exponent hp64).aestronglyMeasurable hmap).le.trans H
  have hn₂ : eLpNorm (B g₀) p μ ≤ ENNReal.ofReal (contractionBlockK K1 Creg cH) := by
    have H := (eLpNorm_le_eLpNorm_of_exponent_le (f := Energy.blockNormalizedEnergy ν.1 σ U ∘
      Energy.blockGradientRealization e F₀) hp64).trans hEn₀
    exact (eLpNorm_comp_measurePreserving (g := Energy.blockNormalizedEnergy ν.1 σ U ∘
      Energy.blockGradientRealization e F₀) (p := p) (hE₀.mono_exponent hp64).aestronglyMeasurable hmap).le.trans H
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hD, hDn⟩ := reinsertion_physical_correction_energy_moment p hp z
    (by dsimp only [r]; positivity) ν.1 σ (div_nonneg ν.2.le hσ.le)
    u v g g₀ (reinsertion_regular_gradient_joint e F hmap.measurable)
    (reinsertion_regular_gradient_joint e F₀ hmap.measurable) huv hp₁ hp₂
  exact ⟨hD, hDn.trans ((add_le_add hn₁ hn₂).trans_eq (two_mul _).symm)⟩

end SpontaneousStochasticity.Reinsert
