module

public import SpontaneousStochasticity.LocalBlock.CellMatrix
public import SpontaneousStochasticity.Interfaces.Contract
import SpontaneousStochasticity.Dirmean.Mean
import SpontaneousStochasticity.Diffstat.Viscosity
import SpontaneousStochasticity.Pairing.Moments
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The untruncated cell matrix mean and the viscosity derivative -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Interfaces.Dirmean Interfaces.Contract
open scoped ENNReal InnerProductSpace

/-- The annealed raw matrix entry agrees, up to the cutoff error, with
the entry of the scalar viscosity derivative matrix in line 549. The
integrable function is the same full-carrier observable used for the color
averages. -/
theorem localBlock_cellMatrix_mean (d : ℕ) (cstar Cψ : ℝ) (hd : 2 ≤ d)
    (hcs : 0 < cstar) (hCψ : 0 < Cψ) (Creg : ℝ) :
    letI : NeZero d := ⟨by omega⟩
    Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ α C4 γ₀ : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < C4 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ ≤ 1 / 4 ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m k : ℤ), dirichletCellMinScale d ≤ k →
      ∀ ψ : Vec d → ℝ, ∀ hψ : isDirichletCellBump (m + k) Cψ ψ,
      ∀ i j : Fin d,
      let σ := effectiveDiffusivity P hP m ν
      let S := fun v : ℝ => if hv : 0 < v then
        (effectiveDiffusivity P hP m ⟨v, hv⟩ : ℝ) else 0
      let f := fun ω => localBlock_cellMatrix m k ν σ Cψ ψ hψ ω i j
      Integrable f P.toMeasure ∧
        |(∫ ω, f ω ∂P.toMeasure) -
          (3 : ℝ) ^ (-(d : ℤ)) * vecDot (basisVec i) (basisVec j) *
            (ν.1 * derivWithin S (Set.Ioi 0) ν.1 / σ.1)| ≤
          C4 * (3 : ℝ) ^ (-α * (k : ℝ)) * (Pairing.localPairingFourthMoment hP Creg m ν).toReal := by
  classical
  let : NeZero d := ⟨by omega⟩
  intro hreg
  obtain ⟨α, C4, γ₀, hα, hα₁, hC4, hγ₀, hγ₀le, hβ, HM⟩ :=
    Dirmean.dirichletMatrixMeanStmt_holds d cstar Cψ hd hcs hCψ Creg hreg
  refine ⟨α, C4, γ₀, hα, hα₁, hC4, hγ₀, hγ₀le, hβ, ?_⟩
  intro γ hγ hsmall P hP ν m k hk ψ hψ i j σ S f
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k))
  let A (ω : ShellSequence d) := fun x => ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x
  have hfull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
      (Model.omegaReg_measure_eq_one P hP)
  choose u v hu hv hM using fun ω : OmegaReg d γ =>
    localBlock_cellMatrix_agree hγ m k ν σ Cψ ψ hψ ω
  let w (ω : ShellSequence d) : H1Function Q := if hω : ω ∈ OmegaReg d γ then u ⟨ω, hω⟩ i else 0
  let wt (ω : ShellSequence d) : H1Function Q := if hω : ω ∈ OmegaReg d γ then v ⟨ω, hω⟩ j else 0
  have hW : ∀ᵐ ω ∂P.toMeasure, isDirichletCellPotential Q (A ω) (basisVec i) (w ω) ∧
      isDirichletCellPotential Q (fun x => (A ω x).transpose) (basisVec j) (wt ω) := by
    filter_upwards [hfull] with ω hω
    dsimp only [w, wt]
    rw [dite_eq_left hω, dite_eq_left hω]
    exact ⟨hu ⟨ω, hω⟩ i, hv ⟨ω, hω⟩ j⟩
  let F (ω : ShellSequence d) := ν.1 * volumeAverage U
    (fun x => ψ x * vecDot ((w ω).grad x) ((wt ω).grad x))
  have hf : f =ᵐ[P.toMeasure] fun ω => σ.1⁻¹ * F ω := by
    filter_upwards [hfull] with ω hω
    have hh := hM ⟨ω, hω⟩ i j
    change localBlock_cellMatrix m k ν σ Cψ ψ hψ ω i j = _
    rw [hh]
    dsimp only [F, wt, w]
    rw [dite_eq_left hω, dite_eq_left hω]
    ring
  obtain ⟨hIF, hErr⟩ := HM γ hγ hsmall P hP ν m k hk ψ hψ i j w wt hW
  have hD := (Diffstat.effectiveDiffusivity_hasDerivAt_energy hP m ν
    (basisVec i) (vecNormSq_basisVec i)).1.hasDerivWithinAt (s := Set.Ioi 0)
  have hderiv := hD.derivWithin (uniqueDiffOn_Ioi _ _ ν.2)
  change derivWithin S (Set.Ioi 0) ν.1 = _ at hderiv
  have hs : 0 < σ.1 := σ.2
  have hCreg : 0 ≤ Creg := by
    obtain ⟨_, _, _, _, _, hCreg, _⟩ := hreg
    exact zero_le_one.trans hCreg
  have hβ₁ : Creg * Real.sqrt γ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hCreg).trans hβ
  let ρ := Pairing.localPairingFourthMoment hP Creg m ν
  have hρ : ρ < ⊤ := Pairing.localPairingFourthMoment_lt_top hP Creg
    (mul_nonneg hCreg (Real.sqrt_nonneg _)) (hβ₁.trans_lt (by norm_num)) m ν
  have herr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hρ.ne) hErr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at herr
  refine ⟨(hIF.const_mul σ.1⁻¹).congr hf.symm, ?_⟩
  rw [integral_congr_ae hf, integral_const_mul, hderiv]
  convert mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hs.le) using 1
  · rw [← abs_of_pos (inv_pos.mpr hs), ← abs_mul, abs_of_pos (inv_pos.mpr hs)]
    congr 1
    ring
  · field_simp
    ring

end SpontaneousStochasticity.LocalBlock
