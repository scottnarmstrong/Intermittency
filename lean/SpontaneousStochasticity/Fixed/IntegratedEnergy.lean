module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.DepthProperties
import SpontaneousStochasticity.Fixed.FieldAdmission
import SpontaneousStochasticity.Fixed.PairEnergy
import SpontaneousStochasticity.Fixed.EnergyMoments
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Fixed.DepthInterface

/-! # Base energy and normalized energy moments for cutoff and block fields -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Interfaces.Fixed
open scoped ENNReal

/-- The probability-one base estimate uses the same finite depth for both
orientations. Its deterministic constants depend only on the dimension and
the defect exponent. -/
theorem exists_fixed_base_energy_at (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE : ℝ, 0 < δ ∧ 0 < CE ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
        {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
        (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
        (ν s : {v : ℝ // 0 < v}) (e z : Vec d) (F Ft : ShellGradientL2 P),
        vecNormSq e = 1 →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft →
        ∀ δ' : ℝ, δ' ≤ δ → ∀ X : Vec d → ShellSequence d → ℕ∞,
          (∀ y ω, isFixedCutoffDepth (Defect.finiteRangeCoeffFamily hκ ν) s r α δ' y ω (X y ω)) →
          (∀ᵐ ω ∂P.toMeasure, X z ω < ⊤) →
          fixedCutoffBaseEnergyAt ν F Ft e z r s CE X := by
  obtain ⟨δ, CE, hδ, hCE, H⟩ := exists_fixed_base_energy_pair d hα
  refine ⟨δ, CE, hδ, hCE, ?_⟩
  intro γ cstar P hP κ r hκ ν s e z F Ft he hF hFt δ' hδ' X hX hfin
  filter_upwards [hfin, H hP hκ ν s r e z F Ft he hF hFt] with ω hω hB
  let η (j : ℤ) := Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s j z ω
  let k := (X z ω).toNat
  have heq : fixedCutoffDepth r α δ' η = (k : ℕ∞) :=
    ((fixed_isCutoffDepth_iff _ _ _ _ _ _ _ _).mp (hX z ω)).symm.trans
      (ENat.natCast_toNat_eq_self.mpr hω.ne).symm
  have htests := (fixedCutoffDepth_le_natCast_iff r α δ' η k).mp heq.le
  refine ⟨hω, hB k ((fixedCutoffDepth_le_natCast_iff r α δ η k).mpr fun j hj => ?_)⟩
  exact (htests j hj).trans (mul_le_mul_of_nonneg_right hδ' (by positivity))

/-- At each moment order, the tiling argument transfers the common base
energy estimate to every larger scale, normalized by the base diffusivity. -/
theorem fixedCutoffEnergyStmt_holds : fixedCutoffEnergyStmt := by
  intro d cstar hcstar
  by_cases hd : 2 ≤ d
  · let : NeZero d := ⟨by omega⟩
    obtain ⟨A, hA, H⟩ := exists_fixed_field_admission d cstar hcstar
    obtain ⟨c, α, B, Cq, nδ, hdef, Hdepth⟩ := exists_fixed_defect_and_depth_parameters d A hA
    obtain ⟨γ₀, hg, hg', H⟩ := H c hdef.1.1
    obtain ⟨δ, CE, hδ, hCE, Hbase⟩ := exists_fixed_base_energy_at d hdef.2.1.1
    obtain ⟨C, hC, Hdepth⟩ := Hdepth δ hδ
    refine ⟨γ₀, hg, hg', ?_⟩
    intro p hp
    obtain ⟨Cp, hCp, Hmom⟩ := fixed_stationary_energy_moments_of_depth d hdef.1.1 hC.le CE hCE p hp
    refine ⟨Cp, hCp, ?_⟩
    intro γ hγ hsmall P hP ν m r κ G hfield e z he n hn a F Ft hF hFt
    obtain ⟨hclass, href⟩ := H γ hγ hsmall P hP ν m r κ G hfield
    have had := hclass
    obtain ⟨hκ, ⟨hs, _, _⟩, _⟩ := had
    let s : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ), hs⟩
    let sm := effectiveDiffusivity P hP m ν
    let X (z : Vec d) (ω : ShellSequence d) := fixedCutoffDepth r α δ fun j =>
      Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s j z ω
    have hX z ω : isFixedCutoffDepth (Defect.finiteRangeCoeffFamily hκ ν) s r α δ z ω (X z ω) :=
      (fixed_isCutoffDepth_iff _ _ _ _ _ _ _ _).mpr rfl
    obtain ⟨hm, _, _, htail⟩ := Hdepth hP ν hκ hs hclass X hX
    have htail' (k : ℕ) : P.toMeasure {ω | (k : ℕ∞) < X 0 ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ (c * (k : ℝ)))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P.toMeasure _)]
      exact ENNReal.ofReal_le_ofReal (htail 0 k)
    have hfin := ae_fixed_depth_finite P.toMeasure (X 0) hdef.1.1 htail'
    have hbase := Hbase hP hκ ν s e 0 F Ft he hF hFt δ le_rfl X hX hfin
    let f (ω : ShellSequence d) := ‖HilbertVec.ofVec e + F ω‖ ^ 2 + ‖HilbertVec.ofVec e + Ft ω‖ ^ 2
    exact Hmom hP (f := f) (fixed_pair_energy_integrable e F Ft) (fun _ => by dsimp [f]; positivity)
      r ν.2 s.2 sm.2 (href hκ).2 (X 0) (hm 0) htail' (hbase.mono fun _ hw => hw.2) z n hn
  · refine ⟨1 / 32, by norm_num, le_rfl, ?_⟩
    intro p _
    refine ⟨1, zero_lt_one, ?_⟩
    intro γ _ _ P hP
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact (hd h.dimension).elim

end SpontaneousStochasticity.Fixed
