module

public import SpontaneousStochasticity.Interfaces.Omit

/-! # Interface for the local pairing across a block -/

public section

namespace SpontaneousStochasticity.Interfaces.Localblock

open MeasureTheory ABKHomogenization Contract Omit

/-- The statement of `p.local.block` (`sections/05-contraction.tex:386–393`). The pairing at the top
is controlled by the sensitivity and a quarter of the pairing at the bottom. The proof uses the
local coarse tests and the step from Hölder to Sobolev norms. -/
@[expose] def localBlockStmt : Prop :=
  ∀ (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) (hd : 2 ≤ d),
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ Creg K1 cH : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg → Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    let K := max K1 (max Creg cH⁻¹)
    ∃ cbar C2 : ℝ, 0 < cbar ∧ cbar ≤ 1 ∧ 1 ≤ C2 ∧
      ∀ c1 : ℝ, 0 < c1 → c1 ≤ min cbar K⁻¹ →
        ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧
          Creg * Real.sqrt gamma0 + gamma0 ≤ 1 / 4 ∧ 8 * gamma0 ≤ 1 / 128 ∧
          ∀ (gamma : ℝ) (hgamma : 0 < gamma), gamma ≤ gamma0 →
            ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
              (nu : Set.Ioi (0 : ℝ)) (m : ℤ),
              activeScale ⟨Real.sqrt (cstar / gamma), Real.sqrt_pos.2 (div_pos hcstar hgamma)⟩
                ⟨gamma, hgamma⟩ nu ≤ m →
              Pairing.localPairingFourthMoment hP Creg (m + Blocks.blockWidth c1 gamma) nu ≤
                ENNReal.ofReal (C2 * cutoffSensitivity P hP m nu) +
                  (1 / 4 : ENNReal) * Pairing.localPairingFourthMoment hP Creg m nu

end SpontaneousStochasticity.Interfaces.Localblock
