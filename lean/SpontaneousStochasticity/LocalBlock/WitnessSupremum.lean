module

public import SpontaneousStochasticity.Pairing.Characterization

/-! # Passing uniform ambient witness bounds to the local score -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

/-- A common bound for the signed ambient pairings bounds the top
score. The viscosity and diffusivity are positive, so it is equivalent
to take the absolute value after their scalar normalization. -/
theorem localBlock_witnessSupremum_le {d : ℕ} (r : ℤ) (β ν s : ℝ)
    (hν : 0 ≤ ν) (hs : 0 < s) (z : Vec d)
    (K : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1)))) (H : ℝ) (hH : 0 ≤ H) :
    let Q := openCube z ((3 : ℝ) ^ r)
    (∀ (φ : {f // IsLocalPairingTest r Q f})
        (u : LocalPairingSolution r β ν s K) (v : LocalPairingSolution r β ν s (pairingAdjoint K)),
      |(ν / s) * ((volume Q).toReal⁻¹ *
        ∫ x in Q, φ.1 x * vecDot (u.1.1.grad x) (v.1.1.grad x))| ≤ H) →
    (localPairingScore r β ν s z K).toReal ≤ H := by
  intro Q hW
  have hh : localPairingScore r β ν s z K ≤ ENNReal.ofReal H := by
    rw [localPairingScore_eq_iSup_ambient]
    refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ENNReal.ofReal_le_ofReal ?_
    have hp := hW φ u v
    rwa [abs_mul, abs_of_nonneg (div_nonneg hν hs.le)] at hp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hH)

end SpontaneousStochasticity.LocalBlock
