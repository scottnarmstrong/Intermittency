module

public import SpontaneousStochasticity.Closed.Interpolation
import SpontaneousStochasticity.Closed.MeshMoments
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Interpolation of the adjacent differences

The L² and Hölder bounds for adjacent mesh points combine with weights
1/(d+1) and d/(d+1). The net dyadic power is −1/(8(d+1)).
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Pairing Resolvent Set
open scoped ENNReal

/-- Two representatives with common closed-cube Hölder bound H give
the interpolation bound for their difference, with Hölder bound 2H. -/
theorem closedCube_interpolation_sub (d : ℕ) :
    let Q := openCube (0 : Vec d) 3
    let hQ := killed_openCube_domain (0 : Vec d) 3
    letI : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    ∃ C : ℝ, 0 < C ∧
      ∀ (u v : C(closure Q, ℝ)) (H : ℝ), 0 ≤ H →
        ((⨆ x, ENNReal.ofReal |u x|) +
          pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension u) ≤
          ENNReal.ofReal H) →
        ((⨆ x, ENNReal.ofReal |v x|) +
          pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension v) ≤
          ENNReal.ofReal H) →
        ‖u - v‖ ≤ C * ‖pairingClosedMapToL2 hQ.isOpen.measurableSet u -
          pairingClosedMapToL2 hQ.isOpen.measurableSet v‖ ^ (1 / ((d : ℝ) + 1)) *
          (2 * H) ^ (1 - 1 / ((d : ℝ) + 1)) := by
  intro Q hQ
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨C, hC, hi⟩ := closedCube_interpolation d
  refine ⟨C, hC, fun u v H hH hu hv => ?_⟩
  obtain ⟨hu₁, hu₂⟩ := closedCube_holderBounds hH hu
  obtain ⟨hv₁, hv₂⟩ := closedCube_holderBounds hH hv
  have ha (x : closure Q) : |(u - v) x| ≤ 2 * H := by
    simp only [ContinuousMap.sub_apply, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hu₁ x) (hv₁ x))
  have hb (x y : closure Q) : |(u - v) x - (u - v) y| ≤
      2 * H * euclideanDist x.1 y.1 ^ (1 / 2 : ℝ) := by
    simp only [ContinuousMap.sub_apply]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (hu₂ x y) (hv₂ x y)).trans_eq (by ring))
  simpa only [map_sub] using hi (u - v) (2 * H) (by positivity) ha hb

/-- Hölder in probability applied to the two dyadic bounds, with the
exponents from 07-exits.tex:355–359. -/
theorem closedMesh_interpolation_decay {S : Type*} [MeasurableSpace S] (P : Measure S)
    {A B : S → ℝ≥0∞} (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (d κ : ℝ) (hd : 0 < d) (r : ℕ) (a C D K : ℝ≥0∞)
    (ha : (∫⁻ j, A j ∂P) ≤ C * (2 : ℝ≥0∞) ^ (-(r : ℝ) / 4) * a ^ (κ / 2) * K)
    (hb : (∫⁻ j, B j ∂P) ≤ D * (2 : ℝ≥0∞) ^ ((r : ℝ) / (8 * d)) * K) :
    let θ := 1 / (d + 1)
    (∫⁻ j, A j ^ θ * B j ^ (1 - θ) ∂P) ≤
      (C ^ θ * D ^ (1 - θ)) * (2 : ℝ≥0∞) ^ (-θ * (r : ℝ) / 8) * a ^ (θ * κ / 2) * K := by
  intro θ
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : θ < 1 := (div_lt_iff₀ (by positivity : 0 < d + 1)).mpr (by linarith)
  have hn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'.le
  have he : (-(r : ℝ) / 4) * θ + ((r : ℝ) / (8 * d)) * (1 - θ) =
      -θ * (r : ℝ) / 8 := by
    dsimp [θ]
    field_simp [hd.ne', (by positivity : 0 < d + 1).ne']; ring
  apply (closed_lintegral_interp_le P A B hA hB hθ hθ').trans
  apply (mul_le_mul' (ENNReal.rpow_le_rpow ha hθ.le) (ENNReal.rpow_le_rpow hb hn)).trans_eq
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ENNReal.mul_rpow_of_nonneg _ _ hn,
    ← ENNReal.rpow_mul]
  have hK : K ^ θ * K ^ (1 - θ) = K :=
    (ENNReal.rpow_add_of_nonneg _ _ hθ.le hn).symm.trans (by ring_nf; rw [ENNReal.rpow_one])
  have h₂ : (2 : ℝ≥0∞) ^ (-(r : ℝ) / 4 * θ) *
      (2 : ℝ≥0∞) ^ ((r : ℝ) / (8 * d) * (1 - θ)) = (2 : ℝ≥0∞) ^ (-θ * (r : ℝ) / 8) := by
    rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), he]
  conv_rhs => rw [← hK, ← h₂]
  rw [show κ / 2 * θ = θ * κ / 2 by ring]
  ac_rfl

end SpontaneousStochasticity.Closed
