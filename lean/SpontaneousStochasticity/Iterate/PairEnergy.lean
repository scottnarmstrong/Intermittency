module

public import SpontaneousStochasticity.Pairing.RandomScore
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Iterate.PairData
import SpontaneousStochasticity.FractionalCaccioppoli.RateBase
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-! # The uniform coarse-Caccioppoli energy of each admissible pair -/

public section

namespace SpontaneousStochasticity.Iterate

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open Pairing Blocks Grad Defect CoarseObservables

private theorem rate_pairEnergy_aux {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℤ) {β ν : ℝ} (S : {v : ℝ // 0 < v}),
      0 ≤ β → β ≤ 1 / 4 → ∀ (a : TriadicCoeffFamily d)
      (U : Set (Vec d)) (_hU : U = openCubeSet (originCube d (r + 1)))
      {k : PairingSkewField U} {u : H1Function U} {F : Vec d → Vec d},
      Pairing.IsLocalPairingSolution r β ν S k u F →
      (∀ x ∈ U, (a.coeffOn (originCube d (r + 1))).toCoeffField x =
        ν • (1 : Mat d) + pairingSkewExtension k x) →
      ν / S * volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r)) (fun x => vecNormSq (u.grad x)) ≤
        C * relativeCoarseEllipticity (originCube d (r + 1)) a (1 / 4) S ^ 4 := by
  obtain ⟨B, hB, hdata⟩ := rate_pairData (d := d)
  obtain ⟨C, hC, hcacc⟩ := FractionalCaccioppoli.fractionalCaccioppoli_quarter_base (d := d)
  refine ⟨C * B ^ 2, mul_pos hC (by positivity), ?_⟩
  intro r β ν S hβ₀ hβ a U hU k u F hu he
  subst U
  let Q := originCube d (r + 1)
  have hQ : MeasurableSet (openCubeSet Q) := (isOpen_openCubeSet Q).measurableSet
  obtain ⟨hMem, hW, hosc, hload⟩ := hdata r hβ₀ hβ S.2 hu
  have hw (φ : H10Function (openCubeSet Q)) :
      ∫ x in openCubeSet Q, vecDot (matVecMul ((a.coeffOn Q).toCoeffField x) (u.grad x))
          (φ.toH1Function.grad x) ∂volume =
        -(∫ x in openCubeSet Q, vecDot (F x) (φ.toH1Function.grad x) ∂volume) := by
    refine (setIntegral_congr_fun hQ fun x hx => ?_).trans (hu.2.2.2 φ)
    rw [he x hx]
  have hsym : ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
      symmPart ((a.coeffOn Q).toCoeffField x) = scalarMatrix ν := by
    filter_upwards [ae_restrict_mem hQ] with x hx
    apply DivergenceFormProcess.Decay.symmPart_scalar_add_skew (he x hx)
    rw [pairingSkewExtension, dite_eq_left (subset_closure hx)]
    exact k.2 _
  have hb := hcacc u S.2 hMem hW hw hsym hosc hload
  rw [show r + 1 - 1 = r by omega] at hb
  have hZ : LambdaS Q (1 / 4) a / (S : ℝ) + (S : ℝ) / lambdaS Q (1 / 4) a =
      relativeCoarseEllipticity Q a (1 / 4) S := by
    unfold relativeCoarseEllipticity LambdaS lambdaS
    rw [div_eq_inv_mul (LambdaSq Q (1 / 4) (.finite 1) a),
      div_eq_mul_inv (S : ℝ) (lambdaSq Q (1 / 4) (.finite 1) a)]
  rw [hZ] at hb
  exact hb.trans_eq (by ring)

/-- The normalized energy bound for either orientation of an admissible
local pair on the regularity event. -/
theorem rate_cutoffPairEnergy {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d gamma cstar P) (_hg : 0 < gamma) (r : ℤ) (ν : Set.Ioi (0 : ℝ))
      (j : OmegaReg d gamma) {β : ℝ}, 0 ≤ β → β ≤ 1 / 4 →
      ∀ adjoint : Bool,
        let U := openCube (0 : Vec d) ((3 : ℝ) ^ (r + 1))
        let k := pairingLocalCutoffField r 0 j.1
        let S := effectiveDiffusivity P hP r ν
        let hκ := retainedShellSum_cutoff_isStationarySkewField hP r
        let a := if adjoint then finiteRangeCoeffFamily (stationarySkewField_neg hκ) ν j.1
          else finiteRangeCoeffFamily hκ ν j.1
        ∀ {u : H1Function U} {F : Vec d → Vec d},
          IsLocalPairingSolution r β ν S (if adjoint then pairingAdjoint k else k) u F →
          (ν : ℝ) / S * volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ r)) (fun x => vecNormSq (u.grad x)) ≤
            C * relativeCoarseEllipticity (originCube d (r + 1)) a (1 / 4) S ^ 4 := by
  obtain ⟨C, hC, hE⟩ := rate_pairEnergy_aux (d := d)
  refine ⟨C, hC, ?_⟩
  intro gamma cstar P hP hg r ν j β hβ₀ hβ adjoint U k S hκ a u F hu
  apply hE r S hβ₀ hβ a U (rate_originCube_open (r + 1)) hu
  intro x hx
  have hk : k.1 ⟨x, subset_closure hx⟩ = retainedShellSum r ∅ ∅ j.1 x :=
    (pairingLocalCutoffField_apply_omegaReg hg r 0 j _).trans
      (retainedShellSum_eq_abk_cutoff hg j r x).symm
  cases adjoint
  · change ν.1 • (1 : Mat d) + retainedShellSum r ∅ ∅ j.1 x =
      ν.1 • (1 : Mat d) + pairingSkewExtension k x
    rw [pairingSkewExtension, dite_eq_left (subset_closure hx), hk]
  · change ν.1 • (1 : Mat d) + (-retainedShellSum r ∅ ∅ j.1 x) =
      ν.1 • (1 : Mat d) + pairingSkewExtension (pairingAdjoint k) x
    rw [pairingSkewExtension, dite_eq_left (subset_closure hx)]
    change _ = ν.1 • (1 : Mat d) + (- k.1 ⟨x, subset_closure hx⟩)
    rw [hk]

end SpontaneousStochasticity.Iterate
