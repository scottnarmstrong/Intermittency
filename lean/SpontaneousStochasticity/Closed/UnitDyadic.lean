module

public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Closed.IntervalChain
import SpontaneousStochasticity.Closed.Oscillation
import SpontaneousStochasticity.Closed.UnitMesh
import SpontaneousStochasticity.Resolvent.Killed.ContinuousIterated
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The dyadic oscillation estimate on the side-three cube

The adjacent increments are summable over mesh levels in expectation.
Positive-viscosity continuity makes this a bound for the full interval.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces.Strongrate
open MeasureTheory Resolvent Set
open scoped ENNReal BigOperators

/-- The expected dyadic oscillation on the side-three cube, 07-exits.tex:360–364.
The hypotheses are the statements l.holder.moments and l.strong.rate. -/
theorem closedUnitDyadic_cond (h_holder : holderMomentsStmt) (h_strong : strongRateStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ κ : ℝ, Interfaces.Common.isResolventRateExponent d cstar κ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
    ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ γ₀)
      (k : ℕ) (lam : Ioi (0 : ℝ)) (l : Fin k → Ioi (0 : ℝ)),
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          let Q := openCube (0 : Vec d) 3
          ∀ (adjoint : Bool) (f : KilledBoundedLoad Q) (g : Fin k → KilledBoundedLoad Q)
            (a : ℝ) (_ha : 0 < a), a ≤ 1 →
            let V (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
              killedIteratedResolventRepOnSamples hd ⟨hγ, hsmall.trans hcap⟩
                (if adjoint then ShellField.negateSequence j else j) 0 zero_lt_three nu lam f
                (List.ofFn fun i => (l i, g i))
            let O (j : ShellSequence d) := ⨆ mu : Ioi (0 : ℝ), ⨆ nu : Ioi (0 : ℝ),
              ⨆ (_ : (mu : ℝ) ∈ Icc (a / 2) a), ⨆ (_ : (nu : ℝ) ∈ Icc (a / 2) a),
              ⨆ x : closure Q, ENNReal.ofReal |V mu j x - V nu j x|
            Measurable O ∧
              (∫⁻ j, O j ∂P.toMeasure) ≤
                ENNReal.ofReal (C * a ^ (strongRateExponent d κ / (2 * ((d : ℝ) + 1)))) *
                  (eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k,
                    eLpNorm (g i).1 ∞ (volume.restrict Q)) := by
  intro κ hκ
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let θ : ℝ := 1 / ((d : ℝ) + 1)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let b := (2 : ℝ≥0∞) ^ (-θ / 8)
  have hb : b < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos hθ) (by norm_num))
  let S := (1 - b)⁻¹
  have hS : S ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hb).ne'
  have hSpos : 0 < S := ENNReal.inv_pos.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  obtain ⟨γ₀, hγ₀, hcap, hMesh⟩ := closedUnitMesh_envelope_cond h_holder h_strong d cstar hd hcstar κ hκ
  refine ⟨γ₀, hγ₀, hcap, ?_⟩
  intro γ hγ hsmall k lam l
  obtain ⟨C, hC, hCmesh⟩ := hMesh γ hγ hsmall k lam l
  refine ⟨2 * C * S.toReal, mul_pos (mul_pos (by norm_num) hC) (ENNReal.toReal_pos hSpos.ne' hS), ?_⟩
  intro P hP Q adjoint f g a ha ha₁ V O
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hγ, hsmall.trans hcap⟩
  let μ := P.toMeasure
  let tail := List.ofFn fun i => (l i, g i)
  let K := eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k, eLpNorm (g i).1 ∞ (volume.restrict Q)
  refine ⟨closedCubeOscillation_measurable hd hg 0 zero_lt_three lam f tail adjoint a, ?_⟩
  choose X hXm hXL hXbound using hCmesh P hP adjoint f g a ha ha₁
  have hpoint : ∀ᵐ j ∂μ, O j ≤ 2 * ∑' r, X r j := by
    filter_upwards [ae_all_iff.mpr hXbound] with j hj
    let j' := if adjoint then ShellField.negateSequence j else j
    classical
    by_cases hreg : j' ∈ OmegaReg d γ
    · let W (nu : Ioi (0 : ℝ)) :=
        killedIteratedResolventRep hd hg ⟨j', hreg⟩ 0 zero_lt_three nu lam f tail
      have hw : Continuous W := ContinuousMap.continuous_of_continuous_uncurry W
        (killedIteratedResolventRep_continuous hd hg ⟨j', hreg⟩ 0 zero_lt_three lam f tail)
      have hV (nu) (x : closure Q) : V nu j x = W nu x := by
        simp only [V, killedIteratedResolventRepOnSamples, killedExtendRegular,
          ← show j' = (if adjoint then ShellField.negateSequence j else j) from rfl,
          dite_eq_left hreg, W, tail]
      let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
        (killed_openCube_domain (0 : Vec d) 3).isBoundedDomain.isBounded.isCompact_closure
      change (⨆ _, _) ≤ _
      refine iSup_le fun mu => iSup_le fun nu => iSup_le fun hmu => iSup_le fun hnu => ?_
      have hc := closed_interval_chain W hw (fun r => X r j) a ha (fun r i => by
        rw [edist_comm, ContinuousMap.edist_eq_iSup]
        refine iSup_le fun x => ?_
        rw [edist_dist, Real.dist_eq, ← hV, ← hV]
        exact hj r i x) mu nu hmu hnu
      rw [ContinuousMap.edist_eq_iSup] at hc
      simpa only [hV, edist_dist, Real.dist_eq] using hc
    · have hV (nu) (x : closure Q) : V nu j x = 0 := by
        simp only [V, killedIteratedResolventRepOnSamples, killedExtendRegular,
          ← show j' = (if adjoint then ShellField.negateSequence j else j) from rfl,
          dite_eq_right hreg]
      simp [O, hV]
  let β := strongRateExponent d κ / (2 * ((d : ℝ) + 1))
  have hβ : θ * strongRateExponent d κ / 2 = β := by
    dsimp [θ, β]
    field_simp [(by positivity : 0 < (d : ℝ) + 1).ne']
  have hrpow (r : ℕ) : (2 : ℝ≥0∞) ^ (-θ * (r : ℝ) / 8) = b ^ r := by
    rw [show -θ * (r : ℝ) / 8 = (-θ / 8) * (r : ℝ) by ring, ENNReal.rpow_mul_natCast]
  apply (lintegral_mono_ae hpoint).trans
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_tsum hXm]
  calc
    _ ≤ 2 * ∑' r, (ENNReal.ofReal C * (ENNReal.ofReal a) ^ β * K) * b ^ r := by
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro r
      refine (hXL r).trans_eq ?_
      rw [hrpow, hβ]
      simp only [K, mul_assoc, mul_left_comm, mul_comm]
      rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      change _ = ENNReal.ofReal (2 * C * S.toReal * a ^ β) * K
      rw [ENNReal.ofReal_mul (q := a ^ β) (by positivity),
        ENNReal.ofReal_mul (q := S.toReal) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal hS, ← ENNReal.ofReal_rpow_of_pos ha]
      dsimp only [S]
      simp only [K, mul_assoc, mul_left_comm, mul_comm]

end SpontaneousStochasticity.Closed
