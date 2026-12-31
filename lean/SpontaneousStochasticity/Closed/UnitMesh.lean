module

public import SpontaneousStochasticity.Closed.ViscosityMesh
public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Closed.BoundedIterate
import SpontaneousStochasticity.Closed.MeshHolder
import SpontaneousStochasticity.Closed.MeshInterpolation
import SpontaneousStochasticity.Closed.MeshL2

/-!
# Adjacent increments on the side-three cube

The adjacent sup-norm increments are dominated by measurable random
variables with a geometric first-moment bound.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form Homogenization
open Interfaces.Strongrate MeasureTheory Pairing Resolvent Set ZeroTraceSobolev
open scoped ENNReal BigOperators

private theorem closedUnitRep_toL2 {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu lam : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube (0 : Vec d) 3))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube (0 : Vec d) 3))) :
    let Q := openCube (0 : Vec d) 3
    let hQ := killed_openCube_domain (0 : Vec d) 3
    letI : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    pairingClosedMapToL2 hQ.isOpen.measurableSet
        (killedIteratedResolventRep hd hg j 0 zero_lt_three nu lam f tail) =
      toL2 (killedIteratedResolvent hg j 0 3 nu lam f tail) := by
  intro Q hQ
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let v := killedIteratedResolventRep hd hg j 0 zero_lt_three nu lam f tail
  apply Lp.ext
  filter_upwards [coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet v,
    (killedIteratedResolventRep_spec hd hg j 0 zero_lt_three nu lam f tail).2,
    ae_restrict_mem hQ.isOpen.measurableSet] with x hx hV hxQ
  rw [hx, pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact (hV (subset_closure hxQ)).symm

/-- The expected adjacent mesh increments have the bound of 07-exits.tex:357.
The hypotheses are the statements l.holder.moments and l.strong.rate. -/
theorem closedUnitMesh_envelope_cond (h_holder : holderMomentsStmt) (h_strong : strongRateStmt)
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
            (a : ℝ) (ha : 0 < a), a ≤ 1 → ∀ r : ℕ,
            let V (nu : Ioi (0 : ℝ)) (j : ShellSequence d) :=
              killedIteratedResolventRepOnSamples hd ⟨hγ, hsmall.trans hcap⟩
                (if adjoint then ShellField.negateSequence j else j) 0 zero_lt_three nu lam f
                (List.ofFn fun i => (l i, g i))
            let θ : ℝ := 1 / ((d : ℝ) + 1)
            ∃ X : ShellSequence d → ℝ≥0∞, AEMeasurable X P.toMeasure ∧
              (∫⁻ j, X j ∂P.toMeasure) ≤
                ENNReal.ofReal C * (2 : ℝ≥0∞) ^ (-θ * (r : ℝ) / 8) *
                  (ENNReal.ofReal a) ^ (θ * strongRateExponent d κ / 2) *
                  (eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k,
                    eLpNorm (g i).1 ∞ (volume.restrict Q)) ∧
              ∀ᵐ j ∂P.toMeasure, ∀ (i : Fin (2 ^ r)) (x : closure Q), ENNReal.ofReal
                |V (closedMeshViscosity a ha r (i.1 + 1)) j x -
                  V (closedMeshViscosity a ha r i) j x| ≤ X j := by
  intro κ hκ
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let θ : ℝ := 1 / ((d : ℝ) + 1)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr
    ((div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mpr (by linarith))
  obtain ⟨CI, hCI, hInterp⟩ := closedCube_interpolation_sub d
  obtain ⟨CH, γH, hCH, hγH, hcapH, hH⟩ := closedMesh_holder_cond h_holder d cstar hd hcstar
  obtain ⟨γA, hγA, hcapA, hA⟩ := closedMesh_l2_moment_cond h_strong d cstar hd hcstar κ hκ
  refine ⟨min γH γA, lt_min hγH hγA, (min_le_left ..).trans hcapH, ?_⟩
  intro γ hγ hsmall k lam l
  let hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨hγ, hsmall.trans ((min_le_left ..).trans hcapH)⟩
  have hsmallH := hsmall.trans (min_le_left γH γA)
  have hsmallA := hsmall.trans (min_le_right γH γA)
  obtain ⟨CA, hCA, hA'⟩ := hA γ hγ hsmallA k lam l
  let T := ∏ i : Fin k, ((l i : ℝ))⁻¹
  have hT : 0 < T := Finset.prod_pos fun i _ => inv_pos.mpr (l i).property
  let CB := 2 * T * (CH * (1 + (lam : ℝ)⁻¹))
  have hCB : 0 < CB := mul_pos (mul_pos (by norm_num) hT)
    (mul_pos hCH (by have := inv_pos.mpr lam.property; positivity))
  let C := CI * (CA ^ θ * CB ^ (1 - θ))
  have hC : 0 < C := mul_pos hCI (mul_pos (Real.rpow_pos_of_pos hCA _) (Real.rpow_pos_of_pos hCB _))
  refine ⟨C, hC, ?_⟩
  intro P hP Q adjoint f g a ha ha₁ r V θ'
  let μ := P.toMeasure
  let t (i : ℕ) := closedMeshViscosity a ha r i
  let tail := List.ofFn fun i => (l i, g i)
  let K := eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k, eLpNorm (g i).1 ∞ (volume.restrict Q)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top f.2.eLpNorm_ne_top
    (ENNReal.prod_ne_top fun i _ => (g i).2.eLpNorm_ne_top)
  let U (nu : Ioi (0 : ℝ)) (j : ShellSequence d) := toL2
    (killedIteratedResolventOnSamples hg (if adjoint then ShellField.negateSequence j else j)
      0 3 nu lam f tail)
  let A (j : ShellSequence d) := ⨆ i : Fin (2 ^ r), ENNReal.ofReal
    ‖U (t (i.1 + 1)) j - U (t i) j‖
  have hA₁ : AEMeasurable A μ ∧ (∫⁻ j, A j ∂μ) ≤
      ENNReal.ofReal (CA * (2 : ℝ) ^ (-(r : ℝ) / 4) * a ^ (strongRateExponent d κ / 2)) * K :=
    hA' P hP adjoint f g a ha ha₁ r
  obtain ⟨B, hmB, hfinB, hB₁, hB₂⟩ := hH γ hγ hsmallH P hP lam a ha ha₁ r
  let G (j : ShellSequence d) := ENNReal.ofReal (2 * T) * K * B j
  have hmG : AEMeasurable G μ := (measurable_const.mul hmB).aemeasurable
  let X (j : ShellSequence d) := ENNReal.ofReal CI * (A j ^ θ * G j ^ (1 - θ))
  have hmX : AEMeasurable X μ :=
    aemeasurable_const.mul ((hA₁.1.pow_const _).mul (hmG.pow_const _))
  refine ⟨X, hmX, ?_, ?_⟩
  · have hA₂ : (∫⁻ j, A j ∂μ) ≤ ENNReal.ofReal CA * (2 : ℝ≥0∞) ^ (-(r : ℝ) / 4) *
        (ENNReal.ofReal a) ^ (strongRateExponent d κ / 2) * K := by
      convert hA₁.2 using 1
      rw [ENNReal.ofReal_mul (q := a ^ (strongRateExponent d κ / 2)) (by positivity),
        ENNReal.ofReal_mul (q := (2 : ℝ) ^ (-(r : ℝ) / 4)) hCA.le,
        ← ENNReal.ofReal_rpow_of_pos ha, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat]
    have hG₁ : (∫⁻ j, G j ∂μ) ≤ ENNReal.ofReal CB * (2 : ℝ≥0∞) ^ ((r : ℝ) / (8 * d)) * K := by
      rw [show (∫⁻ j, G j ∂μ) = ENNReal.ofReal (2 * T) * K * ∫⁻ j, B j ∂μ from
        lintegral_const_mul _ hmB]
      apply (mul_le_mul' le_rfl hB₁).trans_eq
      have hCHlam : 0 ≤ CH * (1 + (lam : ℝ)⁻¹) :=
        mul_nonneg hCH.le (add_nonneg zero_le_one (inv_nonneg.mpr lam.property.le))
      rw [ENNReal.ofReal_mul (q := (2 : ℝ) ^ ((r : ℝ) / (8 * d))) hCHlam,
        ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
        show ENNReal.ofReal CB = ENNReal.ofReal (2 * T) * ENNReal.ofReal (CH * (1 + (lam : ℝ)⁻¹)) from
          ENNReal.ofReal_mul (mul_nonneg (by norm_num) hT.le)]
      ac_rfl
    change (∫⁻ j, ENNReal.ofReal CI * (A j ^ θ * G j ^ (1 - θ)) ∂μ) ≤ _
    have hp : AEMeasurable (fun j => A j ^ θ * G j ^ (1 - θ)) μ :=
      (hA₁.1.pow_const _).mul (hmG.pow_const _)
    rw [lintegral_const_mul'' _ hp]
    apply (mul_le_mul' le_rfl (closedMesh_interpolation_decay μ hA₁.1 hmG (d : ℝ)
      (strongRateExponent d κ) hdpos r _ _ _ _ hA₂ hG₁)).trans_eq
    change _ = ENNReal.ofReal C * (2 : ℝ≥0∞) ^ (-θ * (r : ℝ) / 8) *
      (ENNReal.ofReal a) ^ (θ * strongRateExponent d κ / 2) * K
    have hCCE : ENNReal.ofReal C =
        ENNReal.ofReal CI * ((ENNReal.ofReal CA) ^ θ * (ENNReal.ofReal CB) ^ (1 - θ)) := by
      dsimp only [C]
      rw [ENNReal.ofReal_mul hCI.le, ENNReal.ofReal_mul (Real.rpow_nonneg hCA.le _),
        ← ENNReal.ofReal_rpow_of_pos hCA, ← ENNReal.ofReal_rpow_of_pos hCB]
    rw [hCCE, show (1 / ((d : ℝ) + 1)) = θ from rfl]
    ac_rfl
  · have hQ := killed_openCube_domain (0 : Vec d) 3
    let : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    filter_upwards [hB₂] with j hj
    obtain ⟨hj, hbounds⟩ := hj
    let j' := if adjoint then killedNegateSample ⟨j, hj⟩ else (⟨j, hj⟩ : OmegaReg d γ)
    have hsign : j'.1 = (if adjoint then ShellField.negateSequence j else j) := by
      cases adjoint <;> rfl
    let w (nu : Ioi (0 : ℝ)) := killedIteratedResolventRep hd hg j' 0 zero_lt_three nu lam f tail
    have hw (nu) (x) : V nu j x = w nu x := by
      classical
      simp only [V, killedIteratedResolventRepOnSamples, killedExtendRegular, ← hsign,
        dite_eq_left j'.2, w, tail]
    have hL (nu) : pairingClosedMapToL2 hQ.isOpen.measurableSet (w nu) = U nu j := by
      classical
      rw [closedUnitRep_toL2 hd hg j' nu lam f tail]
      simp only [U, killedIteratedResolventOnSamples, killedExtendRegular, ← hsign, dite_eq_left j'.2]
    let H := (B j * ENNReal.ofReal T * K).toReal
    have hH : (B j * ENNReal.ofReal T * K) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hfinB j) ENNReal.ofReal_ne_top) hK
    have hG : ENNReal.ofReal (2 * H) = G j := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hH]
      dsimp only [G]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      ac_rfl
    have hwH (i : Fin (2 ^ r + 1)) :
        (⨆ x, ENNReal.ofReal |w (t i) x|) +
          pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension (w (t i))) ≤
          ENNReal.ofReal H := by
      have hh := hbounds i adjoint (killedIteratedLoad hg j' 0 3 (t i) f tail)
      apply hh.trans
      rw [ENNReal.ofReal_toReal hH, mul_assoc]
      apply mul_le_mul' le_rfl
      have hLoad := closed_iteratedLoad_eLpNorm_top_le hg j' 0 3 (t i) f tail
      have he :
          (eLpNorm f.1 ∞ (volume.restrict Q)).toReal *
            (tail.map fun p => (eLpNorm p.2.1 ∞ (volume.restrict Q)).toReal / (p.1 : ℝ)).prod =
              T * K.toReal := by
        simp only [tail, List.map_ofFn, List.prod_ofFn, Function.comp_apply, div_eq_mul_inv,
          Finset.prod_mul_distrib, K, ENNReal.toReal_mul, ENNReal.toReal_prod]
        dsimp only [T]
        ac_rfl
      dsimp only at hLoad
      rw [he, ENNReal.ofReal_mul hT.le, ENNReal.ofReal_toReal hK] at hLoad
      exact hLoad
    intro i x
    let i₁ : Fin (2 ^ r + 1) := ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩
    let i₀ : Fin (2 ^ r + 1) := i.castSucc
    have hnorm := hInterp (w (t i₁)) (w (t i₀)) H ENNReal.toReal_nonneg (hwH i₁) (hwH i₀)
    rw [hL, hL] at hnorm
    rw [hw, hw]
    apply (ENNReal.ofReal_le_ofReal (show |w (t (i.1 + 1)) x - w (t i) x| ≤ _ from
      (by simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        (w (t (i.1 + 1)) - w (t i)).norm_coe_le_norm x))).trans
    apply (ENNReal.ofReal_le_ofReal hnorm).trans
    rw [ENNReal.ofReal_mul (q := (2 * H) ^ (1 - θ)) (by positivity),
      ENNReal.ofReal_mul hCI.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ.le,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * H) hθ', hG]
    change _ ≤ ENNReal.ofReal CI * (A j ^ θ * G j ^ (1 - θ))
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul'
      (ENNReal.rpow_le_rpow (le_iSup (fun i : Fin (2 ^ r) =>
        ENNReal.ofReal ‖U (t (i.1 + 1)) j - U (t i) j‖) i) hθ.le) le_rfl)

end SpontaneousStochasticity.Closed
