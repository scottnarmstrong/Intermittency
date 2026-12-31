module

public import SpontaneousStochasticity.Closed.ViscosityMesh
public import SpontaneousStochasticity.Interfaces.Strongrate
import SpontaneousStochasticity.Closed.MeshMoments
import SpontaneousStochasticity.Iterlip.Iterated
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# L² increments on the viscosity mesh

The mesh maximum has both a pathwise Lipschitz bound and a bound from the
strong rate. Combining the two gives a decaying mesh estimate.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form Homogenization
open Filter Interfaces.Strongrate MeasureTheory Resolvent Set ZeroTraceSobolev
open scoped ENNReal BigOperators

/-- The nonempty iterate's adjacent L² increments satisfy the deterministic
mesh bound on every regular sample. -/
theorem closedMesh_l2_deterministic {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (R : ℝ) (lam : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z R))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z R)))
    (a : ℝ) (ha : 0 < a) (r : ℕ) (i : Fin (2 ^ r)) :
    let U (nu : Ioi (0 : ℝ)) := toL2 (killedIteratedResolvent hg j z R nu lam f tail)
    ‖U (closedMeshViscosity a ha r (i.1 + 1)) - U (closedMeshViscosity a ha r i)‖ ≤
      ((tail.length + 1 : ℕ) : ℝ) * Real.sqrt (volume.real (openCube z R)) *
        ((1 / 4) * (2 : ℝ) ^ (-(r : ℝ))) *
        (((lam, f) :: tail).map fun p =>
          (eLpNorm p.2.1 ∞ (volume.restrict (openCube z R))).toReal / (p.1 : ℝ)).prod := by
  intro U
  rw [← closedMeshViscosity_step a ha r i]
  simpa only [mul_div_assoc] using
    killedIteratedResolvent_viscosity_lipschitz hg j z R lam f tail
      (closedMeshViscosity a ha r (i.1 + 1)) (closedMeshViscosity a ha r i) (half_pos ha)
      (closedMeshViscosity_mem a ha r _ i.isLt).1
      (closedMeshViscosity_mem a ha r _ i.isLt.le).1

private theorem closed_mesh_l2_const_factor {d k : ℕ} (lam : Ioi (0 : ℝ))
    (l : Fin k → Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube (0 : Vec d) 3))
    (g : Fin k → KilledBoundedLoad (openCube (0 : Vec d) 3)) :
    let Q := openCube (0 : Vec d) 3
    let B (f : KilledBoundedLoad Q) := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
    let tail := List.ofFn fun i => (l i, g i)
    ((tail.length + 1 : ℕ) : ℝ) * Real.sqrt (volume.real Q) *
      (((lam, f) :: tail).map fun p => B p.2 / (p.1 : ℝ)).prod =
      (((k + 1 : ℕ) : ℝ) * Real.sqrt (volume.real Q) *
        ((lam : ℝ)⁻¹ * ∏ i : Fin k, ((l i : ℝ))⁻¹)) * (B f * ∏ i : Fin k, B (g i)) := by
  intro Q B tail
  have ht : (tail.map fun p => B p.2 / (p.1 : ℝ)).prod =
      ∏ i : Fin k, B (g i) / (l i : ℝ) := by
    rw [show (tail.map fun p => B p.2 / (p.1 : ℝ)) =
        List.ofFn (fun i : Fin k => B (g i) / (l i : ℝ)) from List.map_ofFn ..]
    exact List.prod_ofFn
  simp only [List.map_cons, List.prod_cons, ht, show tail.length = k from List.length_ofFn]
  rw [show (∏ i : Fin k, B (g i) / (l i : ℝ)) =
      (∏ i : Fin k, B (g i)) * ∏ i : Fin k, (l i : ℝ)⁻¹ by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib]]
  ring

/-- Conditional mesh estimate for the L² maximum in 07-exits.tex:353.
The hypothesis is the statement of `l.strong.rate`. -/
theorem closedMesh_l2_moment_cond (h_strong : strongRateStmt)
    (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    ∀ κ : ℝ, Interfaces.Common.isResolventRateExponent d cstar κ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ hcap : γ₀ ≤ 1 / 32,
    ∀ (γ : ℝ) (hγ : 0 < γ) (hγ₀ : γ ≤ γ₀)
      (k : ℕ) (lam : Ioi (0 : ℝ)) (l : Fin k → Ioi (0 : ℝ)),
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          let Q := openCube (0 : Vec d) 3
          ∀ (adjoint : Bool) (f : KilledBoundedLoad Q) (g : Fin k → KilledBoundedLoad Q)
            (a : ℝ) (ha : 0 < a), a ≤ 1 → ∀ r : ℕ,
            let U (nu : Ioi (0 : ℝ)) (j : ShellSequence d) := toL2
              (killedIteratedResolventOnSamples ⟨hγ, hγ₀.trans hcap⟩
                (if adjoint then ShellField.negateSequence j else j) 0 3 nu lam f
                (List.ofFn fun i => (l i, g i)))
            let A (j : ShellSequence d) := ⨆ i : Fin (2 ^ r), ENNReal.ofReal
              ‖U (closedMeshViscosity a ha r (i.1 + 1)) j - U (closedMeshViscosity a ha r i) j‖
            AEMeasurable A P.toMeasure ∧
            (∫⁻ j, A j ∂P.toMeasure) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ (-(r : ℝ) / 4) * a ^ (strongRateExponent d κ / 2)) *
                (eLpNorm f.1 ∞ (volume.restrict Q) * ∏ i : Fin k,
                  eLpNorm (g i).1 ∞ (volume.restrict Q)) := by
  intro κ hκ
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨γ₀, hγ₀, hcap, hrate⟩ := h_strong d cstar hd hcstar κ hκ
  refine ⟨γ₀, hγ₀, hcap, ?_⟩
  intro γ hγ hsmall k lam l
  obtain ⟨C, hC, h⟩ := hrate γ hγ hsmall k lam l
  let Q := openCube (0 : Vec d) 3
  let D := ((k + 1 : ℕ) : ℝ) * Real.sqrt (volume.real Q) *
    ((lam : ℝ)⁻¹ * ∏ i : Fin k, (l i : ℝ)⁻¹) / 4
  have hD : 0 ≤ D := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (mul_nonneg (inv_nonneg.mpr lam.property.le)
          (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (l i).property.le))
    · norm_num
  refine ⟨Real.sqrt ((D + 1) * C), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro P hP Q' adjoint f g a ha ha₁ r U A
  let μ := P.toMeasure
  let F (i : Fin (2 ^ r)) (j : ShellSequence d) := ENNReal.ofReal
    ‖U (closedMeshViscosity a ha r (i.1 + 1)) j - U (closedMeshViscosity a ha r i) j‖
  let K := eLpNorm f.1 ∞ (volume.restrict Q') * ∏ i : Fin k, eLpNorm (g i).1 ∞ (volume.restrict Q')
  let β := strongRateExponent d κ
  have hβ : 0 ≤ β := div_nonneg hκ.1.le (by positivity)
  have hsingle (i : Fin (2 ^ r)) : AEMeasurable (F i) μ ∧
      (∫⁻ j, F i j ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal (C * a ^ β) * K := by
    have hh := h P hP adjoint f g (closedMeshViscosity a ha r i)
      (closedMeshViscosity a ha r (i.1 + 1)) (closedMeshViscosity_mono a ha r i.1.le_succ)
      ((closedMeshViscosity_mem a ha r _ i.isLt).2.trans ha₁)
    let diff (j : ShellSequence d) :=
      ‖U (closedMeshViscosity a ha r i) j - U (closedMeshViscosity a ha r (i.1 + 1)) j‖
    change AEMeasurable diff μ ∧ eLpNorm diff 2 μ ≤ _ at hh
    have he (j) : ‖diff j‖ₑ = F i j := by
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _)]
      exact congrArg ENNReal.ofReal (norm_sub_rev _ _)
    refine ⟨hh.1.enorm.congr (Eventually.of_forall he), ?_⟩
    have hple := Real.rpow_le_rpow (closedMeshViscosity a ha r (i.1 + 1)).property.le
      (closedMeshViscosity_mem a ha r _ i.isLt).2 hβ
    have hb := hh.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hh.1.aestronglyMeasurable] at hb
    simp only [he, ENNReal.toReal_ofNat, one_div] at hb
    apply hb.trans
    have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hple hC.le)
    rw [mul_assoc]
    exact mul_le_mul' hc le_rfl
  have hA : AEMeasurable A μ := by
    simpa only [iSup_apply] using (AEMeasurable.iSup fun i => (hsingle i).1)
  refine ⟨hA, ?_⟩
  have h₁ : (∫⁻ j, A j ∂μ) ≤ ENNReal.ofReal ((D + 1) * K.toReal) * (2 : ℝ≥0∞) ^ (-(r : ℝ)) := by
    let G := ENNReal.ofReal ((D + 1) * K.toReal) * (2 : ℝ≥0∞) ^ (-(r : ℝ))
    have hG : ∀ j, A j ≤ G := by
      intro j
      apply iSup_le
      intro i
      classical
      let j' := if adjoint then ShellField.negateSequence j else j
      by_cases hj : j' ∈ OmegaReg d γ
      · let tail := List.ofFn fun i => (l i, g i)
        have hdet := closedMesh_l2_deterministic ⟨hγ, hsmall.trans hcap⟩ ⟨j', hj⟩
          0 3 lam f tail a ha r i
        have he := closed_mesh_l2_const_factor lam l f g
        simp only [← ENNReal.toReal_prod, ← ENNReal.toReal_mul] at he
        have hh : ((tail.length + 1 : ℕ) : ℝ) * Real.sqrt (volume.real Q) *
            (1 / 4 * (2 : ℝ) ^ (-(r : ℝ))) *
            (((lam, f) :: tail).map fun p => (eLpNorm p.2.1 ∞
              (volume.restrict Q)).toReal / (p.1 : ℝ)).prod =
              D * K.toReal * (2 : ℝ) ^ (-(r : ℝ)) := by
          calc
            _ = (((tail.length + 1 : ℕ) : ℝ) * Real.sqrt (volume.real Q) *
                (((lam, f) :: tail).map fun p => (eLpNorm p.2.1 ∞
                  (volume.restrict Q)).toReal / (p.1 : ℝ)).prod) *
                    (1 / 4 * (2 : ℝ) ^ (-(r : ℝ))) := by ring
            _ = _ := by
              rw [he]
              dsimp only [D]
              ring
        change _ ≤ _ at hdet
        rw [hh] at hdet
        have hu (nu : Ioi (0 : ℝ)) : U nu j =
            toL2 (killedIteratedResolvent ⟨hγ, hsmall.trans hcap⟩ ⟨j', hj⟩
              (0 : Vec d) 3 nu lam f tail) := by
          simp only [U, killedIteratedResolventOnSamples, killedExtendRegular, ← show
            j' = (if adjoint then ShellField.negateSequence j else j) from rfl, dite_eq_left hj, tail]
        change F i j ≤ _
        dsimp only [F]
        have hGr : G = ENNReal.ofReal (((D + 1) * K.toReal) * (2 : ℝ) ^ (-(r : ℝ))) := by
          dsimp only [G]
          rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) ENNReal.toReal_nonneg),
            ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
        rw [hu, hu, hGr]
        exact ENNReal.ofReal_le_ofReal (hdet.trans (by gcongr; linarith))
      · have hu (nu : Ioi (0 : ℝ)) : U nu j = 0 := by
          simp only [U, killedIteratedResolventOnSamples, killedExtendRegular, ← show
            j' = (if adjoint then ShellField.negateSequence j else j) from rfl, dite_eq_right hj,
            map_zero]
        change F i j ≤ _
        simp only [F, hu, sub_self, norm_zero, ENNReal.ofReal_zero, zero_le]
    exact (lintegral_mono hG).trans_eq (by simp only [lintegral_const, measure_univ, mul_one, G])
  have h₂ := closed_lintegral_finSup_le_moment μ F (fun i => (hsingle i).1)
    (p := 2) (by norm_num) _ (fun i => (hsingle i).2)
  change (∫⁻ j, A j ∂μ) ≤ _ at h₂
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, show (r : ℝ) * (2 : ℝ)⁻¹ = (r : ℝ) / 2 by ring] at h₂
  have hhK : K ≠ ⊤ := ENNReal.mul_ne_top f.2.eLpNorm_ne_top
    (ENNReal.prod_ne_top (fun i _ => (g i).2.eLpNorm_ne_top))
  have h₂' : (∫⁻ j, A j ∂μ) ≤
      (ENNReal.ofReal C * K) * (2 : ℝ≥0∞) ^ ((r : ℝ) / 2) * ENNReal.ofReal a ^ β := by
    apply h₂.trans_eq
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos ha]
    ac_rfl
  have h₁' : (∫⁻ j, A j ∂μ) ≤
      (ENNReal.ofReal (D + 1) * K) * (2 : ℝ≥0∞) ^ (-(r : ℝ)) := by
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hhK] at h₁
  apply (closed_mesh_l2_decay _ _ _ (ENNReal.ofReal a) β r h₁' h₂').trans_eq
  have he : ENNReal.ofReal (D + 1) * K * (ENNReal.ofReal C * K) =
      ENNReal.ofReal ((D + 1) * C) * K ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.rpow_two, pow_two]
    ac_rfl
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), one_div,
    ENNReal.rpow_rpow_inv (by norm_num : (2 : ℝ) ≠ 0)]
  have hCdet : 0 ≤ (D + 1) * C := mul_nonneg (by linarith) hC.le
  change _ = ENNReal.ofReal (Real.sqrt ((D + 1) * C) * (2 : ℝ) ^ (-(r : ℝ) / 4) *
    a ^ (β / 2)) * K
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_mul (q := a ^ (β / 2)) (by positivity),
    ENNReal.ofReal_mul (q := (2 : ℝ) ^ (-(r : ℝ) / 4)) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hCdet (by norm_num),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_ofNat, one_div]
  ac_rfl

end SpontaneousStochasticity.Closed
