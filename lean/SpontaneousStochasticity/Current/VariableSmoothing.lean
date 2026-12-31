module

public import SpontaneousStochasticity.Current.Mollification
public import SpontaneousStochasticity.Interfaces.Current
import SpontaneousStochasticity.Current.HolderPairing
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Current.TrialForm
import SpontaneousStochasticity.Current.CellFactorGrowth
public import SpontaneousStochasticity.Current.DyadicIndex

/-! # Mollification of the viscous gradient pairings at a viscosity-dependent scale -/

public section

namespace SpontaneousStochasticity.Current

open Algsuperdiff.Section4.Provider.Homogenization Algsuperdiff.Section4.Support Cellprob Filter Homogenization Interfaces Interfaces.Current Interfaces.Occupation Interfaces.Oplimit
open MeasureTheory Resolvent TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ}

/-- The Hölder and uniform error of canonical smooth tests, in the Euclidean norms
used by the gradient pairing. -/
theorem current_smoothed_test_error {G : Vec d → Vec d} (hG : Continuous G)
    {beta alpha K : ℝ} (hK : 0 ≤ K) (hbeta : 0 ≤ beta) (hba : beta < alpha)
    (hHolder : HolderSeminormBoundOn Set.univ alpha K G) {eps : ℝ} (heps : 0 < eps) :
    let D := convolutionVec ((current_bump eps).normed volume) G - G
    (∀ x, ‖HilbertVec.ofVec (D x)‖ ≤ ((d : ℝ) * K) * eps ^ alpha) ∧
    (∀ x y, ‖HilbertVec.ofVec (D x - D y)‖ ≤
      ((d : ℝ) * (2 * K)) * eps ^ (alpha - beta) * ‖HilbertVec.ofVec (x - y)‖ ^ beta) := by
  intro D
  obtain ⟨hsup, hosc⟩ :=
    current_convolutionVec_holder_error hG hK hbeta hba hHolder (current_bump eps)
  refine ⟨fun x => (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_, fun x y => ?_⟩
  · have hh := hsup x
    rw [current_bump_rOut heps] at hh
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg d)
  · have hh := hosc x (Set.mem_univ _) y (Set.mem_univ _)
    rw [current_bump_rOut heps] at hh
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
    calc
      _ ≤ (d : ℝ) * (2 * K * eps ^ (alpha - beta) * ‖x - y‖ ^ beta) :=
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ ≤ _ := by
        simp only [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (HilbertVec.norm_le_norm_ofVec _) hbeta)
          (by positivity)

/-- The residual of a uniformly bounded-energy sequence vanishes at zero viscosity. -/
theorem current_trial_residual_tendsto_zero {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : ℕ → {r : ℝ // 0 < r}) (hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0))
    (trial : ℕ → DirichletTrial Q) {B : ℝ≥0∞} (hB : B < ⊤)
    (henergy : ∀ n, currentEnergy hg j (nu n) (trial n).1.toH1Function (trial n).2 ≤ B) :
    Tendsto (fun n => eLpNorm (currentResidual hg j (trial n).1.toH1Function (trial n).2)
      2 (volume.restrict (Q : Set (Vec d)))) atTop (𝓝 0) := by
  let r n := eLpNorm (currentResidual hg j (trial n).1.toH1Function (trial n).2)
    2 (volume.restrict (Q : Set (Vec d)))
  have hsq (n : ℕ) : r n ^ 2 ≤ ENNReal.ofReal (nu n).1 * B :=
    (current_trial_residual_sq_le hg j (nu n) _ _).trans (mul_le_mul_right (henergy n) _)
  have hc : Tendsto (fun n => ENNReal.ofReal (nu n).1 * B) atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnu
    rw [ENNReal.ofReal_zero] at hh
    simpa only [Function.comp_def, zero_mul] using ENNReal.Tendsto.mul_const hh (Or.inr hB.ne)
  have hs : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) hsq
  have hh := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hs
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_def, ← ENNReal.rpow_natCast_mul]
  norm_num [r]

/-- The Hölder estimate on one dyadic interval bounds the smoothing error
for the actual trial, including its source norm. -/
theorem current_viscous_smoothing_bound {gamma : ℝ} [NeZero d]
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (reverse : Bool) (M : ℕ+) {A : Set (ShellSequence d)}
    (hcell : isCurrentsCellEvent hg M A) (hj : j.1 ∈ A)
    {beta alpha K : ℝ} (hβ : 5 * gamma / 8 < beta) (hβ1 : beta ≤ 1) (hβα : beta < alpha)
    (hK : 0 ≤ K) {G : Vec d → Vec d}
    (hG : Continuous G) (hGc : HasCompactSupport G) (hHolder : HolderSeminormBoundOn Set.univ alpha K G) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let sample := if reverse then killedNegateSample j else j
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (nu : {r : ℝ // 0 < r}), nu.1 ≤ 1 → ∀ (trial : DirichletTrial Q) (B : ℝ≥0∞), B < ⊤ →
      currentEnergy hg sample nu trial.1.toH1Function trial.2 ≤ B →
      ∀ eps > 0, eps ≤ 1 →
      let P (F : Vec d → Vec d) := ∫ x in (Q : Set (Vec d)), vecDot (trial.1.toH1Function.grad x) (F x)
      |P (convolutionVec ((current_bump eps).normed volume) G) - P G| ≤
        C * (Real.sqrt B.toReal + ‖trial.2.1.2‖) *
          ((1 + (current_dyadic_index nu.1 : ℝ)) ^ 2 * eps ^ (alpha - beta)) := by
  intro Q sample
  obtain ⟨c, hc, hfac⟩ := current_cellFactor_growth hg M hcell j hj
  obtain ⟨C, hC, hpair⟩ := current_exists_gradient_pairing_bound (d := d) hg M hβ hβ1
  let a := (d : ℝ) * K
  let b := (d : ℝ) * (2 * K)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hβ0 : 0 ≤ beta := (by linarith only [hg.1] : 0 ≤ 5 * gamma / 8).trans hβ.le
  refine ⟨C * c * (a + b), by positivity, ?_⟩
  intro nu hnu trial B hB hE eps heps heps1 P
  let i := current_dyadic_index nu.1
  let scale := (1 + (i : ℝ)) ^ 2
  let F := convolutionVec ((current_bump eps).normed volume) G
  have ⟨hlo, hhi, _⟩ := current_dyadic_index_bounds nu.2 hnu
  have ⟨hfin, hroot, hscale⟩ := hfac i
  have hsm (k : Fin d) := current_convolutionVec_component_smooth hG hGc (current_bump eps) k
  obtain ⟨hsup, hosc⟩ := current_smoothed_test_error hG hK hβ0 hβα hHolder heps
  have heq : P F - P G = ∫ x in (Q : Set (Vec d)), vecDot (trial.1.toH1Function.grad x) ((F - G) x) :=
    current_gradient_pairing_sub trial.1.toH1Function _ _
      (fun k => (hsm k).1.continuous.memLp_of_hasCompactSupport (hsm k).2)
      (fun k => ((continuous_apply k).comp hG).memLp_of_hasCompactSupport
        (HasCompactSupport.comp_left hGc rfl))
  rw [heq]
  refine (hpair j reverse i hfin nu hlo hhi trial (F - G)
    ((continuous_pi fun k => (hsm k).1.continuous).sub hG).continuousOn
    (a * eps ^ alpha) (b * eps ^ (alpha - beta)) (by positivity)
    (by positivity) (fun x _ => hsup x) (fun x _ y _ => hosc x y)).trans ?_
  have henergy := Real.sqrt_le_sqrt (ENNReal.toReal_mono hB.ne hE)
  have hroot' := hroot.trans hscale
  have he : eps ^ alpha ≤ eps ^ (alpha - beta) :=
    Real.rpow_le_rpow_of_exponent_ge heps heps1 (sub_le_self _ hβ0)
  calc
    _ ≤ C * ((c * scale) * Real.sqrt B.toReal + (c * scale) * ‖trial.2.1.2‖) *
        (a * eps ^ (alpha - beta) + b * eps ^ (alpha - beta)) := by gcongr
    _ = _ := by dsimp only [scale, i]; ring

/-- Smoothing at any fixed positive power of viscosity preserves the viscous
gradient pairing in the limit, because the dyadic losses grow quadratically in depth. -/
theorem current_variable_smoothing_error {gamma : ℝ} [NeZero d]
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (reverse : Bool) (M : ℕ+) {A : Set (ShellSequence d)}
    (hcell : isCurrentsCellEvent hg M A) (hj : j.1 ∈ A)
    {beta alpha K delta : ℝ} (hβ : 5 * gamma / 8 < beta) (hβ1 : beta ≤ 1) (hβα : beta < alpha)
    (hK : 0 ≤ K) (hδ : 0 < delta) {G : Vec d → Vec d}
    (hG : Continuous G) (hGc : HasCompactSupport G) (hHolder : HolderSeminormBoundOn Set.univ alpha K G) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let sample := if reverse then killedNegateSample j else j
    ∀ (nu : ℕ → {r : ℝ // 0 < r}), Tendsto (fun n => (nu n).1) atTop (𝓝 0) →
    ∀ (trial : ℕ → DirichletTrial Q), ∀ (B : ℝ≥0∞) (W : ℝ), B < ⊤ → 0 ≤ W →
    (∀ n, currentEnergy hg sample (nu n) (trial n).1.toH1Function (trial n).2 ≤ B) →
    (∀ n, ‖(trial n).2.1.2‖ ≤ W) →
      let P (F : Vec d → Vec d) (n : ℕ) :=
        ∫ x in (Q : Set (Vec d)), vecDot ((trial n).1.toH1Function.grad x) (F x)
      Tendsto (fun n => P (convolutionVec ((current_bump ((nu n).1 ^ delta)).normed volume) G) n -
        P G n) atTop (𝓝 0) := by
  intro Q sample nu hnu trial B W hB _hW hE hw P
  obtain ⟨C, hC, hbound⟩ := current_viscous_smoothing_bound hg j reverse M hcell hj hβ hβ1 hβα hK hG hGc hHolder
  have hlim := (current_dyadic_loss_tendsto_zero nu hnu (mul_pos hδ (sub_pos.mpr hβα))).const_mul
    (C * (Real.sqrt B.toReal + W))
  rw [mul_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hnu.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have heps : 0 < (nu n).1 ^ delta := Real.rpow_pos_of_pos (nu n).2 _
  have heps1 : (nu n).1 ^ delta ≤ 1 := Real.rpow_le_one (nu n).2.le hn.le hδ.le
  have hh := hbound (nu n) hn.le (trial n) B hB (hE n) _ heps heps1
  rw [← Real.rpow_mul (nu n).2.le] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hw n)) hC)
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (nu n).2.le _)))

end SpontaneousStochasticity.Current
