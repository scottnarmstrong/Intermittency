module

public import SpontaneousStochasticity.Smoothrate.ViscousOperator
import SpontaneousStochasticity.Smoothrate.PairingCalculus

/-! # Transfer of the operator rate to every positive discount -/

public section

namespace SpontaneousStochasticity.Smoothrate

open Homogenization MeasureTheory Resolvent Set Filter
open Interfaces.Closed
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped Topology

private theorem strong_operator_mul {X J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {L : Filter J}
    {T U : J → X →L[ℝ] X} {R S : X →L[ℝ] X} {C : ℝ}
    (hT : ∀ f, Tendsto (fun i => T i f) L (𝓝 (R f)))
    (hU : ∀ f, Tendsto (fun i => U i f) L (𝓝 (S f)))
    (hC : ∀ i, ‖T i‖ ≤ C) (f : X) :
    Tendsto (fun i => (T i * U i) f) L (𝓝 ((R * S) f)) := by
  have hd : Tendsto (fun i => T i (U i f - S f)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun i => (T i).le_of_opNorm_le (hC i) _)
    simpa only [sub_self, norm_zero, mul_zero] using
      ((hU f).sub (tendsto_const_nhds (x := S f))).norm.const_mul C
  have ht := hd.add (hT (S f))
  change Tendsto (fun i => T i (U i f)) L (𝓝 (R (S f)))
  simpa only [map_sub, sub_add_cancel, zero_add] using ht

private theorem operator_discount_factorization {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T U R S : X →L[ℝ] X) (c : ℝ)
    (hT : T = U + c • (T * U)) (hS : S = R + c • (R * S)) :
    T - S = (1 + c • T) * (U - R) * (1 + c • S) := by
  have hleft : (1 + c • T) * U = T := by
    rw [add_mul, one_mul, smul_mul_assoc, ← hT]
  have hright : R * (1 + c • S) = S := by
    rw [mul_add, mul_one, mul_smul_comm, ← hS]
  symm
  calc
    _ = ((1 + c • T) * U) * (1 + c • S) - (1 + c • T) * (R * (1 + c • S)) := by
      rw [mul_sub, sub_mul, mul_assoc ((1 : X →L[ℝ] X) + c • T) R]
    _ = T - S := by
      rw [hleft, hright, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      abel

private theorem norm_operator_discount_factor {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X) (c : ℝ)
    {B : ℝ} (hT : ‖T‖ ≤ B) :
    ‖1 + c • T‖ ≤ 1 + |c| * B := by
  calc
    _ ≤ ‖(1 : X →L[ℝ] X)‖ + ‖c • T‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ContinuousLinearMap.norm_id_le
        (mul_le_mul_of_nonneg_left hT (abs_nonneg _))

/-- The factorization in lines 602–606 and the resulting transfer bound.
The proof also obtains the norm bound at viscosity zero by strong convergence. -/
theorem smoothrate_discount_transfer {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (lam : Ioi (0 : ℝ))
    (R S : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r))
    (hR : isStrongKilledResolventLimit hg j z r ⟨1, one_pos⟩ R)
    (hS : isStrongKilledResolventLimit hg j z r lam S)
    (nu : Ioi (0 : ℝ)) :
    let T := smoothrateViscousOperator hg j z r nu lam
    let U := smoothrateViscousOperator hg j z r nu ⟨1, one_pos⟩
    let c := 1 - (lam : ℝ)
    T - S = (1 + c • T) * (U - R) * (1 + c • S) ∧
      ‖1 + c • T‖ ≤ 1 + |c| * (lam : ℝ)⁻¹ ∧
      ‖1 + c • S‖ ≤ 1 + |c| * (lam : ℝ)⁻¹ ∧
      ‖T - S‖ ≤ (1 + |c| * (lam : ℝ)⁻¹) ^ 2 * ‖U - R‖ := by
  intro T U c
  let X := ScalarL2 (openCube z r)
  let lam₁ : Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let L : Filter (Ioi (0 : ℝ)) := comap Subtype.val (𝓝[>] (0 : ℝ))
  have : L.NeBot := operator_viscosity_filter_neBot
  let Tν := fun t => smoothrateViscousOperator hg j z r t lam
  let Uν := fun t => smoothrateViscousOperator hg j z r t lam₁
  have hTν (f : X) : Tendsto (fun t => Tν t f) L (𝓝 (S f)) := by
    simpa only [Tν, smoothrateViscousOperator_apply] using hS f
  have hUν (f : X) : Tendsto (fun t => Uν t f) L (𝓝 (R f)) := by
    simpa only [Uν, smoothrateViscousOperator_apply] using hR f
  have hUnorm (t) : ‖Uν t‖ ≤ 1 := by
    simpa only [Uν, lam₁, inv_one] using norm_smoothrateViscousOperator_le hg j z r t lam₁
  have hTnorm (t) : ‖Tν t‖ ≤ (lam : ℝ)⁻¹ :=
    norm_smoothrateViscousOperator_le hg j z r t lam
  have hleft : T = U + c • (T * U) := by
    have h := smoothrateViscousOperator_discount hg j z r nu lam lam₁
    have h' : U = T + (-c) • (T * U) := by
      rw [show -c = (lam : ℝ) - 1 by dsimp only [c]; ring]
      exact h
    have hn : (-c) • (T * U) = -(c • (T * U)) := neg_smul c (T * U)
    calc
      T = (T + (-c) • (T * U)) + c • (T * U) := by rw [hn]; abel
      _ = _ := congrArg (· + c • (T * U)) h'.symm
  have hright : S = R + c • (R * S) := by
    ext f : 1
    have hprod := strong_operator_mul hUν hTν hUnorm f
    have h := (hUν f).add (hprod.const_smul c)
    have hEq : (fun t => Tν t f) = fun t => Uν t f + c • (Uν t * Tν t) f := by
      funext t
      have he := smoothrateViscousOperator_discount hg j z r t lam₁ lam
      exact congrArg (fun A : X →L[ℝ] X => A f) he
    exact tendsto_nhds_unique (hTν f) (hEq ▸ h)
  have he := operator_discount_factorization T U R S c hleft hright
  have hSNorm : ‖S‖ ≤ (lam : ℝ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr lam.property.le) fun f =>
      le_of_tendsto (hTν f).norm (Eventually.of_forall fun t => ?_)
    exact (Tν t).le_of_opNorm_le (hTnorm t) f
  have hFT := norm_operator_discount_factor T c (hTnorm nu)
  have hFS := norm_operator_discount_factor S c hSNorm
  refine ⟨he, hFT, hFS, ?_⟩
  rw [he]
  calc
    _ ≤ (‖1 + c • T‖ * ‖U - R‖) * ‖1 + c • S‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((1 + |c| * (lam : ℝ)⁻¹) * ‖U - R‖) * (1 + |c| * (lam : ℝ)⁻¹) := by
      have hnonneg : 0 ≤ 1 + |c| * (lam : ℝ)⁻¹ := (norm_nonneg _).trans hFT
      exact mul_le_mul (mul_le_mul_of_nonneg_right hFT (norm_nonneg _)) hFS
        (norm_nonneg _) (mul_nonneg hnonneg (norm_nonneg _))
    _ = _ := by ring

end SpontaneousStochasticity.Smoothrate
