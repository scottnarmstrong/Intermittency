module

public import SpontaneousStochasticity.Twoform.Adjoint

/-! # The two-load operator and its dependence on the two signed resolvents -/

public section

namespace SpontaneousStochasticity.Twoform

open Homogenization Filter MeasureTheory Resolvent
open DivergenceFormProcess.Form.ZeroTraceSobolev
open Interfaces.Twoform Interfaces.Occupation Interfaces.Closed
open scoped Topology

variable {d : ℕ} {Q : Set (Vec d)}

local notation "H" => ScalarL2 Q
local notation "P" => LoadPair Q

/-- The two components of the bounded operator in the source formula. -/
theorem twoform_operator_apply (lam : ℝ) (R S : H →L[ℝ] H) (F : P) :
    twoLoadOperator lam R S F =
      WithLp.toLp 2 ((1 / 2 : ℝ) • (R (F.fst + F.snd) + S (F.fst - F.snd)),
        lam⁻¹ • F.snd - (1 / 2 : ℝ) • (R (F.fst + F.snd) - S (F.fst - F.snd))) := by
  simp only [twoLoadOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, add_apply, sub_apply]
  rfl

private theorem twoform_operator_difference (lam : ℝ) (R₁ R₂ S₁ S₂ : H →L[ℝ] H) (F : P) :
    (twoLoadOperator lam R₁ S₁ - twoLoadOperator lam R₂ S₂) F =
      let a := (R₁ - R₂) (F.fst + F.snd)
      let b := (S₁ - S₂) (F.fst - F.snd)
      WithLp.toLp 2 ((1 / 2 : ℝ) • (a + b), -(1 / 2 : ℝ) • (a - b)) := by
  rw [sub_apply, twoform_operator_apply, twoform_operator_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (1 / 2 : ℝ) • (R₁ _ + S₁ _) - (1 / 2 : ℝ) • (R₂ _ + S₂ _) =
      (1 / 2 : ℝ) • ((R₁ _ - R₂ _) + (S₁ _ - S₂ _))
    rw [← smul_sub]
    congr 1
    abel
  · change lam⁻¹ • F.snd - (1 / 2 : ℝ) • (R₁ _ - S₁ _) -
        (lam⁻¹ • F.snd - (1 / 2 : ℝ) • (R₂ _ - S₂ _)) =
      -(1 / 2 : ℝ) • ((R₁ _ - R₂ _) - (S₁ _ - S₂ _))
    simp only [neg_smul, smul_sub]
    abel

/-- The norm comparison for two choices of forward and reversed resolvents. -/
theorem twoform_operator_norm_sub_le (lam : ℝ) (R₁ R₂ S₁ S₂ : H →L[ℝ] H) :
    ‖twoLoadOperator lam R₁ S₁ - twoLoadOperator lam R₂ S₂‖ ≤
      ‖R₁ - R₂‖ + ‖S₁ - S₂‖ := by
  let c := ‖R₁ - R₂‖ + ‖S₁ - S₂‖
  have hc : 0 ≤ c := add_nonneg (norm_nonneg _) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro F
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  have ha : ‖(R₁ - R₂) (F.fst + F.snd)‖ ≤ c * ‖F.fst + F.snd‖ :=
    ((R₁ - R₂).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
  have hb : ‖(S₁ - S₂) (F.fst - F.snd)‖ ≤ c * ‖F.fst - F.snd‖ :=
    ((S₁ - S₂).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _))
  have ha2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr ha
  have hb2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr hb
  have hs := parallelogram_law_with_norm ℝ ((R₁ - R₂) (F.fst + F.snd))
    ((S₁ - S₂) (F.fst - F.snd))
  have hF := parallelogram_law_with_norm ℝ F.fst F.snd
  rw [twoform_operator_difference, WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ = (‖(R₁ - R₂) (F.fst + F.snd)‖ ^ 2 + ‖(S₁ - S₂) (F.fst - F.snd)‖ ^ 2) / 2 := by
      rw [mul_pow, mul_pow]
      linarith only [hs]
    _ ≤ ((c * ‖F.fst + F.snd‖) ^ 2 + (c * ‖F.fst - F.snd‖) ^ 2) / 2 :=
      div_le_div_of_nonneg_right (add_le_add ha2 hb2) (by norm_num)
    _ = _ := by
      rw [mul_pow, mul_pow, ← mul_add, hF, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      ring

/-- Applying the two-load formula is continuous along pointwise convergence
of the forward and reversed resolvents. -/
theorem twoform_operator_tendsto {ι : Type*} {l : Filter ι} (lam : ℝ)
    (Rpos Spos : ι → H →L[ℝ] H) (R S : H →L[ℝ] H)
    (hR : ∀ f, Tendsto (fun n => Rpos n f) l (𝓝 (R f)))
    (hS : ∀ f, Tendsto (fun n => Spos n f) l (𝓝 (S f))) (F : P) :
    Tendsto (fun n => twoLoadOperator lam (Rpos n) (Spos n) F) l
      (𝓝 (twoLoadOperator lam R S F)) := by
  simp only [twoform_operator_apply]
  have hp := hR (F.fst + F.snd)
  have hm := hS (F.fst - F.snd)
  have hv := (hp.add hm).const_smul (1 / 2 : ℝ)
  have hh := (hp.sub hm).const_smul (1 / 2 : ℝ)
  have hc : Tendsto (fun _ : ι => lam⁻¹ • F.snd) l (𝓝 (lam⁻¹ • F.snd)) := tendsto_const_nhds
  have hz := hc.sub hh
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.tendsto _).comp
    (hv.prodMk_nhds hz)

/-- For a viscous killed operator, its adjoint acts by the reversed stream. -/
theorem twoform_viscous_adjoint_apply [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (M : ℕ+)
    (lam : ℝ) (hlam : 0 < lam) (nu : {r : ℝ // 0 < r})
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)))
    (hR : isViscousKilledOperator hg j M lam hlam.le nu R)
    (g : ScalarL2 (triadicCube d M : Set (Vec d))) :
    R.adjoint g = toL2 (killedResolvent hg (killedNegateSample j)
      0 ((3 : ℝ) ^ M.val) nu.property hlam.le g) := by
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left, hR]
  exact twoform_viscous_adjoint_pairing hg j 0 ((3 : ℝ) ^ M.val) nu ⟨lam, hlam⟩ f g

end SpontaneousStochasticity.Twoform
