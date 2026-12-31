module

public import SpontaneousStochasticity.Interfaces.Twoform
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Quadratic conjugacy for a bounded Hilbert-space inclusion -/

public section

namespace SpontaneousStochasticity.Twoform

open Interfaces.Twoform ContinuousLinearMap

private theorem twoform_abs_le_of_quadratic_bound {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 2 * t * a - (t * b) ^ 2 ≤ c) :
    |a| ≤ Real.sqrt c * b := by
  have hd : discrim (b ^ 2) (-2 * a) c ≤ 0 := by
    apply discrim_le_zero
    intro t
    calc
      0 ≤ c - (2 * t * a - (t * b) ^ 2) := sub_nonneg.mpr (h t)
      _ = b ^ 2 * (t * t) + (-2 * a) * t + c := by ring
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)).1
  rw [sq_abs, mul_pow, Real.sq_sqrt hc]
  simp only [discrim] at hd
  calc
    a ^ 2 = ((-2 * a) * (-2 * a)) / 4 := by ring
    _ ≤ c * b ^ 2 := by linarith only [hd, show 4 * b ^ 2 * c = 4 * (c * b ^ 2) by ring]

private theorem twoform_preimage_of_bound
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (J : K →L[ℝ] H) (X : H) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ F : H, |inner ℝ X F| ≤ c * ‖J.adjoint F‖) :
    ∃ Y : K, J Y = X ∧ ‖Y‖ ≤ c := by
  let A := J.adjoint.toLinearMap
  let f := (innerSL ℝ X).toLinearMap
  have hker : LinearMap.ker A ≤ LinearMap.ker f := by
    intro F hF
    have hz : J.adjoint F = 0 := hF
    have hbound := h F
    rw [hz, norm_zero, mul_zero] at hbound
    exact abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _))
  let g : LinearMap.range A →ₗ[ℝ] ℝ :=
    ((LinearMap.ker A).liftQ f hker).comp A.quotKerEquivRange.symm.toLinearMap
  have hg (F : H) (hF : A F ∈ LinearMap.range A) : g ⟨A F, hF⟩ = inner ℝ X F := by
    change (LinearMap.ker A).liftQ f hker (A.quotKerEquivRange.symm ⟨A F, hF⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let gC := g.mkContinuous c (by
    rintro ⟨w, F, rfl⟩
    change ‖g ⟨A F, LinearMap.mem_range_self A F⟩‖ ≤ c * ‖A F‖
    rw [hg, Real.norm_eq_abs]
    exact h F)
  obtain ⟨G, hG, hnorm⟩ := exists_extension_norm_eq (LinearMap.range A) gC
  let Y := (InnerProductSpace.toDual ℝ K).symm G
  refine ⟨Y, ext_inner_right ℝ (fun F => ?_), ?_⟩
  · rw [← adjoint_inner_right, InnerProductSpace.toDual_symm_apply]
    have hF : A F ∈ LinearMap.range A := LinearMap.mem_range_self A F
    exact (hG ⟨A F, hF⟩).trans (hg F hF)
  · rw [LinearIsometryEquiv.norm_map, hnorm]
    apply gC.opNorm_le_bound hc
    rintro ⟨w, F, rfl⟩
    change ‖g ⟨A F, LinearMap.mem_range_self A F⟩‖ ≤ c * ‖A F‖
    rw [hg, Real.norm_eq_abs]
    exact h F

/-- The quadratic dual of (JJ^*) is the infimum of squared norms of
preimages under (J). This allows different real Hilbert spaces as domain
and codomain and includes the case of a nonclosed range. -/
theorem twoform_conjugate_comp_adjoint
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (J : K →L[ℝ] H) (X : H) :
    twoLoadConjugate (J.comp J.adjoint) X = sInf {a : EReal |
      ∃ Y : K, J Y = X ∧ a = ((‖Y‖ ^ 2 : ℝ) : EReal)} := by
  let q := twoLoadConjugate (J.comp J.adjoint) X
  have hdiag (F : H) : inner ℝ F ((J.comp J.adjoint) F) = ‖J.adjoint F‖ ^ 2 := by
    rw [comp_apply, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
  have htest (F : H) : ((2 * inner ℝ F X - ‖J.adjoint F‖ ^ 2 : ℝ) : EReal) ≤ q := by
    rw [← hdiag]
    exact le_iSup (fun F : H =>
      ((2 * inner ℝ F X - inner ℝ F ((J.comp J.adjoint) F) : ℝ) : EReal)) F
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨Y, rfl, rfl⟩
    apply iSup_le
    intro F
    apply EReal.coe_le_coe_iff.mpr
    rw [hdiag, ← adjoint_inner_left]
    have he := norm_sub_sq_real (J.adjoint F) Y
    linarith only [he, sq_nonneg ‖J.adjoint F - Y‖]
  · by_cases htop : q = ⊤
    · change _ ≤ q
      rw [htop]
      exact le_top
    have h0 : 0 ≤ q := by
      simpa only [inner_zero_left, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        mul_zero, sub_zero, EReal.coe_zero] using htest (0 : H)
    have hc := EReal.toReal_nonneg h0
    have hbound (F : H) : |inner ℝ X F| ≤ Real.sqrt q.toReal * ‖J.adjoint F‖ := by
      apply twoform_abs_le_of_quadratic_bound (norm_nonneg _) hc
      intro t
      have hh := EReal.coe_le_coe_iff.mp ((htest (t • F)).trans (EReal.le_coe_toReal htop))
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        real_inner_comm X F] at hh
      calc
        2 * t * inner ℝ X F - (t * ‖J.adjoint F‖) ^ 2 =
          2 * (t * inner ℝ X F) - t ^ 2 * ‖J.adjoint F‖ ^ 2 := by ring
        _ ≤ q.toReal := hh
    obtain ⟨Y, hY, hn⟩ := twoform_preimage_of_bound J X (Real.sqrt q.toReal)
      (Real.sqrt_nonneg _) hbound
    have hmem : ((‖Y‖ ^ 2 : ℝ) : EReal) ∈ {a : EReal |
        ∃ V : K, J V = X ∧ a = ((‖V‖ ^ 2 : ℝ) : EReal)} := ⟨Y, hY, rfl⟩
    refine (sInf_le hmem).trans ?_
    have hsq := (sq_le_sq₀ (norm_nonneg Y) (Real.sqrt_nonneg q.toReal)).2 hn
    rw [Real.sq_sqrt hc] at hsq
    refine (EReal.coe_le_coe hsq).trans (EReal.coe_toReal_le ?_)
    exact ne_bot_of_le_ne_bot (by simp : (0 : EReal) ≠ ⊥) h0

/-- The source Legendre formula follows by taking the inclusion to be the
positive square root itself. -/
theorem legendreStmt_cond : legendreStmt := by
  intro H _ _ _ B _ S hS X
  have hself : S.adjoint = S := hS.1.isSelfAdjoint
  simpa only [hself, hS.2] using twoform_conjugate_comp_adjoint S X

end SpontaneousStochasticity.Twoform
