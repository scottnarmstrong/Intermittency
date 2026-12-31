module

public import SpontaneousStochasticity.Twoform.FormGraph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The square-root range at positive viscosity -/

public section

namespace SpontaneousStochasticity.Twoform

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent TopologicalSpace
open ZeroTraceSobolev Interfaces.Twoform
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {Q : Opens (Vec d)}

local notation "V" => ZeroTraceSobolev (Q : Set (Vec d))
local notation "G" => HilbertVectorL2 (Q : Set (Vec d))
local notation "P" => LoadPair (Q : Set (Vec d))
local notation "D" => TwoformDomain (Q : Set (Vec d))

private theorem twoform_energyAdjoint_eq_zero
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (F : P)
    (hF : twoform_energyAdjoint hQ K nu lam hlam F = 0) : F = 0 := by
  have ht (w : D) : inner ℝ F (twoform_domainInclusion w) = 0 := by
    have he := twoform_energyAdjoint_inner hQ K nu lam hlam F (twoform_energyLift hQ K nu lam w)
    rw [hF, inner_zero_left, twoform_energyInclusion_lift hQ K nu lam hlam] at he
    exact he.symm
  have hsnd : F.snd = 0 := by
    have he := ht (WithLp.toLp 2 ((0 : V), F.snd))
    rw [twoform_domainInclusion_apply, WithLp.prod_inner_apply] at he
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      map_zero, inner_zero_right, zero_add] at he
    exact inner_self_eq_zero.mp he
  have hfst : F.fst = 0 := by
    have hfLp := Lp.memLp F.fst
    have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict
      (hfLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    have hae := Q.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro phi hphi hcompact hsupport
      let w := H10Function.ofContDiff Q.isOpen hphi hcompact hsupport
      have he := ht (WithLp.toLp 2 (ofH10Function w, 0))
      rw [twoform_domainInclusion_apply, WithLp.prod_inner_apply] at he
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
        inner_zero_right, add_zero] at he
      rw [twoform_inner_value] at he
      change (∫ x in (Q : Set (Vec d)), (F.fst) x * phi x) = 0 at he
      have hset : (∫ x in (Q : Set (Vec d)), phi x • (F.fst) x) =
          ∫ x, phi x • (F.fst) x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h)), zero_smul]
      rw [← hset]
      change ∫ x in (Q : Set (Vec d)), phi x * (F.fst) x = 0
      simpa only [mul_comm (phi _)] using he)
    apply Lp.ext
    have haz : (F.fst : Vec d → ℝ) =ᵐ[volume.restrict (Q : Set (Vec d))] 0 :=
      (ae_restrict_iff' Q.isOpen.measurableSet).2 hae
    exact haz.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Q : Set (Vec d)))).symm
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

private theorem twoform_root_injective
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (K : G →L[ℝ] G)
    (nu : {r : ℝ // 0 < r}) (lam : ℝ) (hlam : 0 < lam) (S : P →L[ℝ] P)
    (hS : isPositiveSquareRoot (twoform_energyOperator hQ K nu lam hlam) S) :
    Function.Injective S := by
  intro X Y hXY
  let F := X - Y
  have hF : S F = 0 := by rw [show F = X - Y from rfl, map_sub, hXY, sub_self]
  have hB : twoform_energyOperator hQ K nu lam hlam F = 0 := by
    rw [← hS.2, ContinuousLinearMap.comp_apply, hF, map_zero]
  have hh := twoform_energyAdjoint_inner hQ K nu lam hlam F
    (twoform_energyAdjoint hQ K nu lam hlam F)
  change _ = inner ℝ F (twoform_energyOperator hQ K nu lam hlam F) at hh
  rw [hB, inner_zero_right] at hh
  exact sub_eq_zero.mp (twoform_energyAdjoint_eq_zero hQ K nu lam hlam F (inner_self_eq_zero.mp hh))

/-- The positive-viscosity square-root range is exactly the form domain in
the two scalar (L^2) spaces, and each lift has squared norm equal to the form. -/
theorem twoform_squareRoot_range
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d))) (nu : {r : ℝ // 0 < r})
    (lam : ℝ) (hlam : 0 < lam) (S : P →L[ℝ] P)
    (hS : isPositiveSquareRoot
      (twoform_energyOperator hQ (twoform_streamMultiplier hg j hQ) nu lam hlam) S) (X : P) :
    (X ∈ Set.range S ↔ ∃ v : H10Function (Q : Set (Vec d)),
      v.toH1Function.toScalarL2 = X.ofLp.1) ∧
      ∀ Y : P, S Y = X → loadsForm hg j nu lam X = ENNReal.ofReal (‖Y‖ ^ 2) := by
  let K := twoform_streamMultiplier hg j hQ
  let B := twoform_energyOperator hQ K nu lam hlam
  have hconj := twoform_loadsForm_conjugate hg j hQ nu lam hlam X
  have hpos : B.IsPositive := by
    change (twoform_energyOperator hQ (twoform_streamMultiplier hg j hQ) nu lam hlam).IsPositive
    have hsa : S.adjoint = S := hS.1.isSelfAdjoint
    have hh := ContinuousLinearMap.isPositive_self_comp_adjoint S
    rw [hsa] at hh
    exact hS.2 ▸ hh
  have hleg := legendreStmt_cond P B hpos S hS X
  have he := hconj.trans hleg
  have hfin : X ∈ Set.range S ↔ loadsForm hg j nu lam X ≠ ⊤ := by
    constructor
    · rintro ⟨Y, hY⟩ htop
      rw [htop, EReal.coe_ennreal_top] at he
      have hle : sInf {a : EReal | ∃ Z : P, S Z = X ∧ a = ((‖Z‖ ^ 2 : ℝ) : EReal)} ≤
          ((‖Y‖ ^ 2 : ℝ) : EReal) := sInf_le ⟨Y, hY, rfl⟩
      rw [← he] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    · intro hf
      by_contra hn
      have hset : {a : EReal | ∃ Z : P, S Z = X ∧ a = ((‖Z‖ ^ 2 : ℝ) : EReal)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro _ ⟨Y, hY, _⟩
        exact hn ⟨Y, hY⟩
      rw [hset, sInf_empty, ← EReal.coe_ennreal_top] at he
      exact hf (EReal.coe_ennreal_injective he)
  constructor
  · rw [hfin, ← twoform_mem_range_energyInclusion_iff hQ K nu lam hlam]
    constructor
    · intro hfin
      by_contra hn
      exact hfin (twoform_loadsForm_off_domain hg j nu lam X (fun h => hn
        ((twoform_mem_range_energyInclusion_iff hQ K nu lam hlam X).2 h)))
    · rintro ⟨Y, rfl⟩
      rw [twoform_loadsForm_energyInclusion hg j hQ nu lam hlam]
      exact ENNReal.ofReal_ne_top
  · intro Y hY
    have hU := twoform_root_injective hQ K nu lam hlam S hS
    have hs : sInf {a : EReal | ∃ Z : P, S Z = X ∧ a = ((‖Z‖ ^ 2 : ℝ) : EReal)} =
        ((‖Y‖ ^ 2 : ℝ) : EReal) := by
      have hmem : ((‖Y‖ ^ 2 : ℝ) : EReal) ∈ {a : EReal | ∃ Z : P,
          S Z = X ∧ a = ((‖Z‖ ^ 2 : ℝ) : EReal)} := ⟨Y, hY, rfl⟩
      apply le_antisymm (sInf_le hmem)
      apply le_sInf
      rintro _ ⟨Z, hZ, rfl⟩
      rw [hU (hY.trans hZ.symm)]
    rw [hs, ← max_eq_left (sq_nonneg ‖Y‖), ← EReal.coe_ennreal_ofReal] at he
    exact EReal.coe_ennreal_injective he

end SpontaneousStochasticity.Twoform
