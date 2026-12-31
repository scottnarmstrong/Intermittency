module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
public import AnomalousScaling.Exports.CutoffP3
import QuenchedIntermittency.Separation.Background.Errors.Meas
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Response
import IntermittentField.Exponents.Joining.WindowB.Agree

/-!
# Pointwise locality of the variables of Lemma 10.1

`sections/08-separation.tex:22-24` and `sections/13-bshells.tex:124-163`. The size `M_k(V)` of a shell on an
open set `V` depends only on the values of the shell on `V`, and the variable `Z_i` depends only on the values
of the shells `k ≤ i - N` on the annulus `R_i`. These hold for every pair of samples in the convergence event,
which is preserved by a change of finitely many shells, so they apply to samples of different laws.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- A sample which differs from a sample in the convergence event at finitely many shells is in the
convergence event. -/
theorem lowerTailGood_of_eqOn_compl (I : Finset ℤ) {ω ω' : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (h : ∀ k ∉ I, ω' k = ω k) : Cutoff.LowerTailGood ω' := by
  classical
  induction I using Finset.induction_on generalizing ω with
  | empty => rwa [funext fun k ↦ h k (Finset.notMem_empty k)]
  | insert k J _ ih =>
    refine ih (Block.blk_lowerTailGood_update hω k (ω' k)) fun r hr ↦ ?_
    by_cases hrk : r = k
    · rw [hrk, Function.update_self]
    · rw [Function.update_of_ne hrk, h r (by simp [hrk, hr])]

/-- `M_k(V)`, for open `V`, depends only on the values of the shell on `V`. -/
theorem qib_countShellSup_congr (γ : ℝ) (k : ℤ) {V : Set (Vec d)} (hV : IsOpen V)
    {j j' : ShellField d} (h : ∀ x ∈ V, j x = j' x) :
    countShellSup γ k V j = countShellSup γ k V j' := by
  have h₁ : ∀ x ∈ V, ShellField.deriv j x = ShellField.deriv j' x := fun x hx ↦
    j'.deriv_unique ((j.hasFDerivAt x).congr_of_eventuallyEq
      (Filter.mem_of_superset (hV.mem_nhds hx) fun y hy ↦ (h y hy).symm))
  have h₂ : ∀ x ∈ V, ShellField.secondDeriv j x = ShellField.secondDeriv j' x := fun x hx ↦
    j'.secondDeriv_unique ((j.deriv_hasFDerivAt x).congr_of_eventuallyEq
      (Filter.mem_of_superset (hV.mem_nhds hx) fun y hy ↦ (h₁ y hy).symm))
  exact iSup_congr fun x ↦ iSup_congr fun hx ↦ by simp only [countShellSize, h x hx, h₁ x hx, h₂ x hx]

variable [NeZero d]

/-- `ℰ_s(x + □_l; a, σ)` depends only on the values of the field on `x + □_l`. -/
private theorem qib_homogErrorS_congr (s σ : ℝ) {x : Vec d} {l : ℤ} {a b : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (hab : Set.EqOn a b (cube x l)) :
    homogErrorS s 1 x l a σ = homogErrorS s 1 x l b σ := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
    ((compare_rotCube_one x l).symm ▸ ha)
  refine (homogError_eq hF ..).trans (homogError_eq (hF.trans ?_) ..).symm
  refine (ae_restrict_mem (measurableSet_openCubeSet _)).mono fun z hz ↦ ?_
  have hz' : matVecMul (1 : Mat d) (z + x) ∈ cube x l :=
    compare_rotCube_one x l ▸ ⟨z + x, ⟨z, hz, add_comm x z⟩, rfl⟩
  simp only [rigidPull, hab hz']

/-- Two samples in the convergence event whose shells `k ≤ i - N` agree on the annulus `R_i` have the
same `Z_i`. -/
theorem qib_countZS_congr (M : ABKModel d) {ω ω' : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) (hω' : Cutoff.LowerTailGood ω') {i : ℤ}
    (h : ∀ k ≤ i - qibN d, ∀ x ∈ qibAnn d i, ω k x = ω' k x) :
    countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 i =
      countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω' 0 i := by
  refine tsum_congr fun n ↦ congrArg _ (iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_)
  set k : ℤ := i - 1 - n
  have hyk : y ∈ cube y k := mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  have hk : k + qibN d < i := by
    refine (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 (lt_of_le_of_lt ?_
      ((hy.2.2.2 y hyk).trans_lt hy.2.2.1))
    rw [zpow_add₀ three_pos.ne', zpow_natCast, mul_comm, qibCd]
  have hsub : cube y k ⊆ qibAnn d i := fun z hz ↦ by
    have h := closure_cube_subset_of_mem_whitneyCentres qibCd_ge_hundred hy (subset_closure hz)
    simp only [sub_zero] at h
    exact h
  rw [qib_homogErrorS_congr qibS (sigmaBar M (k - 2))
    (coeffField_isUniformlyElliptic M.nu_pos (k - 2) ω (cube_isDomain y k).2.1) fun z hz ↦
      IntermittentField.exjwin_coeff_eq_of_cutoff hω hω' (k - 2) z fun r hr ↦
        h r (by omega) z (hsub hz)]

end QuenchedIntermittency.Separation
