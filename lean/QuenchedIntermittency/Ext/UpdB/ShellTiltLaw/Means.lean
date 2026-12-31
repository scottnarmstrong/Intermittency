module

public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.MeanField
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Law
import AnomalousScaling.Exports.ABKInputsP3
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field

/-! # The means of the tilted shells

Step D4 of `sections/13-bshells.tex`. The mean `F_k` of the shell `k` under the tilted law `P̃` is the
scaled mean field of the single-shell tilt for the tilted scales, and zero for the others; the
centred part `r_k = 𝐣_k - F_k` is a shell. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling AnomalousScaling.Root
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent (scaledField scaledField_apply)
open QuenchedIntermittency.ShellGrowth
open scoped ENNReal

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The difference `𝐣 - f` of two shells; the centred part `r_k` is `subShell (ω k) (F k)`. -/
@[expose] noncomputable def subShell (j f : ShellField d) : ShellField d :=
  shellOfEntries (fun x ↦ j x - f x)
    (fun a b ↦ by
      have h (g : ShellField d) : ContDiff ℝ 2 fun x ↦ g x a b :=
        contDiff_pi.1 (contDiff_pi.1 g.contDiff_two a) b
      exact (h j).sub (h f))
    fun x a b ↦ by simp only [Matrix.sub_apply, j.skew_entry x a b, f.skew_entry x a b]; ring

@[simp] theorem subShell_apply (j f : ShellField d) (x : Vec d) : subShell j f x = j x - f x := rfl

variable {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

/-- The law of each normalized shell under `P̃`: the single-shell tilt for `k ∈ S`, and the tilt by no
site, which is the law of the shell zero, for `k ∉ S`. -/
theorem map_normalizedCoord_stackTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (S : Finset ℤ) (k : ℤ) :
    (stackTilt M β Z A S).map (fun ω ↦ normalizedShell M.gamma k 0 (ω k)) =
      shellTilt M β (if k ∈ S then Z else ∅) A := by
  obtain ⟨-, -, h1, h2⟩ := stackTilt_spec hs hA hβ hβ₁ S
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, h1 k hk]
  · rw [ite_eq_right hk, shellTilt_empty, ← map_normalizedShell M k 0, ← h2 k hk,
      Measure.map_map (measurable_normalizedShell _ _ _) (measurable_pi_apply k)]
    rfl

/-- A shell is the scaling of its normalization. -/
theorem scaledField_normalizedShell (γ : ℝ) (k : ℤ) (j : ShellField d) :
    scaledField γ k 0 (normalizedShell γ k 0 j) = j :=
  ShellField.ext fun x ↦ (scaledField_apply _ _ _ _ _).trans (eq_smul_normalizedShell γ k 0 j x).symm

theorem memLp_entry_shellTilt (hs : PointRangeDependence M)
    (hA : ∀ z ∈ Z, IsTiltMatrix (A z)) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) (x : Vec d) (a b : Fin d) :
    Integrable (fun j : ShellField d ↦ j x a b) (shellTilt M β Z A) :=
  integrable_shellTilt hs hA hβ hβ₁ (memLp_two_of_exp_sq
    ((measurable_eval_fieldSigma (Set.mem_univ x) a b).mono (fieldSigma_le _) le_rfl)
    (lintegral_exp_entry_sq_le M x a b)).1

/-- **The means of the tilted shells.** There is a universal constant `C₁` such that the means `F_k` of
the shells under `P̃` are shells; `F_k` is the scaled mean field of the single-shell tilt for `k ∈ S`,
so it vanishes off the scaled blocks and `|F_k| ≤ C₁ β 3^{γk}`; and `F_k = 0` for `k ∉ S`. -/
theorem exists_stackMean :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (d : ℕ) (M : ABKModel d), PointRangeDependence M →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ S : Finset ℤ,
      ∃ (f : ShellField d) (F : ℤ → ShellField d),
        (∀ x a b, f x a b = ∫ j : ShellField d, j x a b ∂shellTilt M β Z A) ∧
        (∀ x, (∀ z ∈ Z, x ∉ siteBlock z) → f x = 0) ∧ (∀ x, shellWeight 0 f x ≤ C₁ * β) ∧
        (∀ k ∈ S, F k = scaledField M.gamma k 0 f) ∧ (∀ k ∉ S, ∀ x, F k x = 0) ∧
        (∀ k x, (∀ z ∈ Z, ((3 : ℝ) ^ k)⁻¹ • x ∉ siteBlock z) → F k x = 0) ∧
        (∀ k x, matrixOperatorNorm (F k x) ≤ C₁ * β * (3 : ℝ) ^ (M.gamma * k)) ∧
        ∀ k x a b, Integrable (fun ω : ℤ → ShellField d ↦ ω k x a b) (stackTilt M β Z A S) ∧
          F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S := by
  classical
  obtain ⟨C₁, hC₁, hmean⟩ := exists_meanField
  refine ⟨C₁, hC₁, fun d M hs Z A hA β hβ hβ₁ S ↦ ?_⟩
  obtain ⟨f, hf, hf0, hfb⟩ := hmean d M hs Z A hA β hβ hβ₁
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ShellField d,
      F = fun k ↦ if k ∈ S then scaledField M.gamma k 0 f else subShell f f := ⟨_, rfl⟩
  have hF1 (k : ℤ) (hk : k ∈ S) : F k = scaledField M.gamma k 0 f := by simp only [hF, hk, ite_true]
  have hF0 (k : ℤ) (hk : k ∉ S) (x : Vec d) : F k x = 0 := by
    simp only [hF, hk, ite_false, subShell_apply, sub_self]
  refine ⟨f, F, hf, hf0, hfb, hF1, hF0, fun k x hx ↦ ?_, fun k x ↦ ?_, fun k x a b ↦ ?_⟩
  · by_cases hk : k ∈ S
    · rw [hF1 k hk, scaledField_apply, sub_zero, hf0 _ hx, smul_zero]
    · exact hF0 k hk x
  · by_cases hk : k ∈ S
    · rw [hF1 k hk, scaledField_apply, matrixOperatorNorm_smul_real, abs_of_pos (by positivity),
        mul_comm]
      exact mul_le_mul_of_nonneg_right ((matrixOperatorNorm_le_shellWeight f _).trans (hfb _))
        (by positivity)
    · rw [hF0 k hk x, matrixOperatorNorm_zero]
      positivity
  · have hZ : ∀ z ∈ (if k ∈ S then Z else ∅), IsTiltMatrix (A z) := fun z hz ↦ hA z (by
      split_ifs at hz with h
      · exact hz
      · simp at hz)
    have hm := measurable_normalizedCoord M k
    have hlaw := map_normalizedCoord_stackTilt hs hA hβ hβ₁ S k
    have he : (fun ω : ℤ → ShellField d ↦ ω k x a b) = fun ω ↦ (3 : ℝ) ^ (M.gamma * k) *
        normalizedShell M.gamma k 0 (ω k) (((3 : ℝ) ^ k)⁻¹ • (x - 0)) a b := by
      funext ω
      rw [eq_smul_normalizedShell M.gamma k 0 (ω k) x]
      rfl
    have hi := memLp_entry_shellTilt hs hZ hβ hβ₁ (((3 : ℝ) ^ k)⁻¹ • (x - 0)) a b
    rw [← hlaw] at hi
    rw [he]
    refine ⟨(hi.comp_measurable hm).const_mul _, ?_⟩
    rw [integral_const_mul, ← integral_map (f := fun j : ShellField d ↦ j (((3 : ℝ) ^ k)⁻¹ • (x - 0)) a b)
      hm.aemeasurable hi.aestronglyMeasurable, hlaw]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk, hF1 k hk, scaledField_apply, ← hf]
      rfl
    · rw [ite_eq_right hk, hF0 k hk, shellTilt_empty, integral_entry, mul_zero]
      rfl

end QuenchedIntermittency.ShellTiltLaw
