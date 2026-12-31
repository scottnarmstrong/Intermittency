module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.Shell.Forcing
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.OneShell12.ForcingMeasurable
import AnomalousScaling.FirstOrder.OneShell3.Differences
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.FirstOrder.Shell.Whole
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.Cells
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# Splitting the outer forcings

The negative forcing norm of a shell difference has two centred terms and a term
quadratic in the shell size (AZ 13:377, 13:388–390). The same statement serves
both domains and the parent chain.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (normalizedL2On_congr_ae)
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Step 4's negative forcing estimate, with the solution responding to the two
copies used in the third term. The oscillation bound is the whole-domain one
when testing on the whole domain. -/
theorem oneShell_band_split_forcing (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (m k : ℤ), k ≤ m →
      ∀ σ : ℝ, 0 < σ → ∀ (J J' : ShellField d) (B : ℝ), 0 ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube x m)) J').toReal ≤ B →
      ∀ (u u' δ : H1Function (cube x m)),
      (δ.toFun =ᵐ[volume.restrict (cube x m)] (u - u').toFun) →
      ∀ (y : Vec d) (t : ℤ), cube y t ⊆ cube x m →
      ∀ A : ℝ, 0 ≤ A →
      ((y = x ∧ t = m ∧ foBbar s x m k δ.toFun ≤ ENNReal.ofReal A) ∨
        foB s x m k y t δ.toFun ≤ ENNReal.ofReal A) →
      foNegForcing σ y t (fun p ↦ partitionForcing J k x m u.toFun p -
        partitionForcing J' k x m u.toFun p) ≤
          foNegForcing σ y t (partitionForcing J k x m u.toFun) +
          foNegForcing σ y t (partitionForcing J' k x m u'.toFun) + C * B * A := by
  obtain ⟨Cw, hCw, HW⟩ := fo_shell_forcing_whole d hs hs2
  obtain ⟨Cc, hCc, HC⟩ := fo_shell_forcing_cube d hs hs2
  refine ⟨2 * (Cw + Cc), by positivity, ?_⟩
  intro x m k hk σ hσ J J' B hB hJs u u' δ hδ y t hsub A hA hosc
  let V := cube x m
  let U := cube y t
  let F := partitionForcing J k x m u.toFun
  let F' := partitionForcing J' k x m u.toFun
  let F'' := partitionForcing J' k x m u'.toFun
  let D := partitionForcing J' k x m δ.toFun
  have hL {w : H1Function V} (I : ShellField d) :
      MemVectorL2 U (partitionForcing I k x m w.toFun) :=
    chain_memVectorL2_forcing I k (isBox_cube y t).measurableSet hsub w.memL2
  have : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x m).ne
  have hδ' : δ.toFun =ᵐ[volume.restrict V] (fun p ↦ u.toFun p - u'.toFun p) := by
    simpa only [H1Function.sub_toFun] using hδ
  have hD : D =ᵐ[volume.restrict U] fun p ↦ F' p - F'' p := by
    refine ae_restrict_of_ae_restrict_of_subset hsub
      ((oneShell_forcing_congr J' k x m hδ').trans ?_)
    exact Filter.Eventually.of_forall (os3_partitionForcing_sub J' k x m
      (u.memL2.integrable one_le_two) (u'.memL2.integrable one_le_two))
  have hnorm : σ⁻¹ * normalizedL2On U (fun p ↦ vecNorm (D p)) ≤ (Cw + Cc) * B * A := by
    rcases hosc with ⟨rfl, rfl, hosc⟩ | hosc
    · have h := (HW y t k hk δ J' σ hσ).2.2.1
      refine (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg zero_le_three _)
        (foForcing_nonneg hσ.le ..))).trans (h.trans ?_)
      rw [mul_assoc Cw]
      exact mul_le_mul
        (mul_le_mul (le_add_of_nonneg_right hCc.le) hJs
          (mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg) (by positivity))
        (ENNReal.toReal_le_of_le_ofReal hA hosc) ENNReal.toReal_nonneg (by positivity)
    · have h := (HC x m k hk δ J' σ hσ y t hsub).1
      refine h.trans ?_
      rw [mul_assoc Cc]
      exact mul_le_mul
        (mul_le_mul (le_add_of_nonneg_left hCw.le) ((os3_shellSize_mono hσ k J' hsub).trans hJs)
          (mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg) (by positivity))
        (ENNReal.toReal_le_of_le_ofReal hA ((foB0_le_foB s x m k y t δ.toFun).trans hosc))
        ENNReal.toReal_nonneg (by positivity)
  have hsplit : (fun p ↦ F p - F' p) = fun p ↦ (F p - F'' p) - (F' p - F'' p) := by
    funext p
    abel
  change foNegForcing σ y t (fun p ↦ F p - F' p) ≤ _
  rw [hsplit]
  calc
    _ ≤ foNegForcing σ y t (fun p ↦ F p - F'' p) +
        foNegForcing σ y t (fun p ↦ F' p - F'' p) :=
      os3_negForcing_sub_le hσ y t ((hL (w := u) J).sub (hL (w := u') J'))
        ((hL (w := u) J').sub (hL (w := u') J'))
    _ ≤ _ := by
      have hq : foNegForcing σ y t (fun p ↦ F' p - F'' p) ≤ 2 * ((Cw + Cc) * B * A) := by
        have h := foNegForcing_le hσ y t ((hL (w := u) J').sub (hL (w := u') J'))
        change foNegForcing σ y t (fun p ↦ F' p - F'' p) ≤
          2 * σ⁻¹ * normalizedL2On U (fun p ↦ vecNorm (F' p - F'' p)) at h
        have e : normalizedL2On U (fun p ↦ vecNorm (D p)) =
            normalizedL2On U (fun p ↦ vecNorm (F' p - F'' p)) :=
          normalizedL2On_congr_ae (hD.fun_comp vecNorm)
        rw [← e, mul_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_left hnorm zero_le_two)
      have hc := os3_negForcing_sub_le hσ y t (hL (w := u) J) (hL (w := u') J')
      exact (add_le_add hc hq).trans_eq (by ring)

end AnomalousScaling.FirstOrder
