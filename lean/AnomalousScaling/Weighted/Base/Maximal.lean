module

public import AnomalousScaling.Weighted.Base.Oscillation
public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Weighted.Base.SolutionHolder
import AnomalousScaling.Weighted.Base.CellFlux
import AnomalousScaling.Weighted.Basic.Pullback
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Deterministic bound for the bottom-window observable

AZ 08:367–375. For each fixed cutoff, the oscillation and cell-gradient
estimates bound the normalized solution class, and hence its supremum.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

private theorem base_scaleFactor_le {n l : ℤ} {h : ℕ} (hh : 2 ≤ h)
    (hgap : l - n ≤ 2 * (h : ℤ) + 2) :
    (3 : ℝ) ^ (((l : ℝ) - n) / (h : ℝ)) ≤ 27 := by
  have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : 0 < (h : ℝ) := by linarith only [hh2]
  have hg : (l : ℝ) - n ≤ 2 * (h : ℝ) + 2 := by exact_mod_cast hgap
  have he : ((l : ℝ) - n) / h ≤ 3 := (div_le_iff₀ hh0).2 (by linarith only [hg, hh2])
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans_eq ?_
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
  norm_num

/-- Step 4 of AZ `l.wt.base` in the window coordinates, for a single field
with the good-scale error bound of Step 3. -/
theorem exists_baseMaximalObservable_le (d : ℕ) [NeZero d] {cstar E : ℝ}
    (hcstar : 0 < cstar) (hE : 0 < E) :
    ∃ γ₀ > 0, ∃ csep ∈ Set.Ioc (0 : ℝ) 1, ∃ C ≥ 1,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (h : ℕ), 2 ≤ h → ∀ Cδ : ℝ, 1 ≤ Cδ →
      ∀ {n l : ℤ}, n + 2 ≤ l → l - n ≤ 2 * (h : ℤ) + 2 →
      ∀ (η : Cutoff.CutoffSample d) (depth Z : ℕ), BaseScalesGood M l (csep / h) η Z →
      ∀ (a : CoeffField d), IsUniformlyElliptic (cube (0 : Vec d) l) a →
      ∀ (H : Vec d → ℤ → Mat d), (∀ z i, matTranspose (H z i) = -(H z i)) →
      (∀ j ≤ l - 1, ∀ v ∈ latticeCubeSet d (j - 1) (l - 2),
        let z := triadicLatticePoint (j - 1) v
        ∀ i ∈ Finset.Icc j (l - 1), i ≤ l - (depth : ℤ) →
          η ∈ baseLocalGood M l (csep / h) i z →
          homogErrorS (1 / 32) 1 z i (fun x ↦ a x - H z i) (sigmaBar M i) ≤ E * (csep / h)) →
      ∀ (e' : Vec d), vecNorm e' ≤ 1 → ∀ p : ℝ, 0 ≤ p →
      maximalObservable (sigmaBar M) Cδ n e' p (baseWindow d l) a ≤
        ENNReal.ofReal ((C * Real.exp (C * ((depth : ℝ) + Z))) ^ p) := by
  obtain ⟨γ₀, hγ₀, csep, hcsep, A, hA, hholder⟩ :=
    exists_baseSolution_holder_on_interior_cube d hcstar hE
  let C := max A (2 * d * A * 27)
  refine ⟨γ₀, hγ₀, csep, hcsep, C, hA.trans (le_max_left _ _), ?_⟩
  intro γ M hM hγ h hh Cδ hCδ n l hn hgap η depth Z hZ a ha H hH herr e' he p hp
  refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hadm ↦ iSup_le fun hN ↦ ?_
  let U := cube (0 : Vec d) l
  let β := (h : ℝ)⁻¹
  let K := A * Real.exp (A * ((depth : ℝ) + Z))
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans hA) (Real.exp_nonneg _)
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hβ' : β ≤ 1 / 2 := by
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hh)).trans_eq (by norm_num)
  have hU : U = (baseWindow d l).carrier := (carrier_baseWindow l).symm
  have hUo : IsOpen U := (cube_isDomain (0 : Vec d) l).1
  let v : H1Function U := u.restrict hUo hU.subset
  have hv : v.toFun = u.toFun ∧ v.grad = u.grad := ⟨rfl, rfl⟩
  have hu : IsDivFormWeakSolutionOn a U v g :=
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hUo hU.subset hadm.2
  have hg : MemVectorL2 U g := by rw [hU]; exact hadm.1
  have hvN : normalizedSize (sigmaBar M) Cδ l U v.toFun g ≤ 1 := by
    rw [hv.1, hU]
    exact hN
  obtain ⟨f, hf, hhold⟩ := hholder γ M hM hγ h hh Cδ hCδ le_rfl (by omega)
    η depth Z hZ a ha H hH herr g hg v hu hvN
  have hm := windowCellMoment_le_of_baseHolder hn v hf (hβ'.trans (by norm_num)) hK e' he hp hhold
  rw [hv.2] at hm
  refine (ENNReal.ofReal_le_ofReal hm).trans (ENNReal.ofReal_le_ofReal ?_)
  apply Real.rpow_le_rpow (by positivity) ?_ hp
  have hsf : (3 : ℝ) ^ (β * ((l : ℝ) - n)) ≤ 27 := by
    simpa only [β, div_eq_mul_inv, mul_comm ((h : ℝ)⁻¹)] using base_scaleFactor_le hh hgap
  calc
    _ ≤ 2 * d * K * 27 :=
      mul_le_mul_of_nonneg_left hsf (by positivity)
    _ = (2 * d * A * 27) * Real.exp (A * ((depth : ℝ) + Z)) := by dsimp only [K]; ring
    _ ≤ C * Real.exp (C * ((depth : ℝ) + Z)) := by
      exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (Real.exp_nonneg _)
        (hA.trans (le_max_left _ _) |>.trans' zero_le_one)

end AnomalousScaling.Weighted
