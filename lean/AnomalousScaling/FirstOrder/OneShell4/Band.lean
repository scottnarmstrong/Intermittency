module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.TwoLevel.ChainB.Identity
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.Defs.Skew
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Block.Block.Resample
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Defs.Field
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The equation in the intermediate band

AZ (e.fo.band), 13:358–367. Restrict the two parent solutions to the child,
subtract the child solutions, and use that the same upper band is present
before and after resampling a shell at or below the child scale.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

open AnomalousScaling.TwoLevel

/-- AZ (e.fo.band), in the weak formulation, with any constant in the upper-band term. -/
theorem oneShell_band_equation {d : ℕ} {x z : Vec d} {m L k : ℤ}
    (hsub : cube z L ⊆ cube x m) (hk : k ≤ L) (hLm : L ≤ m)
    {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω)
    (J : ShellField d) :
    let ω' := Function.update ω k J
    ∀ (u u' : H1Function (cube x m)) (v v' : H1Function (cube z L)),
    IsDivFormWeakSolutionOn (coeffField ν m ω) (cube x m) u 0 →
    IsDivFormWeakSolutionOn (coeffField ν m ω') (cube x m) u' 0 →
    IsDivFormWeakSolutionOn (coeffField ν L ω) (cube z L) v 0 →
    IsDivFormWeakSolutionOn (coeffField ν L ω') (cube z L) v' 0 →
    ∀ c : ℝ,
    let ho := (isBox_cube z L).isDomain.isOpen
    let w' := u'.restrict ho hsub - v'
    IsDivFormWeakSolutionOn (coeffField ν m ω) (cube z L)
      ((u.restrict ho hsub - u'.restrict ho hsub) - (v - v'))
      (fun y ↦ partitionForcing (ω k) k z L w'.toFun y -
        partitionForcing (ω' k) k z L w'.toFun y + ((v - v').toFun y - c) • bandForcing ω m L y) := by
  classical
  intro ω' u u' v v' hu hu' hv hv' c
  dsimp only
  intro φ
  have hω' : Cutoff.LowerTailGood ω' := AnomalousScaling.Block.blk_lowerTailGood_update hω k J
  have hWb := (isBox_cube z L).isBounded
  have ha := coeffField_isUniformlyElliptic hν m ω hWb
  have ha' := coeffField_isUniformlyElliptic hν m ω' hWb
  have hb := coeffField_isUniformlyElliptic hν L ω hWb
  have hb' := coeffField_isUniformlyElliptic hν L ω' hWb
  have hsame {i : ℤ} (hi : i ≠ k) : ω' i = ω i := Function.update_of_ne hi _ _
  have hupper (η : ℤ → ShellField d) (hη : Cutoff.LowerTailGood η) (y : Vec d) :
      shellBand η L m y = ∑ i ∈ Finset.Ioc L m, η i y := by
    have h := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := y) hη hLm
    rw [coeffField_eq_add_shellBand ν η L m y, add_sub_cancel_left] at h
    exact h
  have huBand (y : Vec d) : shellBand ω' L m y = shellBand ω L m y := by
    rw [hupper _ hω', hupper _ hω]
    exact Finset.sum_congr rfl fun i hi ↦
      congrArg (fun T : ShellField d ↦ T y) (hsame (ne_of_gt (hk.trans_lt (Finset.mem_Ioc.1 hi).1)))
  have hchange (y : Vec d) :
      coeffField ν m ω y = coeffField ν m ω' y + (ω k y - ω' k y) := by
    have hbelow : coeffField ν (k - 1) ω y = coeffField ν (k - 1) ω' y := by
      simp only [coeffField, dite_eq_left hω, dite_eq_left hω', Cutoff.coefficientCutoff_apply]
      refine congrArg _ ?_
      ext i j
      rw [Cutoff.cutoff_apply_entry, Cutoff.cutoff_apply_entry]
      exact tsum_congr fun r ↦ congrArg (fun T : ShellField d ↦ T y i j) (hsame (by omega)).symm
    have hkm : k - 1 ≤ m := by omega
    have h₁ := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := y) hω hkm
    have h₂ := AnomalousScaling.LocalStability.coeffField_sub_coeffField (ν := ν) (x := y) hω' hkm
    have hsum : ∑ i ∈ Finset.Ioc (k - 1) m, (ω i y - ω' i y) = ω k y - ω' k y := by
      refine Finset.sum_eq_single k (fun i _ hi ↦ ?_) (fun he ↦ ?_)
      · rw [hsame hi, sub_self]
      · exact (he (Finset.mem_Ioc.2 ⟨by omega, hk.trans hLm⟩)).elim
    rw [Finset.sum_sub_distrib, ← h₁, ← h₂, hbelow] at hsum
    rw [← hsum]
    abel
  let W := cube z L
  let ho := (isBox_cube z L).isDomain.isOpen
  have : IsFiniteMeasure (volume.restrict (cube z L)) :=
    isFiniteMeasure_restrict.2 (isBox_cube z L).isBounded.measure_lt_top.ne
  let U := u.restrict ho hsub
  let U' := u'.restrict ho hsub
  let w' := U' - v'
  let a : CoeffField d := coeffField ν m ω
  let a' : CoeffField d := coeffField ν m ω'
  let b : CoeffField d := coeffField ν L ω
  let b' : CoeffField d := coeffField ν L ω'
  let K := shellBand ω L m
  let D : Vec d → Vec d := fun y ↦ ((v - v').toFun y - c) • bandForcing ω m L y
  let P := partitionForcing (ω k) k z L w'.toFun
  let P' := partitionForcing (ω' k) k z L w'.toFun
  let test (F : Vec d → Vec d) (y : Vec d) := vecDot (F y) (φ.toH1Function.grad y)
  let flux (A : CoeffField d) (f : H1Function W) (y : Vec d) := matVecMul (A y) (f.grad y)
  have htest (F : Vec d → Vec d) (hF : MemVectorL2 W F) :
      Integrable (test F) (volume.restrict W) := by
    exact integrable_finsetSum _ fun i _ ↦
      (MemLp.eval hF i).integrable_mul (MemLp.eval φ.toH1Function.grad_memVectorL2 i)
  have hflux (A : CoeffField d) (hA : IsUniformlyElliptic W A) (f : H1Function W) :
      Integrable (test (flux A f)) (volume.restrict W) :=
    htest _ (compare_memVectorL2_flux hA f.grad_memVectorL2)
  have hD : MemVectorL2 W D := by
    have hW := (isBox_cube z L).isBounded
    refine MemLp.of_eval fun i ↦ ?_
    have hc := (continuous_apply i).comp (continuous_bandForcing ω m L)
    obtain ⟨C, hC⟩ := hW.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    have hm : MemLp (fun y ↦ bandForcing ω m L y i) ⊤ (volume.restrict W) :=
      MemLp.of_bound hc.aestronglyMeasurable C
        ((ae_restrict_mem ho.measurableSet).mono fun y hy ↦ hC y (subset_closure hy))
    exact ((v - v').memL2.sub (memLp_const c)).fun_mul (r := 2) hm
  have hP := chain_memVectorL2_forcing (ω k) k ho.measurableSet (subset_refl W) w'.memL2
  have hP' := chain_memVectorL2_forcing (ω' k) k ho.measurableSet (subset_refl W) w'.memL2
  have hp := (two_chain_forcing_div (ω k) k z L w' φ).1
  have hp' := (two_chain_forcing_div (ω' k) k z L w' φ).1
  have hd : (∫ y in W, test (flux K (v - v')) y) = ∫ y in W, test D y := by
    refine (two_skew (isBox_cube z L).isDomain (contDiff_shellBand ω L m)
      (matTranspose_shellBand ω L m) (v - v') c φ).trans ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      simp only [D, test, bandForcing, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_assoc]
  have hU := isDivFormWeakSolutionOn_restrict ho hsub hu φ
  have hU' := isDivFormWeakSolutionOn_restrict ho hsub hu' φ
  have hV := hv φ
  have hV' := hv' φ
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hU hU' hV hV'
  have hsplit :
      test (flux a ((U - U') - (v - v'))) =
        test (flux a U) - test (flux a' U') - (test (flux b v) - test (flux b' v')) -
          (test (flux (fun y ↦ ω k y) w') - test (flux (fun y ↦ ω' k y) w')) -
          test (flux K (v - v')) := by
    funext y
    have hcoeff : a y = b y + K y := coeffField_eq_add_shellBand ν ω L m y
    have hcoeff' : a' y = b' y + K y := (coeffField_eq_add_shellBand ν ω' L m y).trans
      (congrArg (b' y + ·) (huBand y))
    have hj : ω k y - ω' k y = a y - a' y := eq_sub_of_add_eq' (hchange y).symm
    simp only [test, flux, w', H1Function.sub_grad, Pi.sub_apply]
    change vecDot (Matrix.mulVec (a y) ((U.grad y - U'.grad y) - (v.grad y - v'.grad y))) _ =
      vecDot (Matrix.mulVec (a y) (U.grad y)) _ - vecDot (Matrix.mulVec (a' y) (U'.grad y)) _ -
        (vecDot (Matrix.mulVec (b y) (v.grad y)) _ - vecDot (Matrix.mulVec (b' y) (v'.grad y)) _) -
        (vecDot (Matrix.mulVec (ω k y) (U'.grad y - v'.grad y)) _ -
          vecDot (Matrix.mulVec (ω' k y) (U'.grad y - v'.grad y)) _) -
        vecDot (Matrix.mulVec (K y) (v.grad y - v'.grad y)) _
    have hdot (A B : Vec d) :
        vecDot (A - B) (φ.toH1Function.grad y) =
          vecDot A (φ.toH1Function.grad y) - vecDot B (φ.toH1Function.grad y) := by
      simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← hdot (Matrix.mulVec (ω k y) (U'.grad y - v'.grad y))
      (Matrix.mulVec (ω' k y) (U'.grad y - v'.grad y)),
      ← Matrix.sub_mulVec (ω k y) (ω' k y), hj]
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, hcoeff, hcoeff', Matrix.add_mulVec,
      vecDot, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  have h_shell (J : ShellField d) :
      Integrable (test (flux (fun y ↦ J y) w')) (volume.restrict W) := by
    have hW := (isBox_cube z L).isBounded
    refine htest _ (MemLp.of_eval fun i ↦ memLp_finsetSum _ fun j _ ↦ ?_)
    have hc := (J.contDiff_two.continuous.matrix_elem i j)
    obtain ⟨C, hC⟩ := hW.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    have hm : MemLp (fun y ↦ J y i j) ⊤ (volume.restrict W) :=
      MemLp.of_bound hc.aestronglyMeasurable C
        ((ae_restrict_mem ho.measurableSet).mono fun y hy ↦ hC y (subset_closure hy))
    exact hm.fun_mul (r := 2) (w'.gradMemL2 j)
  have hK : Integrable (test (flux K (v - v'))) (volume.restrict W) :=
    htest _ (memLp_shellBand_mulVec ω L m (isBox_cube z L).isBounded
    ho.measurableSet (v - v').grad_memVectorL2)
  have hi := (hflux a ha U).sub (hflux a' ha' U')
  have hj := (hflux b hb v).sub (hflux b' hb' v')
  have hJ := (h_shell (ω k)).sub (h_shell (ω' k))
  change (∫ y in W, test (flux a ((U - U') - (v - v'))) y) =
    -∫ y in W, test (P - P' + D) y
  have hright : test (P - P' + D) = test P - test P' + test D := by
    funext y
    simp only [test, vecDot, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change (∫ y in W, test (flux a U) y) = 0 at hU
  change (∫ y in W, test (flux a' U') y) = 0 at hU'
  change (∫ y in W, test (flux b v) y) = 0 at hV
  change (∫ y in W, test (flux b' v') y) = 0 at hV'
  change (∫ y in W, test (flux (fun y ↦ ω k y) w') y) = ∫ y in W, test P y at hp
  change (∫ y in W, test (flux (fun y ↦ ω' k y) w') y) = ∫ y in W, test P' y at hp'
  rw [hsplit, hright, integral_sub' ((hi.sub hj).sub hJ) hK, integral_sub' (hi.sub hj) hJ,
    integral_sub' hi hj, integral_sub' (hflux a ha U) (hflux a' ha' U'),
    integral_sub' (hflux b hb v) (hflux b' hb' v'), integral_sub' (h_shell _) (h_shell _),
    integral_add' ((htest _ hP).sub (htest _ hP')) (htest _ hD), integral_sub' (htest _ hP) (htest _ hP'),
    hU, hU', hV, hV', hp, hp', hd]
  ring

end AnomalousScaling.FirstOrder
