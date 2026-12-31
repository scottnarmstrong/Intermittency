module

public import AZCondensed.Frozen.Defs.freshPairMatrix
import AZCondensed.Fresh.Covariance.Translation
import AZCondensed.Prelim.AffineFit.Residual
import Algsuperdiff.Section3.Provider.Stream.IncrementLaw
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Spatial transport of the fresh matrix.

The transport argument follows `AnomalousScaling/SecondOrder/Crude/Translate.lean`.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch01 (volumeAverage_translateSet_eq_comp_addRight)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem tilt_cube_shift (t x : Vec d) (m : ℤ) :
    translateSet t (cube x m) = cube (x + t) m := by
  ext y
  rw [mem_translateSet_iff_sub_mem, cube, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
    Set.mem_vadd_set_iff_neg_vadd_mem]
  simp only [vadd_eq_add]
  abel_nf

private theorem tilt_fresh_cutoff_forcing (M : ABKModel d) (x : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let U := cube x m
    let hU : IsOpen U ∧ Bornology.IsBounded U :=
      ⟨(Model.cube_isDomain x m).1, (Model.cube_isDomain x m).2.1⟩
    let L : ℤ := m - g
    let σ := sigmaBar M L
    let a : CoeffField d := fun _ ↦ σ • (1 : Mat d)
    let ha := Prelim.scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 U
    let _ := neZero_of_model M
    freshSolutionZeroTrace M x m g ω ξ =
      solutionZeroTrace U hU a ha ξ (Prelim.finiteShellForcingL2 x m L ω ξ) := by
  intro U hU L σ a ha
  unfold freshSolutionZeroTrace Prelim.finiteShellForcingL2
  dsimp only
  congr 1
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun y ↦ by
    have he : ShellField.sum (Finset.Ioc L m) ω y = Cutoff.finiteShellIncrement ω L m y := by
      ext i j
      rw [ShellField.sum_apply, Matrix.sum_apply, Cutoff.finiteShellIncrement_apply_entry]
    exact congrArg (fun A : Mat d ↦ matVecMul A ξ) he

private theorem tilt_fresh_gradient_shift (M : ABKModel d) (t x : Vec d) (m : ℤ) (g : ℕ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    let V := cube (x + t) m
    let τ := ShellField.translateSequence t ω
    ∀ᵐ y ∂volume.restrict V,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (freshSolutionZeroTrace M (x + t) m g ω ξ)) y =
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (freshSolutionZeroTrace M x m g τ ξ)) (y - t) := by
  intro V τ
  let L : ℤ := m - g
  let U := cube x m
  let hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain x m).1, (Model.cube_isDomain x m).2.1⟩
  let a : CoeffField d := fun _ ↦ sigmaBar M L • (1 : Mat d)
  let _ := neZero_of_model M
  have ha (Q : Set (Vec d)) : IsUniformlyElliptic Q a :=
    Prelim.scalarIdentity_isUniformlyElliptic (Annealed.sigmaBar M L).2 Q
  have hV : V = translateSet t U := (tilt_cube_shift t x m).symm
  have hdom : IsOpen V ∧ Bornology.IsBounded V :=
    ⟨(Model.cube_isDomain (x + t) m).1, (Model.cube_isDomain (x + t) m).2.1⟩
  have shift : ∀ᵐ y ∂volume.restrict V,
      Prelim.finiteShellForcingL2 (x + t) m L ω ξ y =
        Prelim.finiteShellForcingL2 x m L τ ξ (y - t) := by
    have mp : MeasurePreserving (fun y : Vec d ↦ y - t) (volume.restrict V) (volume.restrict U) := by
      rw [hV]
      exact measurePreserving_subRight_restrict_translateSet _ _
    unfold Prelim.finiteShellForcingL2
    filter_upwards [(Prelim.memLp_finiteShellForcing_cube (x + t) m L ω ξ).coeFn_toLp,
      mp.quasiMeasurePreserving.ae (Prelim.memLp_finiteShellForcing_cube x m L τ ξ).coeFn_toLp] with y hy hy'
    rw [hy, hy']
    congr 1
    have h := congrArg (fun A : RegCoeffField d ↦ A (y - t))
      (Provider.Stream.translateReg_finiteShellIncrement t L m ω)
    simpa only [τ, translateReg_apply, sub_add_cancel] using h
  have transport (W : Set (Vec d)) (hW : W = translateSet t U)
      (hWdom : IsOpen W ∧ Bornology.IsBounded W) (G : VectorL2 W)
      (hG : ∀ᵐ y ∂volume.restrict W, G y = Prelim.finiteShellForcingL2 x m L τ ξ (y - t)) :
      ∀ᵐ y ∂volume.restrict W, solutionGrad W hWdom a (ha W) ξ G y =
        solutionGrad U hU a (ha U) ξ (Prelim.finiteShellForcingL2 x m L τ ξ) (y - t) := by
    subst W
    exact Fresh.Covariance.solutionGrad_translate t hU hWdom a (ha U) (ha _) ξ _ G hG
  filter_upwards [transport V hV hdom _ shift] with y hy
  rw [tilt_fresh_cutoff_forcing, tilt_fresh_cutoff_forcing]
  exact add_left_cancel hy

/-- Translating the two cube centres translates the environment in the averaged
fresh matrix. -/
theorem freshPairMatrix_shift (M : ABKModel d) (t x z : Vec d) (m L : ℤ)
    (hsub : cube z (L - 2) ⊆ cube x m) (ω : ℤ → ShellField d) :
    freshPairMatrix M (x + t) (z + t) m L ω =
      freshPairMatrix M x z m L (ShellField.translateSequence t ω) := by
  ext i j
  change (1 : Mat d) i j + volumeAverage (cube (z + t) (L - 2))
      (fun y ↦ freshTensor M (x + t) m (m - L).toNat ω y i j) =
    (1 : Mat d) i j + volumeAverage (cube z (L - 2))
      (fun y ↦ freshTensor M x m (m - L).toNat (ShellField.translateSequence t ω) y i j)
  rw [← tilt_cube_shift, volumeAverage_translateSet_eq_comp_addRight]
  congr 1
  unfold volumeAverage
  congr 1
  have mp : MeasurePreserving (fun y : Vec d ↦ y + t)
      (volume.restrict (cube x m)) (volume.restrict (cube (x + t) m)) := by
    rw [← tilt_cube_shift]
    exact measurePreserving_addRight_restrict_translateSet _ _
  have he := mp.quasiMeasurePreserving.ae
    (tilt_fresh_gradient_shift M t x m (m - L).toNat ω (Pi.single j 1))
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he] with y hy
  rw [add_sub_cancel_right] at hy
  exact congrFun hy i

end AZCondensed.Slopes
