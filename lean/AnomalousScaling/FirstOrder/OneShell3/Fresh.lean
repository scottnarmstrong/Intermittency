module

public import AnomalousScaling.FirstOrder.OneShellA.Sign
public import AnomalousScaling.FirstOrder.OneShell3.Data
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.TwoLevel.B12.FitMeasure
public import AnomalousScaling.Fresh.Shell.Matrix
public import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Fresh.Cov.Gradient
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.eq_coarseSlope_iff
import AnomalousScaling.LocalStability.Defs.Slope
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# The fresh identity

AZ proof of Proposition `p.oneshell`(b), Step 3, `(e.fo.fresh)`
(`sections/13-first-order.tex:318-330`): for a shell `k > L` above the child scale,
`(Σ_i - Σ_i^{(k)}) e = ∇ℓ(δu - ψ, W') + (∇ℓ(ψ, W') - ϑ) - (∇ℓ(φ, W') - ϑ)`, with
`σ̄_L ψ = F(□_m, 0, j_k e; I) - F(□_m, 0, j'_k e; I)`, `ϑ = (T_z - T'_z) e` and `φ = v - v'`.
The second term is a difference of one-shell averages against two probability weights.
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.Fresh (oneShellMatrix)
open AnomalousScaling.TwoLevel (fitSlopeMeasure)

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} [NeZero d] {n L' L m : ℤ}

/-- `Σ_i` is the slope of the comparison with the fields of the sample and the datum `T_z`. -/
private theorem os3_coarseSlope_eq (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :
    coarseSlope M hs i ω = LocalStability.compareSlope (cube_isDomain (latticePt n 0) m)
      (cube_isDomain (latticePt n i.1.1) L) (cube_isDomain (latticePt n i.1.2) L')
      (osa_sub₁ hs i) (osa_sub₂ hs i)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (blockFresh M hs i ω) := by
  refine ((eq_coarseSlope_iff M hs i ω _).2 fun ξ ↦ ?_).symm
  rw [(LocalStability.eq_compareSlope_iff _ _ _ _ _ _ _ _ _).1 rfl ξ]
  refine congrArg _ (Lp.ext ?_)
  exact (AnomalousScaling.LocalStability.coeFn_compareDifference _ _ _ _ _ _ _ _ ξ).trans
    (MemLp.coeFn_toLp _).symm

/-- **AZ `(e.fo.fresh)`**, for any function `ψ`. -/
theorem fo_oneShell_fresh (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω ω' : ℤ → ShellField d) (ξ : Vec d)
    {u u' : H1Function (cube (latticePt n (0 : Fin d → ℤ)) m)}
    {v v' : H1Function (cube (latticePt n i.1.1) L)}
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω).toFun _ u 0)
    (hu' : IsDivFormWeakSolutionOn (coeffField M.nu m ω').toFun _ u' 0)
    (hv : IsDivFormWeakSolutionOn (coeffField M.nu L ω).toFun _ v 0)
    (hv' : IsDivFormWeakSolutionOn (coeffField M.nu L ω').toFun _ v' 0)
    (hub : ∃ z : H10Function (cube (latticePt n (0 : Fin d → ℤ)) m), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
        fun y ↦ u.toFun y - vecDot ξ y)
    (hub' : ∃ z : H10Function (cube (latticePt n (0 : Fin d → ℤ)) m), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
        fun y ↦ u'.toFun y - vecDot ξ y)
    (hvb : ∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
        fun y ↦ v.toFun y - vecDot (matVecMul (1 + blockFresh M hs i ω) ξ) y)
    (hvb' : ∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
        fun y ↦ v'.toFun y - vecDot (matVecMul (1 + blockFresh M hs i ω') ξ) y)
    {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict (cube (latticePt n i.1.2) L')))
    (h1 : MemLp (fun y ↦ u.toFun y - u'.toFun y - ψ y) 2
      (volume.restrict (cube (latticePt n i.1.2) L')))
    (h3 : MemLp (fun y ↦ v.toFun y - v'.toFun y) 2
      (volume.restrict (cube (latticePt n i.1.2) L'))) :
    let ϑ := matVecMul (blockFresh M hs i ω - blockFresh M hs i ω') ξ
    let slope := affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L')
    matVecMul (coarseSlope M hs i ω - coarseSlope M hs i ω') ξ =
      slope (h1.toLp _) + (slope (hψ.toLp ψ) - ϑ) - (slope (h3.toLp _) - ϑ) := by
  intro ϑ slope
  have hsub : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (osa_sub₁ hs i).trans (osa_sub₂ hs i)
  have hmemU : ∀ w : H1Function (cube (latticePt n (0 : Fin d → ℤ)) m),
      MemLp w.toFun 2 (volume.restrict (cube (latticePt n i.1.2) L')) := fun w ↦
    w.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmemW : ∀ w : H1Function (cube (latticePt n i.1.1) L),
      MemLp w.toFun 2 (volume.restrict (cube (latticePt n i.1.2) L')) := fun w ↦
    w.memL2.mono_measure (Measure.restrict_mono (osa_sub₁ hs i) le_rfl)
  have happ : ∀ (ω₀ : ℤ → ShellField d) (a : H1Function (cube (latticePt n (0 : Fin d → ℤ)) m))
      (b : H1Function (cube (latticePt n i.1.1) L)),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω₀).toFun _ a 0 →
      (∃ z : H10Function (cube (latticePt n (0 : Fin d → ℤ)) m), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
          fun y ↦ a.toFun y - vecDot ξ y) →
      IsDivFormWeakSolutionOn (coeffField M.nu L ω₀).toFun _ b 0 →
      (∃ z : H10Function (cube (latticePt n i.1.1) L), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube (latticePt n i.1.1) L)]
          fun y ↦ b.toFun y - vecDot (matVecMul (1 + blockFresh M hs i ω₀) ξ) y) →
      matVecMul (coarseSlope M hs i ω₀) ξ =
        slope ((hmemU a).toLp _) - slope ((hmemW b).toLp _) := by
    intro ω₀ a b ha hab hb hbb
    have hF : MemLp (fun y ↦ a.toFun y - b.toFun y) 2
        (volume.restrict (cube (latticePt n i.1.2) L')) := (hmemU a).sub (hmemW b)
    rw [os3_coarseSlope_eq, osa_compareSlope_apply (compare_cube_domain _ m).1
      (compare_cube_domain _ L).1 _ _ _ _ _ _ _ _ _ ha hab hb hbb hF]
    exact (osa_isLinearMap_affineSlope _).map_sub ((hmemU a).toLp _) ((hmemW b).toLp _)
  have hlin := osa_isLinearMap_affineSlope (d := d) (cube_isDomain (latticePt n i.1.2) L')
  have e1 : h1.toLp _ = (hmemU u).toLp _ - (hmemU u').toLp _ - hψ.toLp ψ := rfl
  have e3 : h3.toLp _ = (hmemW v).toLp _ - (hmemW v').toLp _ := rfl
  have hsubM : matVecMul (coarseSlope M hs i ω - coarseSlope M hs i ω') ξ =
      matVecMul (coarseSlope M hs i ω) ξ - matVecMul (coarseSlope M hs i ω') ξ :=
    Matrix.sub_mulVec _ _ _
  rw [hsubM, happ ω u v hu hub hv hvb, happ ω' u' v' hu' hub' hv' hvb', e1, e3]
  simp only [slope, hlin.map_sub]
  abel

/-! ### The one-shell response -/

/-- `‖Ψ_V(j) e_s‖_{L̲²(U)}`. -/
@[expose] noncomputable def os3Size {V : Set (Vec d)}
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) (U : Set (Vec d)) (j : ShellField d)
    (s : Fin d) : ℝ :=
  normalizedL2On U fun x ↦ vecNorm (matVecMul (oneShellMatrix hV j x) (basisVec s))

/-- The sum of the sizes of one shell over the cubes of Step 3, with the weight `h⁻¹` on the
cubes of `(e.fo.sum)`: the one-shell part of `σ̄_L 𝖯` (`13:355`). -/
@[expose] noncomputable def os3Grad (i : pairIndex d n L' L m) (h : ℕ) (j : ShellField d) : ℝ :=
  let hV := cube_isDomain (latticePt n (0 : Fin d → ℤ)) m
  ∑ s : Fin d, (os3Size hV (cube (latticePt n i.1.1) (L - 2)) j s +
    (h : ℝ)⁻¹ * (os3Size hV (cube (latticePt n (0 : Fin d → ℤ)) m) j s +
      ∑ t ∈ Finset.Ioc L' (m - 2), os3Size hV (cube (latticePt n i.1.2) t) j s))

/-- The two averages of the column `s` of `Ψ_{□_m}(j)`: against the weight of the affine fit on
`W'` and over `I_z`. -/
@[expose] noncomputable def os3Fit (i : pairIndex d n L' L m) (j : ShellField d) (s : Fin d) :
    Vec d := fun r ↦
  let Ψ := oneShellMatrix (cube_isDomain (latticePt n (0 : Fin d → ℤ)) m) j
  ∫ x, Ψ x r s ∂fitSlopeMeasure (latticePt n i.1.2) L' r -
    volumeAverage (cube (latticePt n i.1.1) (L - 2)) fun x ↦ Ψ x r s

theorem os3Size_nonneg {V : Set (Vec d)} (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty)
    (U : Set (Vec d)) (j : ShellField d) (s : Fin d) : 0 ≤ os3Size hV U j s :=
  normalizedL2On_nonneg _ _

theorem os3Grad_nonneg (i : pairIndex d n L' L m) (h : ℕ) (j : ShellField d) :
    0 ≤ os3Grad i h j :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (os3Size_nonneg ..) (mul_nonneg
    (inv_nonneg.2 (Nat.cast_nonneg _))
    (add_nonneg (os3Size_nonneg ..) (Finset.sum_nonneg fun _ _ ↦ os3Size_nonneg ..)))

/-- The zero-trace response `F(V, 0, j ξ; I)`: its equation, its gradient and its affine fit. -/
theorem os3_shell_solution (x : Vec d) (m : ℤ) (j : ShellField d) (ξ : Vec d) :
    ∃ u : H10Function (cube x m),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x m) u.toH1Function
        (fun y ↦ matVecMul (j y) ξ) ∧
      u.toH1Function.grad =ᵐ[volume.restrict (cube x m)]
        (fun y ↦ matVecMul (oneShellMatrix (cube_isDomain x m) j y) ξ) ∧
      ∀ (z : Vec d) (l : ℤ), cube z l ⊆ cube x m →
        ∀ (hF : MemLp u.toH1Function.toFun 2 (volume.restrict (cube z l))) (r : Fin d),
          affineSlope (cube z l) (cube_isDomain z l) (hF.toLp _) r =
            ∫ y, matVecMul (oneShellMatrix (cube_isDomain x m) j y) ξ r
              ∂fitSlopeMeasure z l r := by
  have hU := cube_isDomain (d := d) x m
  have hUc := (compare_cube_domain x m).1
  set Z := solutionZeroTrace (cube x m) hU (fun _ ↦ 1) (AnomalousScaling.Fresh.isUniformlyElliptic_one _) 0
    (hilbertVectorL2ToVectorL2 (AnomalousScaling.Fresh.oneShellForcing hU.2.1 j ξ)) with hZ
  obtain ⟨u, hu1, hu2⟩ := ZeroTraceSobolev.exists_h10Function hUc Z
  obtain ⟨w, hw, hwg⟩ := AnomalousScaling.Fresh.exists_oneShell_h10_weak hU hUc j ξ
  have hΨ := AnomalousScaling.Fresh.oneShellMatrix_mulVec_ae hU j ξ
  have hgrad : u.toH1Function.grad =ᵐ[volume.restrict (cube x m)]
      (fun y ↦ matVecMul (oneShellMatrix hU j y) ξ) := by
    filter_upwards [u.toH1Function.coeFn_gradToHilbertVectorL2, hΨ] with y h1 h2
    rw [h2]
    change _ = (ZeroTraceSobolev.gradient Z y).toVec
    rw [← hu2, h1]
    rfl
  refine ⟨u, fun φ ↦ ?_, hgrad, fun z l hsub hF r ↦ ?_⟩
  · have h : ∫ y in cube x m, vecDot (matVecMul (1 : Mat d) (u.toH1Function.grad y))
          (φ.toH1Function.grad y) =
        ∫ y in cube x m, vecDot (matVecMul (1 : Mat d) (w.toH1Function.grad y))
          (φ.toH1Function.grad y) := by
      refine integral_congr_ae (Filter.Eventually.mono (hgrad.trans hwg) fun y hy ↦ ?_)
      simp only [hy]
    refine h.trans ((hw φ).trans ?_)
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  · have hfit := AnomalousScaling.TwoLevel.affineSlope_eq_integral_fitSlopeMeasure hUc hsub Z r
    have hLp : hF.toLp _ = (((Lp.memLp Z.toL2).mono_measure
        (Measure.restrict_mono hsub le_rfl)).toLp Z.toL2) := by
      refine MemLp.toLp_congr _ _ (ae_restrict_of_ae_restrict_of_subset hsub ?_)
      rw [← hu1]
      exact u.toH1Function.coeFn_toScalarL2.symm
    rw [hLp, hfit]
    refine integral_congr_ae ?_
    have hae : (fun y ↦ hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient Z) y)
        =ᵐ[volume.restrict (cube x m)] fun y ↦ matVecMul (oneShellMatrix hU j y) ξ := by
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient Z), hΨ]
        with y h1 h2
      rw [h1, h2]
      rfl
    have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
    have hμ : fitSlopeMeasure z l r ≪ volume.restrict (cube z l) :=
      withDensity_absolutelyContinuous _ _
    exact Filter.Eventually.mono (hμ.ae_le hae') fun y hy ↦ congrFun hy r

end AnomalousScaling.FirstOrder
