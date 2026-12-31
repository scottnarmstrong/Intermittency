module

public import SpontaneousStochasticity.Viscous.Tests.Iteration
public import SpontaneousStochasticity.Viscous.Tests.Exhaustion

/-! # Unkilled expectations and pointwise uniqueness of the viscous family -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MarkovProcess.Semigroup MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

variable {d : ℕ} {gamma : ℝ} {hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32}
  {j : OmegaReg d gamma} {nu : {v : ℝ // 0 < v}}

private theorem eventually_mem_viscous_exhaustion (x : Vec d) :
    ∀ᶠ m : ℕ in atTop, x ∈ wholeSpaceCube d m := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [hp.eventually_gt_atTop ‖x‖] with m hm
  refine mem_wholeSpaceCube_iff.mpr fun i ↦ abs_lt.mp ?_
  exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans_lt hm

/-- The limits of the cube iterates give the whole-space expectations. -/
theorem tendsto_viscousCubeIterate_integral (hd : 2 ≤ d) {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L) (x : Vec d) {k : ℕ}
    (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) :
    letI : NeZero d := ⟨by omega⟩
    Tendsto (fun m : ℕ ↦
      viscousCubeIterate hd hgamma j nu 0 (r := 2 * (3 : ℝ) ^ m) (by positivity)
        (List.ofFn fun i ↦ (lam i, restrictBCF (openCube 0 (2 * (3 : ℝ) ^ m)) (f i))) x) atTop
      (𝓝 (∫ w, viscousPathTest Set.univ lam f w ∂(L x).toMeasure)) := by
  let : NeZero d := ⟨by omega⟩
  refine (tendsto_integral_viscousPathTest_wholeSpaceCube (L x) lam f).congr' ?_
  filter_upwards [eventually_mem_viscous_exhaustion x] with m hm
  rw [viscous_wholeSpaceCube_eq_openCube] at hm ⊢
  exact integral_viscousPathTest_cube hd hL 0 (by positivity) hm lam f

/-- Recovery of the path law at each start uses only the characterization. -/
theorem isViscousPathFamily_unique (hd : 2 ≤ d) {L L' : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hgamma j nu L)
    (hL' : IsViscousPathFamily hgamma j nu L') : L = L' := by
  funext x
  apply pathLaw_ext_of_positiveIntegralDiscountTests
  intro k n f
  let lam (i : Fin k) : PositiveShift :=
    ⟨(n i : ℝ) + 1, by change 0 < (n i : ℝ) + 1; positivity⟩
  exact tendsto_nhds_unique
    (tendsto_viscousCubeIterate_integral hd hL x lam f)
    (tendsto_viscousCubeIterate_integral hd hL' x lam f)

end SpontaneousStochasticity.Viscous
