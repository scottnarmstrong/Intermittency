module

public import IntermittentField.Second.Repr.Kernel
public import IntermittentField.Second.Green.Weak
import IntermittentField.Second.Repr.Main
import IntermittentField.Second.Green.Main
import IntermittentField.Second.Frac.Energy
import AnomalousScaling.Prelim.Compare.FaceGeometry
import SpontaneousStochasticity.FractionalNecas.Poisson

/-!
# Lemma 13.2 for bounded data

`sections/10-second.tex`, Lemma `l.second.cube` (The Dirichlet problem in the cube), for every `f ∈ L^∞(D)`, `D` the
unit cube. The function `u = G_D f` is the weak solution in `H¹₀(D)` of `-Δu = f`: it exists
(`cube_dirichlet_exists`), and parts (i) and (ii) of the lemma are `cube_dirichlet_regularity` and
`cube_dirichlet_representation`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity Filter Set
  Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal NNReal

namespace IntermittentField.Statements

variable {d : ℕ}

/-- `u = G_D f`: `u ∈ H¹₀(D)` solves `-Δu = f` weakly in the unit cube `D`. This is
`CubeDirichletWeakPoissonProblem` of CoarseGraining at the unit cube, written with `cube 0 0`. -/
@[expose] def IsCubeDirichletSolution (f : Vec d → ℝ) (u : H10Function (cube (0 : Vec d) 0)) : Prop :=
  ∀ φ : H10Function (cube (0 : Vec d) 0),
    ∫ x in cube (0 : Vec d) 0, vecDot (u.grad x) (φ.grad x) =
      ∫ x in cube (0 : Vec d) 0, f x * φ.toFun x

/-- A bounded function agrees a.e. with a function bounded everywhere by its `L^∞` norm. -/
private theorem exists_bounded_rep {f : Vec d → ℝ} {μ : Measure (Vec d)} (hf : MemLp f ∞ μ) :
    ∃ f' : Vec d → ℝ, AEStronglyMeasurable f' μ ∧ (∀ x, |f' x| ≤ (eLpNorm f ∞ μ).toReal) ∧
      f' =ᵐ[μ] f := by
  set M := (eLpNorm f ∞ μ).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨fun x => max (-M) (min (f x) M), ?_, fun x => ?_, ?_⟩
  · exact aestronglyMeasurable_const.sup (hf.aestronglyMeasurable.inf aestronglyMeasurable_const)
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
    have h : |f x| ≤ M := by
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
      have := ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
      rwa [toReal_enorm, Real.norm_eq_abs] at this
    rw [min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- A solution for `f` is a solution for every function equal to `f` a.e. in `D`. -/
private theorem IsCubeDirichletSolution.congr {f f' : Vec d → ℝ}
    {u : H10Function (cube (0 : Vec d) 0)} (hu : IsCubeDirichletSolution f u)
    (h : f' =ᵐ[volume.restrict (cube (0 : Vec d) 0)] f) : IsCubeDirichletSolution f' u := fun φ => by
  rw [hu φ]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **The function `G_D f` of Lemma 13.2 (`l.second.cube`), exists** for `f ∈ L^∞(D)`. -/
theorem cube_dirichlet_exists [NeZero d] {f : Vec d → ℝ}
    (hf : MemLp f ∞ (volume.restrict (cube (0 : Vec d) 0))) :
    ∃ u : H10Function (cube (0 : Vec d) 0), IsCubeDirichletSolution f u := by
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (compare_cube_domain (0 : Vec d) 0).2.2.1.lt_top⟩
  have key : ∀ U : Set (Vec d), U = openCubeSet (originCube d 0) → MemLp f 2 (volume.restrict U) →
      ∃ u : H10Function U, ∀ φ : H10Function U,
        ∫ x in U, vecDot (u.grad x) (φ.grad x) = ∫ x in U, f x * φ.toFun x := by
    rintro U rfl h
    exact FractionalNecas.exists_cube_dirichlet_poisson (originCube d 0) h
  exact key _ (cube_zero_eq 0) (hf.mono_exponent le_top)

/-- **Lemma 13.2(i) of *The intermittent field* (`l.second.cube`).** There is `C = C(d)` such that, for every
`f ∈ L^∞(D)` and `u = G_D f`: `u` has a representative `g ∈ C¹(D̄)` which vanishes outside `D` (in particular on `∂D`)
and whose classical gradient in `D` is the weak gradient of `u`; the gradient has weak derivatives
`H i j = ∂_j ∂_i u ∈ L²(D)`; and `‖∇u‖_{L^∞(D)} + ‖∇²u‖_{L²(D)} ≤ C ‖f‖_{L^∞(D)}`. -/
theorem cube_dirichlet_regularity (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ,
    MemLp f ∞ (volume.restrict (cube (0 : Vec d) 0)) →
    ∀ u : H10Function (cube (0 : Vec d) 0), IsCubeDirichletSolution f u →
    ∃ (g : Vec d → ℝ) (H : Fin d → Fin d → Vec d → ℝ),
      ContDiffOn ℝ 1 g (closure (cube (0 : Vec d) 0)) ∧
      g =ᵐ[volume.restrict (cube (0 : Vec d) 0)] u.toFun ∧
      (∀ x ∉ cube (0 : Vec d) 0, g x = 0) ∧
      (∀ i, (fun x => fderiv ℝ g x (basisVec i)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        fun x => u.grad x i) ∧
      (∀ i j, MemLp (H i j) 2 (volume.restrict (cube (0 : Vec d) 0))) ∧
      (∀ i j, HasWeakPartialDerivOn (cube (0 : Vec d) 0) j (fun x => u.grad x i) (H i j)) ∧
      ∀ x ∈ cube (0 : Vec d) 0,
        ‖fderiv ℝ g x‖ + √(∑ i, ∑ j, ∫ y in cube (0 : Vec d) 0, H i j y ^ 2) ≤
          C * (eLpNorm f ∞ (volume.restrict (cube (0 : Vec d) 0))).toReal := by
  obtain ⟨C, hC0, hC⟩ := sogreen_weak_c1 d
  refine ⟨C + 1, by positivity, fun f hf u hu => ?_⟩
  obtain ⟨f', hf'm, hf'b, hf'⟩ := exists_bounded_rep hf
  have hu' := hu.congr hf'
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := hC f' (by rw [← sofrac_cube_eq]; exact hf'm) _
    (fun x _ => hf'b x) u hu'
  obtain ⟨H, H1, H2, H3⟩ := sogreen_weak_h2 hf'm (fun x _ => hf'b x) u hu'
  rw [← sofrac_cube_eq] at h1 h3 h4
  have h2' : g =ᵐ[volume.restrict (cube (0 : Vec d) 0)] u.toFun := by
    simpa only [sofrac_cube_eq] using h2
  refine ⟨g, H, h1, h2', h3, fun i => ?_, H1, H2, fun x hx => ?_⟩
  · have := h5 i
    simpa only [sofrac_cube_eq] using this
  · rw [add_one_mul]
    exact add_le_add (h4 x hx) (Real.sqrt_le_iff.2 ⟨ENNReal.toReal_nonneg, H3⟩)

/-- **Lemma 13.2(ii) of *The intermittent field* (`l.second.cube`).** Let `x ∈ D`, let `𝖭(w) = (∂_kΓ)(x - w)` be the
derivative of the fundamental solution of `-Δ` (`sorepr_kernel k x`; the paper has the direction `k = 2`). There is a
Lipschitz function `H`, that is `H ∈ W^{1,∞}`, depending only on `d`, `k` and `x`, which is harmonic in `D` and equal
to `-𝖭` outside `D`, in particular on `∂D`, such that `∂_k u(x) = ∫_D (𝖭 + H) f` for every `f ∈ L^∞(D)` and
`u = G_D f`, where `∂_k u(x)` is the derivative of the representative `g ∈ C¹(D̄)` of `u` which vanishes outside `D`
(`cube_dirichlet_regularity`). -/
theorem cube_dirichlet_representation [NeZero d] (k : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ∃ H : Vec d → ℝ, (∃ L : ℝ≥0, LipschitzWith L H) ∧
      (∀ w ∉ cube (0 : Vec d) 0, H w = -sorepr_kernel k x w) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) H (cube (0 : Vec d) 0) ∧
      (∀ w ∈ cube (0 : Vec d) 0, euclideanCoordLaplacian H w = 0) ∧
      ∀ f : Vec d → ℝ, MemLp f ∞ (volume.restrict (cube (0 : Vec d) 0)) →
        ∀ u : H10Function (cube (0 : Vec d) 0), IsCubeDirichletSolution f u →
        ∀ g : Vec d → ℝ, ContDiffOn ℝ 1 g (closure (cube (0 : Vec d) 0)) →
          g =ᵐ[volume.restrict (cube (0 : Vec d) 0)] u.toFun →
          (∀ w ∉ cube (0 : Vec d) 0, g w = 0) →
          fderiv ℝ g x (basisVec k) =
            ∫ w in cube (0 : Vec d) 0, (sorepr_kernel k x w + H w) * f w := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := sorepr_formula_of_weak k hx
  refine ⟨H, h1, h2, h3, h4, fun f hf u hu g g1 g2 g3 => ?_⟩
  obtain ⟨f', hf'm, hf'b, hf'⟩ := exists_bounded_rep hf
  rw [h5 f' hf'm _ (fun w _ => hf'b w) u (hu.congr hf') g g1 g2 g3]
  refine integral_congr_ae ?_
  filter_upwards [hf'] with w hw
  rw [hw]

end IntermittentField.Statements
