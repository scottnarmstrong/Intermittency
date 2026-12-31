module

public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.const_isUniformlyElliptic
public import AnomalousScaling.Frozen.neZero_of_model
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Model.BlockLinear.Linearity
import AnomalousScaling.Model.BlockLinear.AffineSlope

/-!
# The linear slope of a two-level configuration

AZ Definition 9.1(c) (`d.two.level`, `sections/09-two-levels.tex:50`): the functions
`ψ, ζ ∈ H¹₀(□_m)` and `ζ₁ ∈ H¹₀(W_z)` and the matrix `Σ^lin` with
`Σ^lin ξ = ∇ℓ(ψ + ζ - ζ₁, W') - T ξ`. The equation `-σ Δ ψ = ∇·g` is
`AnomalousScaling.IsWeakSolution U (σ I) 0 g ψ`, so `ψ = solutionZeroTrace U (σ I) 0 g`. The root scale `c`
is an argument.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} {n L' L m c : ℤ}

theorem memLp_two_const_cube (x : Vec d) (l : ℤ) (ξ : Vec d) :
    MemLp (fun _ ↦ ξ) 2 (volume.restrict (cube x l)) := by
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain x l).2.1.measure_lt_top.ne
  exact memLp_const ξ

/-- The forcing `(k_{l} - k_{l'}) F` on a cube, as an element of `L²`. -/
@[expose] noncomputable def bandData (ω : ℤ → ShellField d) (l' l : ℤ) (x : Vec d) (k : ℤ)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (cube x k))) : VectorL2 (cube x k) :=
  (memLp_shellBand_mulVec ω l' l (cube_isDomain x k).2.1 (cube_isDomain x k).1.measurableSet
    hF).toLp _

/-- `ψ ∈ H¹₀(□_m)` solves `-σ̄_L Δψ = ∇·((k_m - k_L) ξ)`. -/
@[expose] noncomputable def twoPsi (M : ABKModel d) (n L m : ℤ) (ω : ℤ → ShellField d)
    (ξ : Vec d) : ZeroTraceSobolev (cube (latticePt n (0 : Fin d → ℤ)) m) :=
  haveI := neZero_of_model M
  solutionZeroTrace (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
    (fun _ ↦ sigmaBar M L • (1 : Mat d))
    (const_isUniformlyElliptic (Annealed.sigmaBar M L).2 _) 0
    (bandData ω L m _ m (memLp_two_const_cube _ m ξ))

theorem memLp_slope_add_grad (x : Vec d) (k : ℤ) (ξ : Vec d)
    (u : ZeroTraceSobolev (cube x k)) :
    MemLp (fun y ↦ ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) y) 2
      (volume.restrict (cube x k)) :=
  (memLp_two_const_cube x k ξ).add (Lp.memLp _)

/-- `ζ ∈ H¹₀(□_m)` solves `-σ̄_c Δζ = ∇·((k_L - k_c)(ξ + ∇ψ))`. -/
@[expose] noncomputable def twoZeta (M : ABKModel d) (n c L m : ℤ) (ω : ℤ → ShellField d)
    (ξ : Vec d) : ZeroTraceSobolev (cube (latticePt n (0 : Fin d → ℤ)) m) :=
  haveI := neZero_of_model M
  solutionZeroTrace (cube (latticePt n (0 : Fin d → ℤ)) m) (cube_isDomain _ m)
    (fun _ ↦ sigmaBar M c • (1 : Mat d))
    (const_isUniformlyElliptic (Annealed.sigmaBar M c).2 _) 0
    (bandData ω c L _ m (memLp_slope_add_grad _ m ξ (twoPsi M n L m ω ξ)))

/-- `ζ₁ ∈ H¹₀(W_z)` solves `-σ̄_c Δζ₁ = ∇·((k_L - k_c)(I + T) ξ)`. -/
@[expose] noncomputable def twoZetaOne (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (c : ℤ) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ZeroTraceSobolev (cube (latticePt n i.1.1) L) :=
  haveI := neZero_of_model M
  solutionZeroTrace (cube (latticePt n i.1.1) L) (cube_isDomain _ L)
    (fun _ ↦ sigmaBar M c • (1 : Mat d))
    (const_isUniformlyElliptic (Annealed.sigmaBar M c).2 _) 0
    (bandData ω c L _ L
      (memLp_two_const_cube _ L (matVecMul (1 + blockFresh M hs i ω) ξ)))

private theorem memLp_linearCorrection (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (c : ℤ) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemLp (fun x ↦ ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) x +
        ZeroTraceSobolev.toL2 (twoZeta M n c L m ω ξ) x -
        ZeroTraceSobolev.toL2 (twoZetaOne M hs c i ω ξ) x) 2
      (volume.restrict (cube (latticePt n i.1.2) L')) := by
  have h1 : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L :=
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have h2 : cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hr {U : Set (Vec d)} (hU : cube (latticePt n i.1.2) L' ⊆ U) (u : ScalarL2 U) :
      MemLp u 2 (volume.restrict (cube (latticePt n i.1.2) L')) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono hU le_rfl)
  exact ((hr (h1.trans h2) _).add (hr (h1.trans h2) _)).sub (hr h1 _)

/-- `ψ + ζ - ζ₁` on the grandchild `W'`. -/
noncomputable def twoLinearCorrection (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (c : ℤ) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ScalarL2 (cube (latticePt n i.1.2) L') :=
  (memLp_linearCorrection M hs c i ω ξ).toLp _

theorem coeFn_twoLinearCorrection (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (c : ℤ) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    twoLinearCorrection M hs c i ω ξ =ᵐ[volume.restrict (cube (latticePt n i.1.2) L')]
      fun x ↦ ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) x +
        ZeroTraceSobolev.toL2 (twoZeta M n c L m ω ξ) x -
        ZeroTraceSobolev.toL2 (twoZetaOne M hs c i ω ξ) x :=
  MemLp.coeFn_toLp _

/-- The solution with zero slope is linear in a forcing which is linear in `ξ`. -/
private theorem solution_linear_forcing [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (F : Vec d → Vec d → Vec d)
    (hF : ∀ ξ, MemLp (F ξ) 2 (volume.restrict U)) (s : ℝ) (ξ η : Vec d)
    (hlin : ∀ᵐ x ∂volume.restrict U, F (s • ξ + η) x = s • F ξ x + F η x) :
    solutionZeroTrace U hU a ha 0 ((hF (s • ξ + η)).toLp _) =
      s • solutionZeroTrace U hU a ha 0 ((hF ξ).toLp _) +
        solutionZeroTrace U hU a ha 0 ((hF η).toLp _) := by
  have h : (hF (s • ξ + η)).toLp (F (s • ξ + η)) =
      s • (hF ξ).toLp (F ξ) + (hF η).toLp (F η) :=
    MemLp.toLp_congr (hF _) (((hF ξ).const_smul s).add (hF η)) hlin
  have h0 := Model.solutionZeroTrace_smul_add hU ha s 0 0 ((hF ξ).toLp _) ((hF η).toLp _)
  rw [smul_zero, add_zero] at h0
  rw [h]
  exact h0

private theorem matVecMul_linear (A : Mat d) (s : ℝ) (ξ η : Vec d) :
    matVecMul A (s • ξ + η) = s • matVecMul A ξ + matVecMul A η :=
  (Matrix.mulVec_add ..).trans (congrArg (· + _) (Matrix.mulVec_smul ..))

private theorem twoPsi_linear (M : ABKModel d) (n L m : ℤ) (ω : ℤ → ShellField d) (s : ℝ)
    (ξ η : Vec d) :
    twoPsi M n L m ω (s • ξ + η) = s • twoPsi M n L m ω ξ + twoPsi M n L m ω η := by
  have := neZero_of_model M
  exact solution_linear_forcing _ _ (fun ζ x ↦ matVecMul (shellBand ω L m x) ζ)
    (fun ζ ↦ memLp_shellBand_mulVec ω L m (cube_isDomain _ m).2.1
      (cube_isDomain _ m).1.measurableSet (memLp_two_const_cube _ m ζ)) s ξ η
    (ae_of_all _ fun x ↦ matVecMul_linear _ s ξ η)

private theorem twoZeta_linear (M : ABKModel d) (n c L m : ℤ) (ω : ℤ → ShellField d) (s : ℝ)
    (ξ η : Vec d) :
    twoZeta M n c L m ω (s • ξ + η) =
      s • twoZeta M n c L m ω ξ + twoZeta M n c L m ω η := by
  have := neZero_of_model M
  set G : Vec d → VectorL2 (cube (latticePt n (0 : Fin d → ℤ)) m) := fun ζ ↦
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (twoPsi M n L m ω ζ)) with hG
  have hGlin : G (s • ξ + η) = s • G ξ + G η := by
    simp only [hG, twoPsi_linear M n L m ω s ξ η, map_add, map_smul]
  refine solution_linear_forcing _ _ (fun ζ x ↦ matVecMul (shellBand ω c L x) (ζ + G ζ x))
    (fun ζ ↦ memLp_shellBand_mulVec ω c L (cube_isDomain _ m).2.1
      (cube_isDomain _ m).1.measurableSet
      (memLp_slope_add_grad _ m ζ (twoPsi M n L m ω ζ))) s ξ η ?_
  have hae : G (s • ξ + η) =ᵐ[volume.restrict (cube (latticePt n (0 : Fin d → ℤ)) m)]
      fun x ↦ s • G ξ x + G η x := by
    rw [hGlin]
    filter_upwards [Lp.coeFn_add (s • G ξ) (G η), Lp.coeFn_smul s (G ξ)] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  filter_upwards [hae] with x hx
  rw [← matVecMul_linear, hx]
  congr 1
  module

private theorem twoZetaOne_linear (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (c : ℤ) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (s : ℝ) (ξ η : Vec d) :
    twoZetaOne M hs c i ω (s • ξ + η) =
      s • twoZetaOne M hs c i ω ξ + twoZetaOne M hs c i ω η := by
  have := neZero_of_model M
  exact solution_linear_forcing _ _
    (fun ζ x ↦ matVecMul (shellBand ω c L x) (matVecMul (1 + blockFresh M hs i ω) ζ))
    (fun ζ ↦ memLp_shellBand_mulVec ω c L (cube_isDomain _ L).2.1
      (cube_isDomain _ L).1.measurableSet
      (memLp_two_const_cube _ L (matVecMul (1 + blockFresh M hs i ω) ζ))) s ξ η
    (ae_of_all _ fun x ↦ by simp only [matVecMul_linear])

private theorem twoLinearCorrection_linear (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (s : ℝ) (ξ η : Vec d) :
    twoLinearCorrection M hs c i ω (s • ξ + η) =
      s • twoLinearCorrection M hs c i ω ξ + twoLinearCorrection M hs c i ω η := by
  have h1 : cube (latticePt n i.1.2) L' ⊆ cube (latticePt n i.1.1) L :=
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have h2 : cube (latticePt n i.1.1) L ⊆ cube (latticePt n (0 : Fin d → ℤ)) m :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hr {U : Set (Vec d)} (hU : cube (latticePt n i.1.2) L' ⊆ U) (u v w : ScalarL2 U)
      (h : u = s • v + w) :
      ∀ᵐ x ∂volume.restrict (cube (latticePt n i.1.2) L'), u x = s * v x + w x := by
    refine ae_restrict_of_ae_restrict_of_subset hU ?_
    subst h
    filter_upwards [Lp.coeFn_add (s • v) w, Lp.coeFn_smul s v] with x ha hb
    rw [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul]
  apply Lp.ext
  filter_upwards [coeFn_twoLinearCorrection M hs c i ω (s • ξ + η),
    coeFn_twoLinearCorrection M hs c i ω ξ, coeFn_twoLinearCorrection M hs c i ω η,
    Lp.coeFn_add (s • twoLinearCorrection M hs c i ω ξ) (twoLinearCorrection M hs c i ω η),
    Lp.coeFn_smul s (twoLinearCorrection M hs c i ω ξ),
    hr (h1.trans h2) _ _ _ (by rw [twoPsi_linear, map_add, map_smul] :
      ZeroTraceSobolev.toL2 (twoPsi M n L m ω (s • ξ + η)) =
        s • ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) +
          ZeroTraceSobolev.toL2 (twoPsi M n L m ω η)),
    hr (h1.trans h2) _ _ _ (by rw [twoZeta_linear, map_add, map_smul] :
      ZeroTraceSobolev.toL2 (twoZeta M n c L m ω (s • ξ + η)) =
        s • ZeroTraceSobolev.toL2 (twoZeta M n c L m ω ξ) +
          ZeroTraceSobolev.toL2 (twoZeta M n c L m ω η)),
    hr h1 _ _ _ (by rw [twoZetaOne_linear, map_add, map_smul] :
      ZeroTraceSobolev.toL2 (twoZetaOne M hs c i ω (s • ξ + η)) =
        s • ZeroTraceSobolev.toL2 (twoZetaOne M hs c i ω ξ) +
          ZeroTraceSobolev.toL2 (twoZetaOne M hs c i ω η))]
    with x hsum hξ hη hadd hsmul ha hb hc
  rw [hsum, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hξ, hη, ha, hb, hc, smul_eq_mul]
  ring

/-- Well-definedness of the linear slope. -/
theorem existsUnique_twoLinearSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (c : ℤ) (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :
    ∃! S : Mat d, ∀ ξ, matVecMul S ξ =
      affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L')
          (twoLinearCorrection M hs c i ω ξ) - matVecMul (blockFresh M hs i ω) ξ := by
  refine Model.existsUnique_mulVec_of_smul_add _ fun s ξ η ↦ ?_
  rw [twoLinearCorrection_linear, Model.affineSlope_smul_add, matVecMul_linear]
  module

/-- The linear slope `Σ^lin`. -/
noncomputable def twoLinearSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) : Mat d :=
  Classical.choose (existsUnique_twoLinearSlope M hs c i ω)

/-- `Σ^lin ξ = ∇ℓ(ψ + ζ - ζ₁, W') - T ξ`. -/
theorem matVecMul_twoLinearSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (c : ℤ)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (twoLinearSlope M hs c i ω) ξ =
      affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L')
          (twoLinearCorrection M hs c i ω ξ) - matVecMul (blockFresh M hs i ω) ξ :=
  (Classical.choose_spec (existsUnique_twoLinearSlope M hs c i ω)).1 ξ

end AnomalousScaling.TwoLevel
