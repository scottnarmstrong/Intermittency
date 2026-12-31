module

public import Algsuperdiff.Assumptions.ShellField.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Evaluation sigma algebras for the local shell topology -/

public section

open MeasureTheory MeasurableSpace Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ}

private theorem secondCountable_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] : SecondCountableTopology (Vec d →L[ℝ] F) :=
  (ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := F) (Fin d)).toHomeomorph.secondCountableTopology

private theorem measurable_local_derivative {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {U : Set (Vec d)} (hU : IsOpen U)
    {f : Ω → Vec d → F} {D : Ω → Vec d → (Vec d →L[ℝ] F)}
    (hf : ∀ x ∈ U, Measurable fun ω ↦ f ω x)
    (hD : ∀ ω x, HasFDerivAt (f ω) (D ω x) x)
    {x : Vec d} (hx : x ∈ U) :
    Measurable fun ω ↦ D ω x := by
  classical
  let b := Pi.basisFun ℝ (Fin d)
  let e (A : Vec d →L[ℝ] F) : Fin d → F := fun i ↦ A (b i)
  have he : MeasurableEmbedding e := by
    refine Continuous.measurableEmbedding (continuous_pi fun i ↦
      (ContinuousLinearMap.apply ℝ F (b i)).continuous) ?_
    intro A B h
    apply ContinuousLinearMap.coe_injective
    exact b.ext fun i ↦ congrFun h i
  apply he.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro i
  let p (n : ℕ) : Vec d := x + (n : ℝ)⁻¹ • b i
  have hp : Tendsto p atTop (𝓝 x) := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hp' := (tendsto_const_nhds (x := x)).add (h.smul_const (b i))
    rw [zero_smul, add_zero] at hp'
    exact hp'
  have hmem : ∀ᶠ n in atTop, p n ∈ U := hp.eventually (hU.mem_nhds hx)
  let q (n : ℕ) : Vec d := if p n ∈ U then p n else x
  have hq (n : ℕ) : q n ∈ U := by
    dsimp [q]
    split_ifs with h
    · exact h
    · exact hx
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ (n : ℝ) • (f ω (q n) - f ω x))
    (fun n ↦ ((hf _ (hq n)).sub (hf x hx)).const_smul _) ?_
  apply tendsto_pi_nhds.mpr
  intro ω
  refine ((hD ω x).lim_real (b i) |>.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [hmem] with n hn
  simp only [Function.comp_apply, q, ite_eq_left hn, p]

/-- The local compact-open `C²` topology on shell fields, obtained by restricting the
value and both derivative fields to `U`. -/
@[expose, reducible] noncomputable def localShellTopology (U : Set (Vec d)) :
    TopologicalSpace (ShellField d) :=
  let inc : C(U, Vec d) := ⟨Subtype.val, continuous_subtype_val⟩
  TopologicalSpace.induced (fun j : ShellField d ↦
    (j.1.1.comp inc, (j.deriv.comp inc, j.secondDeriv.comp inc))) inferInstance

/-- Section 2.1 (evaluation borel). On an open set, point values alone generate the Borel sigma
algebra of the local `C²` topology. -/
theorem borel_localShellTopology (U : Set (Vec d)) (hU : IsOpen U) :
    @borel (ShellField d) (localShellTopology U) =
      ⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : SecondCountableTopology (Mat d) := inferInstanceAs
    (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : NormedAddCommGroup (Mat d) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Mat d) := Matrix.normedSpace
  let : MeasurableSpace (Mat d) := Homogenization.instMeasurableSpaceMat d
  let : BorelSpace (Mat d) := ⟨BorelSpace.measurable_eq (α := Fin d → Fin d → ℝ)⟩
  let : FiniteDimensional ℝ (Mat d) := Matrix.finiteDimensional
  let : NormedAddCommGroup (Vec d →L[ℝ] Mat d) := shellFieldNormedAddCommGroup d
  let : NormedSpace ℝ (Vec d →L[ℝ] Mat d) := shellFieldNormedSpace d
  let finiteD : FiniteDimensional ℝ (Vec d →L[ℝ] Mat d) := ContinuousLinearMap.finiteDimensional
  have secondD : SecondCountableTopology (Vec d →L[ℝ] Mat d) :=
    secondCountable_clm (F := Mat d)
  let : SecondCountableTopology (Vec d →L[ℝ] Mat d) := secondD
  let : SecondCountableTopology (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
    @secondCountable_clm d (Vec d →L[ℝ] Mat d)
      (shellFieldNormedAddCommGroup d) (shellFieldNormedSpace d) secondD
  let : MeasurableSpace (Vec d →L[ℝ] Mat d) := borel _
  let : BorelSpace (Vec d →L[ℝ] Mat d) := ⟨rfl⟩
  let : MeasurableSpace (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) := borel _
  let : BorelSpace (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) := ⟨rfl⟩
  let m := ⨆ x ∈ U, MeasurableSpace.comap (fun j : ShellField d ↦ j x) inferInstance
  let : MeasurableSpace (ShellField d) := m
  have hval (x : Vec d) (hx : x ∈ U) : Measurable (fun j : ShellField d ↦ j x) :=
    measurable_iff_comap_le.mpr (show _ ≤ m from le_iSup₂ (f := fun z (_ : z ∈ U) ↦
      MeasurableSpace.comap (fun j : ShellField d ↦ j z) inferInstance) x hx)
  have hder (x : Vec d) (hx : x ∈ U) :
      Measurable (fun j : ShellField d ↦ j.deriv x) :=
    @measurable_local_derivative d (ShellField d) (Mat d) m Matrix.normedAddCommGroup
      Matrix.normedSpace Matrix.finiteDimensional (Homogenization.instMeasurableSpaceMat d)
      ⟨BorelSpace.measurable_eq (α := Fin d → Fin d → ℝ)⟩ U hU _ _ hval
      (fun j x ↦ j.hasFDerivAt x) x hx
  have hsecond (x : Vec d) (hx : x ∈ U) :
      Measurable (fun j : ShellField d ↦ j.secondDeriv x) :=
    @measurable_local_derivative d (ShellField d) (Vec d →L[ℝ] Mat d) m
      (shellFieldNormedAddCommGroup d) (shellFieldNormedSpace d) finiteD (borel _)
      ⟨rfl⟩ U hU _ _ hder (fun j x ↦ j.deriv_hasFDerivAt x) x hx
  rw [localShellTopology, borel_comap, ← BorelSpace.measurable_eq]
  apply le_antisymm
  · apply measurable_iff_comap_le.mp
    exact (ContinuousMap.measurable_iff_eval.2 fun (x : U) ↦ hval x x.2).prodMk
      ((ContinuousMap.measurable_iff_eval.2 fun (x : U) ↦ hder x x.2).prodMk
        (ContinuousMap.measurable_iff_eval.2 fun (x : U) ↦ hsecond x x.2))
  · apply iSup₂_le
    intro x hx
    rw [← measurable_iff_comap_le]
    exact (ContinuousMap.measurable_eval (⟨x, hx⟩ : U)).comp
      (measurable_fst.comp (comap_measurable _))

end AZCondensed
