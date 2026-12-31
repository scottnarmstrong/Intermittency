module

public import AZCondensed.Local.ShellB.ComparisonData
import AZCondensed.Prelim.Cubes.Geometry

/-! The Poisson correction and the resulting forcing field of the fresh comparison. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

/-- A shell multiplies square-integrable fields on bounded sets. -/
theorem memVectorL2_shell_mul {S : Set (Vec d)}
    (hS : Bornology.IsBounded S) (K : ShellField d) {f : Vec d → Vec d}
    (hf : MemVectorL2 S f) : MemVectorL2 S (fun y ↦ matVecMul (K y) (f y)) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  apply memLp_pi_iff.2
  intro a
  refine memLp_finsetSum Finset.univ fun b _ ↦ ?_
  have hK : Continuous (fun x ↦ K x a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp K.1.1.continuous)
  obtain ⟨C, hC⟩ := hS.isCompact_closure.exists_bound_of_continuousOn hK.continuousOn
  have htop : MemLp (fun x ↦ K x a b) ⊤ (volume.restrict S) :=
    MemLp.of_bound hK.aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  exact htop.fun_mul (r := 2) (memLp_pi_iff.mp hf b)

/-- The zero-trace solution `φ` from the proof of Lemma 7.1. -/
@[expose] noncomputable def freshComparisonCorrection (M : ABKModel d)
    (z x : Vec d) (m i L : ℤ) (hx : x ∈ cube z (m - 2))
    (ω : ℤ → ShellField d) (η : Vec d) :
    let q := freshComparisonWindow z x m i
    ZeroTraceSobolev (cube q.1 q.2) :=
  letI : NeZero d := neZero_of_model M
  let q := freshComparisonWindow z x m i
  let Q := cube q.1 q.2
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain q.1 q.2).1, (Model.cube_isDomain q.1 q.2).2.1⟩
  let r := freshComparisonHarmonicDefect M z x m i hx ω η
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r)
  let K := ShellField.sum (Finset.Ioc L m) ω
  let F := fun y ↦ matVecMul (K y) (G y)
  have hF : MemVectorL2 Q F := memVectorL2_shell_mul hQ.2 K (Lp.memLp G)
  shellComparisonPoisson hQ (hF.toLp F)

/-- The full comparison forcing `K ∇(H_Q U) + ∇φ` of the proof of Lemma 7.1. -/
@[expose] noncomputable def freshComparisonForcing (M : ABKModel d)
    (z x : Vec d) (m i L : ℤ) (hx : x ∈ cube z (m - 2))
    (ω : ℤ → ShellField d) (η : Vec d) (y : Vec d) : Vec d :=
  let r := freshComparisonHarmonicDefect M z x m i hx ω η
  let φ := freshComparisonCorrection M z x m i L hx ω η
  let K := ShellField.sum (Finset.Ioc L m) ω
  matVecMul (K y) (harmonicCubeGrad M z m ω η y -
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient r) y) +
    hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient φ) y

/-- The full forcing belongs to `L²` on the larger comparison window. -/
theorem memVectorL2_freshComparisonForcing (M : ABKModel d)
    (z x : Vec d) (m i L : ℤ) (hx : x ∈ cube z (m - 2))
    (ω : ℤ → ShellField d) (η : Vec d) :
    let q := freshComparisonWindow z x m i
    MemVectorL2 (cube q.1 q.2) (freshComparisonForcing M z x m i L hx ω η) := by
  intro q
  let Q := cube q.1 q.2
  have hG := memVectorL2_harmonicCubeGrad M z m ω η
  have hGQ : MemVectorL2 Q (harmonicCubeGrad M z m ω η) :=
    hG.mono_measure (Measure.restrict_mono_set _ (freshComparisonWindow_subset z x m i hx))
  exact (memVectorL2_shell_mul (Model.cube_isDomain q.1 q.2).2.1 _
    (hGQ.sub (Lp.memLp _))).add (Lp.memLp _)

/-- The forcing is square-integrable on the test cube. -/
theorem memVectorL2_freshComparisonForcing_on_cube (M : ABKModel d)
    (z x : Vec d) (m i L : ℤ) (hx : x ∈ cube z (m - 2))
    (hsub : cube x i ⊆ cube z m) (ω : ℤ → ShellField d) (η : Vec d) :
    MemVectorL2 (cube x i) (freshComparisonForcing M z x m i L hx ω η) := by
  refine (memVectorL2_freshComparisonForcing M z x m i L hx ω η).mono_measure
    (Measure.restrict_mono_set _ ?_)
  unfold freshComparisonWindow
  split_ifs
  · exact (Prelim.cube_subset_cube_iff (by omega) x x).2 (by
      rw [sub_self, norm_zero, mul_zero, sub_nonneg]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  · exact hsub

/-- The product of the fresh block and a constant slope has finite energy on a cube. -/
theorem memVectorL2_freshSlopeForce (x : Vec d) (i L m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    MemVectorL2 (cube x i) (fun y ↦ matVecMul (ShellField.sum (Finset.Ioc L m) ω y) ξ) := by
  have : IsFiniteMeasure (volumeMeasureOn (cube x i)) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain x i).2.1.measure_lt_top.ne
  have hξ : MemVectorL2 (cube x i) (fun _ ↦ ξ) := memVectorL2_const ξ
  exact memVectorL2_shell_mul (Model.cube_isDomain x i).2.1 _ hξ

end AZCondensed.Local
