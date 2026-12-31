module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Consequences of entrywise `L²` convergence of random matrices

Uniqueness of the limit, convergence in measure and a.e. convergence along a subsequence, and the
componentwise criteria for convergence in measure.

`Matrix (Fin d) (Fin d) ℝ` carries no default distance, so convergence in measure of random
matrices is stated for `Matrix.of.symm`, with values in `Fin d → Fin d → ℝ`. This type is
definitionally the matrix type (same σ-algebra and topology): to use a lemma about a metric space
`E` on matrix-valued variables, pass `(E := Fin d → Fin d → ℝ)`.

No measurability of the approximating matrices is assumed: `eLpNorm` is `∞` on functions which are
not a.e. strongly measurable, so `TendstoInL2` already carries what is needed. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {l : Filter ι}

/-- Convergence in measure of a finite family follows from that of its components. -/
theorem tendstoInMeasure_pi {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ k, PseudoEMetricSpace (E k)]
    {X : ι → Ω → ∀ k, E k} {Xlim : Ω → ∀ k, E k}
    (h : ∀ k, TendstoInMeasure P (fun n ω => X n ω k) l fun ω => Xlim ω k) :
    TendstoInMeasure P X l Xlim := by
  intro ε hε
  have hsum : Tendsto (fun n => ∑ k, P {ω | ε ≤ edist (X n ω k) (Xlim ω k)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ => h k ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le P _)
  obtain ⟨k, -, hk⟩ := (Finset.le_sup_iff (show (⊥ : ℝ≥0∞) < ε from hε)).1 hω
  exact Set.mem_iUnion.2 ⟨k, hk⟩

/-- Convergence in measure of a pair follows from that of the two components. -/
theorem tendstoInMeasure_prodMk {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {X : ι → Ω → E} {Y : ι → Ω → F} {Xlim : Ω → E} {Ylim : Ω → F}
    (hX : TendstoInMeasure P X l Xlim) (hY : TendstoInMeasure P Y l Ylim) :
    TendstoInMeasure P (fun n ω => (X n ω, Y n ω)) l fun ω => (Xlim ω, Ylim ω) := by
  intro ε hε
  have hsum := (hX ε hε).add (hY ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  exact le_max_iff.1 (show ε ≤ max (edist (X n ω) (Xlim ω)) (edist (Y n ω) (Ylim ω)) from hω)

variable {d : ℕ} {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ} {L L' : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- An `L²` limit of random matrices is a.e. measurable. -/
theorem TendstoInL2.aemeasurable (h : TendstoInL2 P A l L) : AEMeasurable L P :=
  show AEMeasurable (fun ω => Matrix.of.symm (L ω)) P from
    .of_eval fun i => .of_eval fun j => (h.1 i j).aestronglyMeasurable.aemeasurable

/-- `L²` limits of random matrices are unique up to null sets. -/
theorem TendstoInL2.ae_eq [l.NeBot] (h : TendstoInL2 P A l L) (h' : TendstoInL2 P A l L') :
    L =ᵐ[P] L' := by
  have key : ∀ i j, (fun ω => L ω i j) =ᵐ[P] fun ω => L' ω i j := by
    intro i j
    have hlim := (h'.2 i j).add (h.2 i j)
    rw [add_zero] at hlim
    have h0 : eLpNorm ((fun ω => L ω i j) - fun ω => L' ω i j) 2 P = 0 := by
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun n => ?_)
      have hsplit : ((fun ω => L ω i j) - fun ω => L' ω i j) =
          (fun ω => A n ω i j - L' ω i j) - fun ω => A n ω i j - L ω i j := by
        funext ω
        simp only [Pi.sub_apply]
        ring
      rw [hsplit]
      exact eLpNorm_sub_le one_le_two
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).1 h0] with ω hω
    exact sub_eq_zero.1 hω
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with ω hω
  exact Matrix.ext hω

/-- `L²` convergence of random matrices implies convergence in measure. -/
theorem TendstoInL2.tendstoInMeasure (h : TendstoInL2 P A l L) :
    TendstoInMeasure P (fun n ω => Matrix.of.symm (A n ω)) l fun ω => Matrix.of.symm (L ω) :=
  tendstoInMeasure_pi fun i => tendstoInMeasure_pi fun j =>
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (h.2 i j)

/-- An `L²`-convergent sequence of random matrices has an a.e. convergent subsequence. -/
theorem TendstoInL2.exists_seq_ae_tendsto {A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : TendstoInL2 P A atTop L) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n => A (φ n) ω) atTop (𝓝 (L ω)) :=
  h.tendstoInMeasure.exists_seq_tendsto_ae

end MatrixChaos
