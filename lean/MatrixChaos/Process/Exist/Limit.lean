module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import Mathlib.MeasureTheory.Function.AEEqFun
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence

/-! # Existence and uniqueness of the dyadic Euler limits

The dyadic Euler products of a driver have an `L²` limit (`sections/06-pf-brownian.tex:12`), and
an `L²` limit of random matrices is unique as an element of `Ω →ₘ[P]`.
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If random matrices have an `L²` limit along a nontrivial filter, then exactly one class
modulo null sets is such a limit. -/
theorem TendstoInL2.existsUnique_aeeqFun {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ} {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : TendstoInL2 P A l L) : ∃! M : Ω →ₘ[P] Matrix (Fin d) (Fin d) ℝ, TendstoInL2 P A l M := by
  have hL : AEStronglyMeasurable L P :=
    show AEStronglyMeasurable (fun ω i j => L ω i j) P from
      (AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j =>
        (h.1 i j).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hae : AEEqFun.mk L hL =ᵐ[P] L := AEEqFun.coeFn_mk L hL
  have hM : TendstoInL2 P A l (AEEqFun.mk L hL) := by
    refine ⟨fun i j => (h.1 i j).ae_eq (hae.symm.mono fun ω hω => by rw [hω]), fun i j => ?_⟩
    exact (h.2 i j).congr fun n => eLpNorm_congr_ae (hae.symm.mono fun ω hω => by rw [hω])
  exact ⟨_, hM, fun M hM' => AEEqFun.ext (hM'.ae_eq hM)⟩

/-- If `β G` is an Euler driver on `[0, T]`, then the Euler products of `β G` over the dyadic
partitions of `[0, T]` converge in `L²`. -/
theorem IsEulerDriver.exists_tendstoInL2_eulerProduct {T : ℝ≥0} {C₀ β : ℝ}
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
    (h : IsEulerDriver P T C₀ (fun t ω => β • G t ω) Sig) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct G β T (2 ^ n)) atTop L := by
  have := h.isProbabilityMeasure
  have e : ∀ N, eulerProduct (fun t ω => β • G t ω) 1 T N = eulerProduct G β T N := fun N => by
    funext ω
    simp only [eulerProduct, meshIncrement, one_smul, smul_sub]
  simpa only [e] using h.exists_limit_dyadic

end MatrixChaos
