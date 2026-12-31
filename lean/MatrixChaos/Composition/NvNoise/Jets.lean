module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MatrixChaos.Separable.Smooth.Version.Coordinate
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate jets of a smooth field

`jet X a ω y` is the iterated derivative of order `a.1` of the component `a.2.1` of the smooth field
`X · · ω`, in the coordinate directions `a.2.2`. Its derivative in direction `j` is the jet with
`j` prepended.

# Measurability of the jets

The jets of a smooth family that is measurable in the sample at each point are measurable, as
limits of difference quotients.
-/

public section

namespace MatrixChaos.NvNoise

section

open MeasureTheory Set

/-- Index of a coordinate jet: order `n`, a component and `n` coordinate directions. -/
abbrev Idx (d : ℕ) := Σ n : ℕ, Fin d × (Fin n → Fin d)

/-- Prepend a coordinate direction. -/
@[expose] def Idx.next {d : ℕ} (j : Fin d) (a : Idx d) : Idx d :=
  ⟨a.1 + 1, a.2.1, Fin.cons (α := fun _ => Fin d) j a.2.2⟩

variable {d : ℕ} {Ω : Type*}
  (X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ)

/-- The coordinate jet `∂_{a.2.2} X_{a.2.1}`. -/
@[expose] noncomputable def jet (a : Idx d) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  iteratedFDeriv ℝ a.1 (fun x => X a.2.1 x ω) y (fun k => EuclideanSpace.single (a.2.2 k) 1)

variable {X}

theorem contDiff_jet (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω) (a : Idx d) (ω : Ω) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => jet X a ω y :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin a.1 => EuclideanSpace ℝ (Fin d)) ℝ
    (fun k => EuclideanSpace.single (a.2.2 k) 1)).contDiff.comp
    ((hs a.2.1 ω).iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := a.1) (by simp))

theorem fderiv_jet_single (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω) (a : Idx d) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    fderiv ℝ (fun y => jet X a ω y) y (EuclideanSpace.single j 1) = jet X (Idx.next j a) ω y := by
  have hF : DifferentiableAt ℝ (iteratedFDeriv ℝ a.1 fun x => X a.2.1 x ω) y :=
    (((hs a.2.1 ω).iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := a.1) (by simp))).differentiable
      (by simp) y
  have h := hF.iteratedFDeriv_succ_apply_left' (m := fun k =>
    EuclideanSpace.single ((Fin.cons (α := fun _ => Fin d) j a.2.2 : Fin (a.1 + 1) → Fin d) k) 1)
  have e : jet X (Idx.next j a) ω y = iteratedFDeriv ℝ (a.1 + 1) (fun x => X a.2.1 x ω) y
      (fun k => EuclideanSpace.single
        ((Fin.cons (α := fun _ => Fin d) j a.2.2 : Fin (a.1 + 1) → Fin d) k) 1) := rfl
  rw [e, h]
  simp only [Fin.cons_zero]
  rfl

theorem hasFDerivAt_jet (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω) (a : Idx d) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y => jet X a ω y)
      (Smooth.spatialCoordinateDerivative fun j => jet X (Idx.next j a) ω y) y := by
  refine ((contDiff_jet hs a ω).differentiable (by simp) y).hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun j => ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    Smooth.spatialCoordinateDerivative_single, fderiv_jet_single hs]

/-- The increment of a jet along a segment is the integral of the next jets. -/
theorem jet_segment (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω) (a : Idx d) (ω : Ω)
    (y w : EuclideanSpace ℝ (Fin d)) :
    jet X a ω (y + w) - jet X a ω y =
      ∫ t in (0 : ℝ)..1, ∑ j, w j * jet X (Idx.next j a) ω (y + t • w) := by
  have hder (t : ℝ) : HasDerivAt (fun t : ℝ => jet X a ω (y + t • w))
      (∑ j, w j * jet X (Idx.next j a) ω (y + t • w)) t := by
    have hl : HasDerivAt (fun t : ℝ => y + t • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add y
    have h := (hasFDerivAt_jet hs a ω (y + t • w)).comp_hasDerivAt t hl
    simp only [Smooth.spatialCoordinateDerivative_apply, smul_eq_mul] at h
    exact h
  have hc : Continuous fun t : ℝ => ∑ j, w j * jet X (Idx.next j a) ω (y + t • w) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((contDiff_jet hs _ ω).continuous.comp (by fun_prop))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (hc.intervalIntegrable 0 1)
  simpa using this.symm

end

section

open MeasureTheory Filter Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Fin d → EuclideanSpace ℝ (Fin d) → Ω → ℝ}

theorem measurable_jet (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) fun x => X i x ω)
    (hX : ∀ i y, Measurable (X i y)) (a : Idx d) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω => jet X a ω y := by
  obtain ⟨n, i, m⟩ := a
  induction n generalizing y with
  | zero => simpa [jet, iteratedFDeriv_zero_apply] using hX i y
  | succ n ih =>
    have hm : (⟨n + 1, i, m⟩ : Idx d) = Idx.next (m 0) ⟨n, i, Fin.tail m⟩ := by
      simp only [Idx.next, Fin.cons_self_tail]
    rw [hm]
    set j := m 0
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
    have hq (ω : Ω) : Tendsto (fun k : ℕ => ((k : ℝ) + 1) *
        (jet X ⟨n, i, Fin.tail m⟩ ω (y + (1 / ((k : ℝ) + 1)) • e) -
          jet X ⟨n, i, Fin.tail m⟩ ω y)) atTop (𝓝 (jet X (Idx.next j ⟨n, i, Fin.tail m⟩) ω y)) := by
      have hd : HasFDerivAt (fun y => jet X ⟨n, i, Fin.tail m⟩ ω y)
          (fderiv ℝ (fun y => jet X ⟨n, i, Fin.tail m⟩ ω y) y) y :=
        ((contDiff_jet hs ⟨n, i, Fin.tail m⟩ ω).differentiable (by simp) y).hasFDerivAt
      have hd' : HasFDerivAt (fun y => jet X ⟨n, i, Fin.tail m⟩ ω y)
          (fderiv ℝ (fun y => jet X ⟨n, i, Fin.tail m⟩ ω y) y) (y + (0 : ℝ) • e) := by
        simpa using hd
      have hl : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
        simpa using HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) e)
      have h1 := HasDerivAt.tendsto_slope_zero (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd' hl)
      rw [← fderiv_jet_single hs]
      have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          .of_forall fun k => show 1 / ((k : ℝ) + 1) ≠ 0 by positivity⟩
      refine (h1.comp h2).congr fun k => ?_
      simp [smul_eq_mul]
    exact measurable_of_tendsto_metrizable (fun k => measurable_const.mul
      ((ih (y + (1 / ((k : ℝ) + 1)) • e) (Fin.tail m)).sub (ih y (Fin.tail m)))) (tendsto_pi_nhds.2 hq)

end

end MatrixChaos.NvNoise
