module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxStreamBarrier
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.LocalizedTailData
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ResolventTail
public import MarkovProcess.Killed.GluingLocal
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxStreamLower
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxStreamGeneralDomain
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxStreamPenalization
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.CruxUpperProcess

/-!
# Killed resolvent comparison for localized split coefficients

The exterior penalization bound uses a uniform tail on the next exhaustion
cube. The lower bound uses the excessive barrier of the same analytic resolvent.

Adapted from the Superdiffusion library:
`Algsuperdiff/StochasticProcess/Common/DivergenceForm/WholeSpace/CruxStreamGeneralDomain.lean`,
`Algsuperdiff/StochasticProcess/Common/DivergenceForm/WholeSpace/CruxStreamPenalization.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Filter Homogenization MarkovProcess
  MarkovProcess.Semigroup MarkovProcess.SubMarkovKernelSemigroup MeasureTheory Set Topology
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal ZeroAtInfty

variable {d : ℕ} [NeZero d]

private theorem penalizedResolvent_le_cube_add_tail (A : WholeSpaceAnalyticData d)
    (Lsplit : WholeSpaceLocalizedSplitData A) {V : Set (Vec d)} (hV : IsOpen V)
    (v : ℕ) (hVcube : V ⊆ wholeSpaceCube d v) (n : ℕ) (mu : PositiveShift)
    {f : Vec d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hf1 : ∀ y, |f y| ≤ 1) (hfsupp : ∀ᵐ y ∂volume, y ∉ V → f y = 0)
    {e : ℝ} (he : 0 ≤ e)
    (htail : ∀ y ∈ wholeSpaceCube d (v + 1),
      Lsplit.tail ⟨(mu : ℝ) + n, add_pos_of_pos_of_nonneg mu.property
        (Nat.cast_nonneg n)⟩ y 1 ≤ e)
    {x : Vec d} (hx : x ∈ wholeSpaceCube d v) :
    (A.analyticPenalizedResolvent hV n mu f hf hf1 x).toReal ≤
      A.analyticPenalizedCubeResolvent hV n mu f hf hf1 (v + 1) x + e / (mu : ℝ) := by
  have ht := A.tendsto_analyticPenalizedCubeResolvent hV n mu hf hf0 zero_le_one hf1 x
  exact le_of_tendsto' (ht.comp (Filter.tendsto_add_atTop_nat (v + 2))) fun k =>
    A.analyticPenalizedCube_le_next_add_localizedTail_of_subset Lsplit e he hV v hVcube
      n k mu hf hf0 hf1 hfsupp htail hx

private theorem iInf_penalizedResolvent_le_barrier (A : WholeSpaceAnalyticData d)
    (Lsplit : WholeSpaceLocalizedSplitData A) (P : WholeSpaceBarrierData A)
    {x : Vec d} (hx : x ∈ P.V) {D : ℝ} (hD : 0 < D) (hfD : ∀ y, |P.f y| ≤ D)
    (htail : ∀ v : ℕ, ∀ mu : PositiveShift,
      ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
        (∀ n, 0 ≤ e n) ∧ ∀ (n : ℕ) y, y ∈ wholeSpaceCube d (v + 1) →
          Lsplit.tail ⟨(mu : ℝ) + n, add_pos_of_pos_of_nonneg mu.property
            (Nat.cast_nonneg n)⟩ y 1 ≤ e n) :
    (⨅ n : ℕ, (A.analyticPenalizedResolvent P.hV.isOpen n P.lam P.f P.hf hfD x).toReal)
      ≤ P.utilde x := by
  let v := partCubeIndex P.hV
  have hVcube : P.V ⊆ wholeSpaceCube d v := subset_wholeSpaceCube_partCubeIndex P.hV
  obtain ⟨e, he, he0, hbound⟩ := htail v P.lam
  let g : Vec d → ℝ := fun y => D⁻¹ * P.f y
  have hg : Measurable g := P.hf.const_smul D⁻¹
  have hg0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (inv_nonneg.mpr hD.le) (P.hf0 y)
  have hg1 : ∀ y, |g y| ≤ 1 := by
    intro y
    change |D⁻¹ * P.f y| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hD)]
    calc
      D⁻¹ * |P.f y| ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left (hfD y) (inv_nonneg.mpr hD.le)
      _ = 1 := inv_mul_cancel₀ hD.ne'
  have hgsupp : ∀ᵐ y ∂volume, y ∉ P.V → g y = 0 := by
    filter_upwards [P.hfV] with y hy hynot
    change D⁻¹ * P.f y = 0
    rw [hy, Set.indicator_of_notMem hynot, mul_zero]
  let error : ℕ → ℝ := fun n => D * (e n / (P.lam : ℝ))
  have herror : Tendsto error atTop (nhds 0) := by
    simpa only [error, zero_div, mul_zero] using (he.div_const (P.lam : ℝ)).const_mul D
  refine A.iInf_toReal_analyticPenalizedResolvent_le_of_isRepresentative_of_error
    P.hV v hVcube P.lam P.hf P.hf0 hD hfD P.hutildeCont.continuousOn P.hutildeRep
    hx error herror (Eventually.of_forall ?_)
  intro n
  have hscaleRes :
      (A.analyticPenalizedResolvent P.hV.isOpen n P.lam P.f P.hf hfD x).toReal =
        D * (A.analyticPenalizedResolvent P.hV.isOpen n P.lam g hg hg1 x).toReal := by
    have h := A.toReal_analyticPenalizedResolvent_smul P.hV.isOpen n P.lam
      hD.le hg hg0 zero_le_one hg1 x
    simpa only [g, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul, mul_one] using h
  have hscaleCube :
      A.analyticPenalizedCubeResolvent P.hV.isOpen n P.lam P.f P.hf hfD (v + 1) x =
        D * A.analyticPenalizedCubeResolvent P.hV.isOpen n P.lam g hg hg1 (v + 1) x := by
    have h := A.analyticPenalizedCubeResolvent_smul P.hV.isOpen n P.lam D hg hg1
      (fun y => by
        rw [abs_mul, abs_of_pos hD]
        exact mul_le_mul_of_nonneg_left (hg1 y) hD.le) (v + 1) x
    simpa only [g, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul, mul_one,
      abs_of_pos hD] using h
  rw [hscaleRes, hscaleCube, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (penalizedResolvent_le_cube_add_tail A Lsplit P.hV.isOpen v hVcube n P.lam
      hg hg0 hg1 hgsupp (he0 n) (hbound n) (hVcube hx)) hD.le

/-- On a bounded open convex part domain with a continuous zero-trace
representative, the killed resolvent equals that representative at every
interior start. -/
theorem killedResolvent_eq_partResolvent_of_localized (A : WholeSpaceAnalyticData d)
    (Lsplit : WholeSpaceLocalizedSplitData A) (B : WholeSpaceC0BarrierData A)
    (hreg : B.resolvent.OnePointRegular) (hcons : B.resolvent.kernelSemigroup.IsConservative)
    (hid : A.KernelResolventIdentifiesAnalyticMinimal B.resolvent)
    (P : WholeSpaceBarrierData A)
    (htail : ∀ v : ℕ, ∀ mu : PositiveShift,
      ∃ e : ℕ → ℝ, Tendsto e atTop (nhds 0) ∧
        (∀ n, 0 ≤ e n) ∧ ∀ (n : ℕ) y, y ∈ wholeSpaceCube d (v + 1) →
          Lsplit.tail ⟨(mu : ℝ) + n, add_pos_of_pos_of_nonneg mu.property
            (Nat.cast_nonneg n)⟩ y 1 ≤ e n)
    {x : Vec d} (hx : x ∈ P.V) :
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    IsConservative.killedResolvent B.resolvent.onePointKernelSemigroup
      B.resolvent.isConservative_onePointKernelSemigroup
      (((↑) : Vec d → OnePoint (Vec d)) '' P.V)
      (OnePoint.isOpen_image_coe.mpr P.hV.isOpen) (P.lam : ℝ)
      (PositiveC0ContractiveResolvent.onePointLiveExtension
        (fun y => ENNReal.ofReal (P.f y))) (x : OnePoint (Vec d)) = ENNReal.ofReal (P.utilde x) := by
  let := hreg.metricSpace
  let := hreg.completeSpace
  have hD : 0 < max P.D 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hfD : ∀ y, |P.f y| ≤ max P.D 1 := fun y => (P.hfD y).trans (le_max_left _ _)
  exact le_antisymm
    (P.killedResolvent_le_ofReal_of_iInf_le B.resolvent hreg hcons hid hD.le hfD
      (iInf_penalizedResolvent_le_barrier A Lsplit P hx hD hfD htail))
    (P.killedResolvent_ge_partResolvent_wholeSpace_of_c0Barrier B B.resolvent hreg hid
      (fun _ _ => rfl) hx)

end SpontaneousStochasticity.Viscous
