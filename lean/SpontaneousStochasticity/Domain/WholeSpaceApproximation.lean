module

public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Interfaces.Killedgraph
import SpontaneousStochasticity.Energyform.EnergyIdentity
import SpontaneousStochasticity.Energyform.Resolvent
import SpontaneousStochasticity.Invariance.InviscidL2
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.Scalar.StrongLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-! # Unit viscous resolvents on the whole space -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Energyform Interfaces.Invariance Interfaces.Killedgraph
open scoped Distributions NNReal RealInnerProductSpace Topology

private theorem domain_weak_unit_energy_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f u : H) {e : ℝ} (he : 0 ≤ e)
    (h : ‖u‖ ^ 2 + e = inner ℝ f u) :
    ‖u‖ ≤ ‖f‖ ∧ 2 * e ≤ ‖f‖ ^ 2 := by
  have hc := real_inner_le_norm f u
  rw [← h] at hc
  constructor
  · by_contra! hlt
    have hm := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (norm_nonneg f) hlt)
    nlinarith only [hm, hc, he]
  · nlinarith only [hc, sq_nonneg (‖f‖ - ‖u‖), sq_nonneg ‖u‖]

private theorem domain_laplace_unit_tendsto {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Sν : Ioi (0 : ℝ) → StronglyContinuousContractionSemigroup H)
    (S : StronglyContinuousContractionSemigroup H) (f : H)
    (h : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun ν => Sν ν t f) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (S t f))) :
    Tendsto (fun ν => ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Sν ν t.toNNReal f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-t) • S t.toNNReal f)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t) * ‖f‖)
  · refine .of_forall fun ν => ?_
    exact (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.smul
      ((Sν ν).continuous_operator_toNNReal f).aestronglyMeasurable
  · refine .of_forall fun ν => .of_forall fun t => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((Sν ν).norm_apply_le _ _) (Real.exp_nonneg _)
  · simpa only [neg_one_mul] using (exp_neg_integrableOn_Ioi 0 one_pos).mul_const ‖f‖
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h t.toNNReal (Real.toNNReal_pos.mpr ht)).const_smul _

/-- The viscous unit Laplace resolvents converge strongly to the path generator resolvent on the
whole space and satisfy the weak equation and the two bounds in sections/10-currents.tex:459–464. -/
theorem domain_approx_wholeSpace {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A)
    (f u : ScalarL2 (Set.univ : Set (Vec d)))
    (hu : isKilledGraphResolvent (L j) ⊤ 1 f u) :
    let k : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
    ∃ (Sν : Ioi (0 : ℝ) → StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
      (D : Ioi (0 : ℝ) → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ ν, isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg k ν) (Sν ν)) ∧
      let v ν := ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Sν ν t.toNNReal f
      Tendsto v (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
      ∀ ν, isWholeSpaceWeakResolvent hg k ν 1 f (v ν, D ν) ∧
        ‖v ν‖ ≤ ‖f‖ ∧ 2 * ν.1 * ‖D ν‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  classical
  intro k
  let hI := Invariance.dissInvarianceIiStmt_cond
  obtain ⟨hν, hS⟩ := hI.2 d hd gamma hg
  obtain ⟨S, hS, _⟩ := hS P A hAreg L hL j
  let Sν ν := (hν k ν).exists.choose
  have hSν ν : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg k ν) (Sν ν) :=
    (hν k ν).exists.choose_spec
  let one : PositiveShift := ⟨1, one_pos⟩
  have huS := (Killedgraph.killedgraph_resolvent_iff S (fun g => (hS g).1) one f u).mp hu
  have ht (t : ℝ≥0) (ht : 0 < t) :=
    ((Scalar.dissipationIiStmt_cond hI) d hd gamma hg P A hAreg L hL j f t ht _
      (hS f).1).1 (fun ν t => Sν ν t f) (fun ν => (hSν ν f).1)
  have hlap (T : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d)))) :
      T.resolvent one f = ∫ t in Ioi (0 : ℝ), Real.exp (-t) • T t.toNNReal f := by
    simpa only [one, StronglyContinuousContractionSemigroup.laplaceIntegrand, neg_one_mul] using
      T.resolvent_apply one f
  have hD (ν : Ioi (0 : ℝ)) :
      ∃ D, isWholeSpaceWeakResolvent hg k ν 1 f ((Sν ν).resolvent one f, D) := by
    obtain ⟨⟨v, D⟩, h, rfl⟩ := Energyform.dissResolvent_density hd hg k ν one f (Sν ν) (hSν ν)
    exact ⟨D, h⟩
  choose D hD using hD
  refine ⟨Sν, D, hSν, ?_, ?_⟩
  · rw [huS, hlap]
    exact domain_laplace_unit_tendsto Sν S f ht
  · intro ν
    dsimp only
    rw [← hlap (Sν ν)]
    have he := Energyform.dissResolventEnergyStmt_cond d hd gamma hg k ν 1 one_pos _ _ (hD ν)
    simp only [one_mul] at he
    have hp : inner ℝ f ((Sν ν).resolvent one f) = ∫ x, f x * (Sν ν).resolvent one f x := by
      simpa only [L2.inner_def, Real.inner_apply, mul_comm] using
        (setIntegral_univ (μ := (volume : Measure (Vec d)))
          (f := fun x => f x * (Sν ν).resolvent one f x))
    rw [← hp] at he
    obtain ⟨hv, hgrad⟩ := domain_weak_unit_energy_bounds _ _
      (mul_nonneg ν.2.le (sq_nonneg ‖D ν‖)) he
    exact ⟨hD ν, hv, by simpa only [mul_assoc] using hgrad⟩

end SpontaneousStochasticity.Domain
