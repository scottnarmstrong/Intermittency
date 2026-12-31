module

public import MatrixChaos.Composition.Driver.Euler
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Measurability of Euler compositions and of jets at random points

Carathéodory arguments: a random field which is measurable at each point and continuous in the
point is jointly measurable. This gives the joint measurability of `flowEuler` and the
measurability of the jets of a smooth random field at a measurable random point. All statements are
for an arbitrary `σ`-algebra on `Ω`, so that they also give adaptedness.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}

/-- Joint measurability of the Euler composition, for any `σ`-algebra which sees the increments
along the list of times. -/
theorem measurable_flowEuler
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {b : ℝ≥0 → ℝ≥0 → ℝ}
    (hVc : ∀ u ω, Continuous (V u ω)) {π : List ℝ≥0}
    (h : ∀ p ∈ π.zip π.tail, ∀ y, Measurable[m] fun ω => V p.2 ω y - V p.1 ω y) :
    Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) => flowEuler V b π q.1 q.2 := by
  induction π with
  | nil => exact measurable_snd
  | cons a π ih =>
    cases π with
    | nil => exact measurable_snd
    | cons a' π =>
      have hΔ : Measurable fun q : Ω × EuclideanSpace ℝ (Fin d) => V a' q.1 q.2 - V a q.1 q.2 :=
        (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (u := fun y ω => V a' ω y - V a ω y)
          (fun ω => (hVc a' ω).sub (hVc a ω))
          (fun y => (h (a, a') (by simp) y).stronglyMeasurable)).measurable.comp measurable_swap
      exact (ih fun p hp => h p (List.mem_cons_of_mem _ hp)).comp
        (measurable_fst.prodMk (measurable_snd.add (hΔ.const_smul (b a a'))))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative at a fixed point of a random field is measurable (limit of difference
quotients). -/
private theorem flowDriver_stronglyMeasurable_fderiv {f : Ω → EuclideanSpace ℝ (Fin d) → G}
    (hf : ∀ ω, Differentiable ℝ (f ω)) (hfm : ∀ y, StronglyMeasurable fun ω => f ω y)
    (y : EuclideanSpace ℝ (Fin d)) : StronglyMeasurable fun ω => fderiv ℝ (f ω) y := by
  have happ : ∀ v, StronglyMeasurable fun ω => fderiv ℝ (f ω) y v := fun v => by
    refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) ω =>
      (n : ℝ) • (f ω (y + (n : ℝ)⁻¹ • v) - f ω y))
      (fun n => ((hfm _).sub (hfm _)).const_smul (n : ℝ)) (tendsto_pi_nhds.2 fun ω => ?_)
    refine (hf ω y).hasFDerivAt.lim v ?_
    simpa only [Real.norm_natCast] using tendsto_natCast_atTop_atTop (R := ℝ)
  have hsum : (fun ω => fderiv ℝ (f ω) y) = fun ω => ∑ i : Fin d,
      ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) G (EuclideanSpace.proj i)
        (fderiv ℝ (f ω) y (EuclideanSpace.single i 1)) := by
    funext ω
    ext v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.continuous _).comp_stronglyMeasurable (happ _)

/-- The derivative of a `C¹` random field at a measurable random point is measurable. -/
theorem measurable_fderiv_comp {f : Ω → EuclideanSpace ℝ (Fin d) → G}
    (hf : ∀ ω, ContDiff ℝ 1 (f ω)) (hfm : ∀ y, StronglyMeasurable fun ω => f ω y)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable Y) :
    StronglyMeasurable fun ω => fderiv ℝ (f ω) (Y ω) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun y ω => fderiv ℝ (f ω) y) (fun ω => (hf ω).continuous_fderiv one_ne_zero)
    (flowDriver_stronglyMeasurable_fderiv (fun ω => (hf ω).differentiable one_ne_zero)
      hfm)).comp_measurable (hY.prodMk measurable_id)

/-- The `n`-jet of a smooth random field at a measurable random point is measurable. -/
theorem measurable_jet_comp {f : Ω → EuclideanSpace ℝ (Fin d) → G} {N : WithTop ℕ∞}
    (hf : ∀ ω, ContDiff ℝ N (f ω)) (hfm : ∀ y, StronglyMeasurable fun ω => f ω y) {n : ℕ}
    (hn : (n : WithTop ℕ∞) ≤ N) {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable Y) :
    StronglyMeasurable fun ω => iteratedFDeriv ℝ n (f ω) (Y ω) := by
  have key : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ N → ∀ y,
      StronglyMeasurable fun ω => iteratedFDeriv ℝ k (f ω) y := by
    intro k
    induction k with
    | zero =>
      intro _ y
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable (hfm y)
    | succ k ih =>
      intro hk y
      have hk' : (k : WithTop ℕ∞) < N :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact (LinearIsometryEquiv.continuous _).comp_stronglyMeasurable
        (flowDriver_stronglyMeasurable_fderiv
          (fun ω => (hf ω).differentiable_iteratedFDeriv hk') (ih hk'.le) y)
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun y ω => iteratedFDeriv ℝ n (f ω) y) (fun ω => (hf ω).continuous_iteratedFDeriv hn)
    (key n hn)).comp_measurable (hY.prodMk measurable_id)

end MatrixChaos
