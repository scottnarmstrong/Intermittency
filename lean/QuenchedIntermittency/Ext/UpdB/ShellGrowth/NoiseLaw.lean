module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Noise
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Process.Basic

/-! # Invariance and independence of the sums over the points

Campbell's formula shows that the joint law of a family of sums over the points depends on the
summands only through the intensity.

* `map_pointSum_comp`: a map of the space of marked points which preserves the intensity does not
  change the joint law of the sums. This gives the stationarity, the isotropy and the symmetry of
  the shells.
* `indepFun_pointSum`: sums of functions with disjoint supports are independent. This gives the
  finite range of dependence.

The families are indexed by arbitrary types, as they are the values of a random field. -/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

namespace QuenchedIntermittency.ShellGrowth

variable {κ Y X ι ι' : Type*} [Countable κ] [MeasurableSpace Y] [MeasurableSpace X]
  {pt : κ → Y → X}

/-- The characteristic functional of a finite family of sums over the points. -/
private theorem charFunDual_pointSum [Fintype ι] (hpt : ∀ c, Measurable (pt c)) (lam : κ → ℝ≥0)
    (ν : Measure Y) [IsProbabilityMeasure ν] {f : ι → X → ℝ} (hf : ∀ a, Measurable (f a))
    (hs : ∀ a, CellFinite pt (f a)) (r : ι → ℝ) :
    ∫ η, cexp ((∑ a, r a * pointSum pt (f a) η : ℝ) * I) ∂noise lam ν =
      cexp (∫ x, (cexp ((∑ a, r a * f a x : ℝ) * I) - 1) ∂intensity pt lam ν) := by
  obtain ⟨hs', hsum⟩ := sum_mul_pointSum Finset.univ r fun a _ ↦ hs a
  simp only [hsum]
  exact integral_cexp_pointSum hpt lam ν
    (Finset.measurable_fun_sum _ fun a _ ↦ (hf a).const_mul _) hs'

private theorem dual_pi_apply [Fintype ι] (L : StrongDual ℝ (ι → ℝ)) :
    ∃ r : ι → ℝ, ∀ x, L x = ∑ a, r a * x a := by
  classical
  refine ⟨fun a ↦ L (Pi.single a 1), fun x ↦ ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show Pi.single a (x a) = x a • (Pi.single a 1 : ι → ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private theorem map_pointSum_comp_fintype [Fintype ι] (hpt : ∀ c, Measurable (pt c))
    (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] {T : X → X}
    (hT : MeasurePreserving T (intensity pt lam ν) (intensity pt lam ν))
    {f : ι → X → ℝ} (hf : ∀ a, Measurable (f a)) (hs : ∀ a, CellFinite pt (f a))
    (hsT : ∀ a, CellFinite pt fun x ↦ f a (T x)) :
    (noise lam ν).map (fun η a ↦ pointSum pt (fun x ↦ f a (T x)) η) =
      (noise lam ν).map fun η a ↦ pointSum pt (f a) η := by
  have hfT (a : ι) : Measurable fun x ↦ f a (T x) := (hf a).comp hT.measurable
  have hm : Measurable fun η a ↦ pointSum pt (f a) η :=
    measurable_pi_iff.2 fun a ↦ measurable_pointSum hpt (hf a) (hs a)
  have hmT : Measurable fun η a ↦ pointSum pt (fun x ↦ f a (T x)) η :=
    measurable_pi_iff.2 fun a ↦ measurable_pointSum hpt (hfT a) (hsT a)
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  obtain ⟨r, hr⟩ := dual_pi_apply L
  have hL : Measurable fun x : ι → ℝ ↦ cexp (L x * I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, integral_map hmT.aemeasurable hL.aestronglyMeasurable,
    integral_map hm.aemeasurable hL.aestronglyMeasurable]
  simp only [hr]
  rw [charFunDual_pointSum hpt lam ν hf hs, charFunDual_pointSum hpt lam ν hfT hsT]
  have hg : Measurable fun x ↦ cexp ((∑ a, r a * f a x : ℝ) * I) - 1 := by fun_prop
  congr 1
  conv_rhs => rw [← hT.map_eq]
  exact (integral_map hT.aemeasurable hg.aestronglyMeasurable).symm

/-- A map of the space of marked points which preserves the intensity does not change the joint law
of the sums over the points. -/
theorem map_pointSum_comp (hpt : ∀ c, Measurable (pt c))
    (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] {T : X → X}
    (hT : MeasurePreserving T (intensity pt lam ν) (intensity pt lam ν))
    {f : ι → X → ℝ} (hf : ∀ a, Measurable (f a)) (hs : ∀ a, CellFinite pt (f a))
    (hsT : ∀ a, CellFinite pt fun x ↦ f a (T x)) :
    (noise lam ν).map (fun η a ↦ pointSum pt (fun x ↦ f a (T x)) η) =
      (noise lam ν).map fun η a ↦ pointSum pt (f a) η := by
  have hm : Measurable fun η a ↦ pointSum pt (f a) η :=
    measurable_pi_iff.2 fun a ↦ measurable_pointSum hpt (hf a) (hs a)
  have hmT : Measurable fun η a ↦ pointSum pt (fun x ↦ f a (T x)) η :=
    measurable_pi_iff.2 fun a ↦ measurable_pointSum hpt ((hf a).comp hT.measurable) (hsT a)
  refine IsProjectiveLimit.unique
    (P := fun s : Finset ι ↦ ((noise lam ν).map fun η a ↦ pointSum pt (f a) η).map s.restrict)
    (fun s ↦ ?_) fun s ↦ rfl
  rw [Measure.map_map (Finset.measurable_restrict s) hmT]
  refine Eq.trans ?_ (Measure.map_map (Finset.measurable_restrict s) hm).symm
  exact map_pointSum_comp_fintype hpt lam ν hT (fun a : s ↦ hf a) (fun a ↦ hs a) fun a ↦ hsT a

private theorem indepFun_pointSum_fintype [Fintype ι] [Fintype ι'] (hpt : ∀ c, Measurable (pt c))
    (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] {f : ι → X → ℝ} {g : ι' → X → ℝ}
    (hf : ∀ a, Measurable (f a)) (hg : ∀ b, Measurable (g b)) (hfs : ∀ a, CellFinite pt (f a))
    (hgs : ∀ b, CellFinite pt (g b)) (hdisj : ∀ a b x, f a x = 0 ∨ g b x = 0) :
    IndepFun (fun η a ↦ pointSum pt (f a) η) (fun η b ↦ pointSum pt (g b) η) (noise lam ν) := by
  have hmf : Measurable fun η a ↦ pointSum pt (f a) η :=
    measurable_pi_iff.2 fun a ↦ measurable_pointSum hpt (hf a) (hfs a)
  have hmg : Measurable fun η b ↦ pointSum pt (g b) η :=
    measurable_pi_iff.2 fun b ↦ measurable_pointSum hpt (hg b) (hgs b)
  rw [indepFun_iff_charFunDual_prod hmf.aemeasurable hmg.aemeasurable]
  intro L
  obtain ⟨r, hr⟩ := dual_pi_apply (L.comp (.inl ℝ (ι → ℝ) (ι' → ℝ)))
  obtain ⟨q, hq⟩ := dual_pi_apply (L.comp (.inr ℝ (ι → ℝ) (ι' → ℝ)))
  have hL (x : ι → ℝ) (y : ι' → ℝ) : L (x, y) = ∑ a, r a * x a + ∑ b, q b * y b := by
    rw [← hr x, ← hq y]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hLm : Measurable fun x : (ι → ℝ) × (ι' → ℝ) ↦ cexp (L x * I) := by fun_prop
  have hLf : Measurable fun x : ι → ℝ ↦
      cexp ((L.comp (.inl ℝ (ι → ℝ) (ι' → ℝ))) x * I) := by fun_prop
  have hLg : Measurable fun y : ι' → ℝ ↦
      cexp ((L.comp (.inr ℝ (ι → ℝ) (ι' → ℝ))) y * I) := by fun_prop
  rw [charFunDual_apply, charFunDual_apply, charFunDual_apply,
    integral_map (hmf.prodMk hmg).aemeasurable hLm.aestronglyMeasurable,
    integral_map hmf.aemeasurable hLf.aestronglyMeasurable,
    integral_map hmg.aemeasurable hLg.aestronglyMeasurable]
  simp only [hr, hq, hL]
  have hpair := charFunDual_pointSum hpt lam ν (f := Sum.elim f g)
    (Sum.rec hf hg) (Sum.rec hfs hgs) (Sum.elim r q)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hpair
  rw [hpair, charFunDual_pointSum hpt lam ν hf hfs, charFunDual_pointSum hpt lam ν hg hgs,
    ← Complex.exp_add]
  obtain ⟨hfs', -⟩ := sum_mul_pointSum Finset.univ r fun a _ ↦ hfs a
  obtain ⟨hgs', -⟩ := sum_mul_pointSum Finset.univ q fun b _ ↦ hgs b
  rw [← integral_add
    (integrable_cexp_sub_one hpt lam ν
      (Finset.measurable_fun_sum _ fun a _ ↦ (hf a).const_mul _) hfs')
    (integrable_cexp_sub_one hpt lam ν
      (Finset.measurable_fun_sum _ fun b _ ↦ (hg b).const_mul _) hgs')]
  refine congrArg cexp (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  by_cases hx : ∀ a, f a x = 0
  · simp [hx]
  obtain ⟨a, ha⟩ := not_forall.1 hx
  have hgx (b : ι') : g b x = 0 := (hdisj a b x).resolve_left ha
  simp [hgx]

/-- Sums over the points of functions with disjoint supports are independent. -/
theorem indepFun_pointSum (hpt : ∀ c, Measurable (pt c))
    (lam : κ → ℝ≥0) (ν : Measure Y) [IsProbabilityMeasure ν] {f : ι → X → ℝ} {g : ι' → X → ℝ}
    (hf : ∀ a, Measurable (f a)) (hg : ∀ b, Measurable (g b)) (hfs : ∀ a, CellFinite pt (f a))
    (hgs : ∀ b, CellFinite pt (g b)) (hdisj : ∀ a b x, f a x = 0 ∨ g b x = 0) :
    IndepFun (fun η a ↦ pointSum pt (f a) η) (fun η b ↦ pointSum pt (g b) η) (noise lam ν) := by
  refine IndepFun.process_indepFun_process (fun a ↦ measurable_pointSum hpt (hf a) (hfs a))
    (fun b ↦ measurable_pointSum hpt (hg b) (hgs b)) fun s t ↦ ?_
  exact indepFun_pointSum_fintype hpt lam ν (fun a : s ↦ hf a) (fun b : t ↦ hg b) (fun a ↦ hfs a)
    (fun b ↦ hgs b) fun a b x ↦ hdisj a b x

end QuenchedIntermittency.ShellGrowth
