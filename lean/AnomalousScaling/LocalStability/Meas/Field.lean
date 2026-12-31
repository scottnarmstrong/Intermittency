module

public import AnomalousScaling.LocalStability.Defs.Field
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.Floor

/-!
# Joint measurability of the modified fields

AZ Lemma `l.loc.meas`, first part of the proof (`sections/12-local-stability.tex:59-60`): off
`N'` the modified fields use the shells of scales at most `L'` only at the point `x`, and on `N'`
they use no such shell. Hence `(x, ω) ↦ ã_L(x)`, `ã_m(x)` are jointly measurable for every
`σ`-algebra on the shell sequences which contains the exceptional set, the values `j_k(x)`,
`k ≤ L'`, `x ∉ N'`, and the values `j_k(x)`, `L' < k ≤ m`.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped Topology Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- A shell is jointly measurable in the point and the sample, if each value is. -/
private theorem locMeas_measurable_shell_prod [mΩ : MeasurableSpace (ℤ → ShellField d)]
    {S : Set (Vec d)} (hS : MeasurableSet S) (k : ℤ) (i j : Fin d)
    (h : ∀ x ∈ S, Measurable fun ω : ℤ → ShellField d ↦ ω k x i j)
    [DecidablePred (· ∈ S)] :
    Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      if p.1 ∈ S then p.2 k p.1 i j else 0 := by
  have hu : Measurable fun q : S × (ℤ → ShellField d) ↦ q.2 k q.1.1 i j := by
    refine measurable_uncurry_of_continuous_of_measurable
      (u := fun (x : S) (ω : ℤ → ShellField d) ↦ ω k x.1 i j) (fun ω ↦ ?_) fun x ↦ h x.1 x.2
    exact ((continuous_apply j).comp ((continuous_apply i).comp (ω k).1.1.continuous)).comp
      continuous_subtype_val
  refine Measurable.dite (s := {p : Vec d × (ℤ → ShellField d) | p.1 ∈ S})
    (f := fun p ↦ p.1.2 k p.1.1 i j) (g := fun _ ↦ 0) ?_ measurable_const (measurable_fst hS)
  exact hu.comp ((measurable_subtype_coe.fst.subtype_mk (h := fun p ↦ p.2)).prodMk
    measurable_subtype_coe.snd)

/-- **The modified fields are jointly measurable** (`12:60`). -/
theorem measurable_patchCoeff_prod [mΩ : MeasurableSpace (ℤ → ShellField d)] (ν : ℝ)
    (σbar : ℤ → ℝ) (W' : Set (Vec d)) {L' L m : ℤ} (hL : L' ≤ L) (hm : L ≤ m)
    (hgood : MeasurableSet {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω})
    (hfar : ∀ k ≤ L', ∀ x : Vec d, WithLp.toLp 2 x ∉ nearNeighbourhood W' L' →
      ∀ i j, Measurable fun ω : ℤ → ShellField d ↦ ω k x i j)
    (hfresh : ∀ k, L' < k → k ≤ m → ∀ (x : Vec d) (i j : Fin d),
      Measurable fun ω : ℤ → ShellField d ↦ ω k x i j) (i j : Fin d) :
    Measurable (fun p : Vec d × (ℤ → ShellField d) ↦ patchCoeff ν σbar W' L' L p.2 p.1 i j) ∧
      Measurable fun p : Vec d × (ℤ → ShellField d) ↦
        patchCoeffFine ν σbar W' L' L m p.2 p.1 i j := by
  classical
  set N : Set (Vec d) := {x | WithLp.toLp 2 x ∈ nearNeighbourhood W' L'} with hN
  have hNm : MeasurableSet N :=
    (Metric.isOpen_thickening.preimage (PiLp.continuous_toLp 2 _)).measurableSet
  -- the shells with the values on `N'` of the old shells removed
  obtain ⟨J, hJ⟩ : ∃ J : ℤ → Vec d × (ℤ → ShellField d) → ℝ,
      ∀ k p, J k p = if L' < k ∨ p.1 ∉ N then p.2 k p.1 i j else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hJm (k : ℤ) (hk : k ≤ m) : Measurable (J k) := by
    by_cases h : L' < k
    · have h1 := locMeas_measurable_shell_prod (S := Set.univ) MeasurableSet.univ k i j
        fun x _ ↦ hfresh k h hk x i j
      refine (congrArg Measurable (funext fun p ↦ ?_)).mp h1
      simp [hJ, h]
    · have h1 := locMeas_measurable_shell_prod (S := Nᶜ) hNm.compl k i j
        fun x hx ↦ hfar k (not_lt.1 h) x hx i j
      refine (congrArg Measurable (funext fun p ↦ ?_)).mp h1
      simp [hJ, h]
  have hgood' : MeasurableSet {p : Vec d × (ℤ → ShellField d) | Cutoff.LowerTailGood p.2} :=
    measurable_snd hgood
  -- the radius and the local scale
  have hr : Continuous (patchRadius W' L') :=
    continuous_const.sub (continuous_const.mul
      ((Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 _)))
  have ht : Measurable fun p : Vec d × (ℤ → ShellField d) ↦ localScale W' L' p.1 :=
    ((Real.measurable_log.comp hr.measurable).div_const _).comp measurable_fst
  have hP : MeasurableSet {p : Vec d × (ℤ → ShellField d) | p.1 ∈ patch W' L'} :=
    measurable_fst (isOpen_lt continuous_const hr).measurableSet
  -- on the patch
  have hsum : Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      ∑ k ∈ Finset.Ioc ⌊localScale W' L' p.1⌋ L, patchWeight k (localScale W' L' p.1) * J k p := by
    have h : Measurable fun q : (Vec d × (ℤ → ShellField d)) × ℤ ↦
        ∑ k ∈ Finset.Ioc q.2 L, patchWeight k (localScale W' L' q.1.1) * J k q.1 := by
      refine measurable_from_prod_countable_left fun n ↦ ?_
      change Measurable fun p ↦ ∑ k ∈ Finset.Ioc n L, patchWeight k (localScale W' L' p.1) * J k p
      refine Finset.measurable_sum _ fun k hk ↦ ?_
      have hθ : Measurable (patchWeight k) :=
        measurable_const.min ((measurable_const.sub measurable_id).max measurable_const)
      exact (hθ.comp ht).mul (hJm k ((Finset.mem_Ioc.1 hk).2.trans hm))
    exact Measurable.comp (g := fun q : (Vec d × (ℤ → ShellField d)) × ℤ ↦
        ∑ k ∈ Finset.Ioc q.2 L, patchWeight k (localScale W' L' q.1.1) * J k q.1)
      (f := fun p ↦ (p, ⌊localScale W' L' p.1⌋)) h
      (measurable_id.prodMk (Int.measurable_floor.comp ht))
  have hinterp : Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      interpDiffusivity σbar (localScale W' L' p.1) := by
    have hf : Measurable fun t : ℝ ↦ (⌊t⌋ : ℝ) :=
      (Measurable.of_discrete (f := fun n : ℤ ↦ (n : ℝ))).comp Int.measurable_floor
    have h : Measurable (interpDiffusivity σbar) :=
      ((Measurable.of_discrete (f := σbar)).comp Int.measurable_floor).add
        ((measurable_id.sub hf).mul
          (((Measurable.of_discrete (f := fun n ↦ σbar (n + 1))).comp Int.measurable_floor).sub
            ((Measurable.of_discrete (f := σbar)).comp Int.measurable_floor)))
    exact h.comp ht
  -- outside the patch
  have htail : Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      if Cutoff.LowerTailGood p.2 then ∑' r : ℕ, J (L - r) p else 0 := by
    refine measurable_of_tendsto_metrizable (f := fun q (p : Vec d × (ℤ → ShellField d)) ↦
      if Cutoff.LowerTailGood p.2 then ∑ r ∈ Finset.range q, J (L - r) p else 0)
      (fun q ↦ Measurable.ite hgood'
        (Finset.measurable_sum _ fun r _ ↦ hJm _ (by omega)) measurable_const)
      (tendsto_pi_nhds.2 fun p ↦ ?_)
    by_cases hg : Cutoff.LowerTailGood p.2
    swap
    · simp only [ite_eq_right hg]
      exact tendsto_const_nhds
    simp only [ite_eq_left hg]
    refine Summable.tendsto_sum_tsum_nat ?_
    by_cases hx : p.1 ∈ N
    · refine summable_of_ne_finset_zero (s := Finset.range (L - L').toNat) fun r hr' ↦ ?_
      rw [Finset.mem_range] at hr'
      rw [hJ]
      exact ite_eq_right (by rintro (h | h); exacts [by omega, h hx])
    · exact (summable_shell_entry hg L p.1 i j).congr fun r ↦
        ((hJ _ _).trans (ite_eq_left (Or.inr hx))).symm
  have hL1 : Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      patchCoeff ν σbar W' L' L p.2 p.1 i j := by
    have heq : (fun p : Vec d × (ℤ → ShellField d) ↦ patchCoeff ν σbar W' L' L p.2 p.1 i j) =
        fun p ↦ if Cutoff.LowerTailGood p.2 ∧ p.1 ∈ patch W' L' then
          interpDiffusivity σbar (localScale W' L' p.1) * (1 : Mat d) i j +
            ∑ k ∈ Finset.Ioc ⌊localScale W' L' p.1⌋ L,
              patchWeight k (localScale W' L' p.1) * J k p
        else ν * (1 : Mat d) i j +
          (if Cutoff.LowerTailGood p.2 then ∑' r : ℕ, J (L - r) p else 0) := by
      funext p
      by_cases h : Cutoff.LowerTailGood p.2 ∧ p.1 ∈ patch W' L'
      · rw [patchCoeff, ite_eq_left h, ite_eq_left h]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
        have hk' : L' < k ∨ p.1 ∉ N := by
          refine or_iff_not_imp_right.2 fun hx ↦ ?_
          have hrad := patchRadius_eq_of_mem_nearNeighbourhood (not_not.1 hx)
          have hs : localScale W' L' p.1 = (L' : ℝ) := by
            rw [localScale, hrad, ← Real.rpow_intCast,
              Real.logb_rpow (by norm_num) (by norm_num)]
          rw [hs, Int.floor_intCast] at hk
          exact (Finset.mem_Ioc.1 hk).1
        rw [show J k p = p.2 k p.1 i j from (hJ _ _).trans (ite_eq_left hk')]
      · rw [patchCoeff, ite_eq_right h, ite_eq_right h]
        by_cases hg : Cutoff.LowerTailGood p.2
        swap
        · rw [coeffField, dite_eq_right hg, ite_eq_right hg, add_zero]
          rfl
        have hx : p.1 ∉ N := fun hx ↦ h ⟨hg, by
          change 0 < patchRadius W' L' p.1
          rw [patchRadius_eq_of_mem_nearNeighbourhood hx]
          positivity⟩
        rw [coeffField, dite_eq_left hg, ite_eq_left hg, Cutoff.coefficientCutoff_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact congrArg _ (tsum_congr fun r ↦ ((hJ _ _).trans (ite_eq_left (Or.inr hx))).symm)
    rw [heq]
    exact Measurable.ite (hgood'.inter hP) ((hinterp.mul_const _).add hsum)
      (measurable_const.add htail)
  refine ⟨hL1, ?_⟩
  -- the fresh shells
  have hfine : (fun p : Vec d × (ℤ → ShellField d) ↦
        patchCoeffFine ν σbar W' L' L m p.2 p.1 i j) = fun p ↦
      patchCoeff ν σbar W' L' L p.2 p.1 i j +
        (if Cutoff.LowerTailGood p.2 then ∑ k ∈ Finset.Ioc L m, J k p else 0) := by
    funext p
    rw [patchCoeffFine, Matrix.add_apply]
    refine congrArg _ ?_
    by_cases hg : Cutoff.LowerTailGood p.2
    · rw [coeffField_sub_coeffField hg hm, ite_eq_left hg, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact ((hJ _ _).trans (ite_eq_left (Or.inl (hL.trans_lt (Finset.mem_Ioc.1 hk).1)))).symm
    · rw [coeffField, coeffField, dite_eq_right hg, dite_eq_right hg, ite_eq_right hg, sub_self]
      rfl
  rw [hfine]
  exact hL1.add (Measurable.ite hgood'
    (Finset.measurable_sum _ fun k hk ↦ hJm k (Finset.mem_Ioc.1 hk).2) measurable_const)

/-- The cutoff fields are jointly measurable. -/
theorem measurable_coeffField_prod [MeasurableSpace (ℤ → ShellField d)] (ν : ℝ) (l : ℤ)
    (i j : Fin d) (h : ∀ x, Measurable fun ω : ℤ → ShellField d ↦ coeffField ν l ω x i j) :
    Measurable fun p : Vec d × (ℤ → ShellField d) ↦ coeffField ν l p.2 p.1 i j :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (x : Vec d) (ω : ℤ → ShellField d) ↦ coeffField ν l ω x i j)
    (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem i j) h

end AnomalousScaling.LocalStability
