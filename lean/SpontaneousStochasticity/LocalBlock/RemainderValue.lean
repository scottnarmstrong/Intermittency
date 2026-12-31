module

public import SpontaneousStochasticity.LocalBlock.DirichletSplit
public import Algsuperdiff.Section4.Support.NormalizedL2
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! # The value error of the homogeneous part of the child split -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support

private theorem localBlock_normSum_le {d : ℕ} {ι : Type*} (Q : Set (Vec d))
    (S : Finset ι) (f : ι → Vec d → ℝ)
    (hf : ∀ i ∈ S, MemLp (f i) 2 (volume.restrict Q)) :
    normalizedL2On Q (∑ i ∈ S, f i) ≤ ∑ i ∈ S, normalizedL2On Q (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [normalizedL2On, volumeAverage]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hS (l : ι) (hl : l ∈ S) := hf l (Finset.mem_insert_of_mem hl)
    have hh : MemLp (∑ l ∈ S, f l) 2 (volume.restrict Q) := memLp_finsetSum' S hS
    exact (normalizedL2On_add_le (hf i (Finset.mem_insert_self _ _)) hh).trans
      (add_le_add le_rfl (ih hS))

/-- The homogeneous remainder's value is bounded by the affine
approximation, the errors of the basis potentials, and the zero-trace
forcing error. All four values are measured on the child Dirichlet cube. -/
theorem localBlock_remainderValue_le {d : ℕ} {Q : Set (Vec d)}
    (u η w c₀ : H1Function Q) (v : Fin d → H1Function Q)
    (p : Vec d) (c : ℝ) (hc₀ : ∀ x, c₀.toFun x = c)
    (hv : ∀ i, ∃ l : H1Function Q, ∀ x, l.toFun x = x i)
    (hs : u = (∑ i, p i • v i) + η + w + c₀)
    (r A B D : ℝ) (hr : 0 ≤ r)
    (hA : r * normalizedL2On Q (fun x => u.toFun x - vecDot p x - c) ≤ A)
    (hB : ∀ i, r * normalizedL2On Q (fun x => (v i).toFun x - x i) ≤ B)
    (hD : r * normalizedL2On Q w.toFun ≤ D) :
    r * normalizedL2On Q η.toFun ≤ A + (∑ i, |p i|) * B + D := by
  classical
  choose l hl using hv
  let f (i : Fin d) (x : Vec d) : ℝ := p i * ((v i).toFun x - x i)
  have hf (i : Fin d) : MemLp (f i) 2 (volume.restrict Q) := by
    have hh := ((v i).memL2.sub (l i).memL2).const_mul (p i)
    simpa only [f, Pi.sub_apply, hl] using hh
  let g := fun x => u.toFun x - vecDot p x - c
  have hlin (x : Vec d) : (∑ i, p i • l i).toFun x = vecDot p x := by
    simp [H1Function.sum_toFun, H1Function.smul_toFun, hl, vecDot]
  have hg : MemLp g 2 (volume.restrict Q) := by
    have hh := (u.memL2.sub (∑ i, p i • l i).memL2).sub c₀.memL2
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      simp only [g, Pi.sub_apply, hlin, hc₀]) hh
  have hs₁ (x : Vec d) : (∑ i, f i) x =
      (∑ i, p i • v i).toFun x - vecDot p x := by
    rw [Finset.sum_apply, ← hlin x]
    simp only [f, mul_sub, ← Finset.sum_sub_distrib,
      H1Function.sum_toFun, H1Function.smul_toFun, hl]
  have hs₂ : η.toFun = g - (∑ i, f i) - w.toFun := by
    funext x
    have hh := congrArg (fun u : H1Function Q => u.toFun x) hs
    simp only [H1Function.add_toFun, hc₀] at hh
    simp only [g, Pi.sub_apply, hs₁]
    linarith only [hh]
  let F : Vec d → ℝ := ∑ i, f i
  have hF : MemLp F 2 (volume.restrict Q) :=
    memLp_finsetSum' Finset.univ (fun i _ => hf i)
  have htriangle : normalizedL2On Q η.toFun ≤
      normalizedL2On Q g + normalizedL2On Q F + normalizedL2On Q w.toFun := by
    rw [hs₂, sub_eq_add_neg, sub_eq_add_neg]
    change normalizedL2On Q (fun x => (g + -F) x + (-w.toFun) x) ≤ _
    have h₁ := normalizedL2On_add_le (hg.add hF.neg) w.memL2.neg
    have h₂ := normalizedL2On_add_le hg hF.neg
    have hNeg (f : Vec d → ℝ) : normalizedL2On Q (-f) = normalizedL2On Q f := by
      have he : -f = fun x => (-1 : ℝ) * f x := by funext x; simp
      rw [he, normalizedL2On_const_mul]
      norm_num
    simpa only [hNeg] using h₁.trans (add_le_add h₂ le_rfl)
  have hsum : r * normalizedL2On Q F ≤ (∑ i, |p i|) * B := by
    refine (mul_le_mul_of_nonneg_left (localBlock_normSum_le Q Finset.univ f (fun i _ => hf i)) hr).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [show normalizedL2On Q (f i) = |p i| * normalizedL2On Q
      (fun x => (v i).toFun x - x i) from normalizedL2On_const_mul _ _ _,
      mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left htriangle hr).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add hA hsum) hD

end SpontaneousStochasticity.LocalBlock
