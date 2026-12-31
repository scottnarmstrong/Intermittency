module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # The Faà di Bruno recursion of an Euler step in coordinates

For a step `X' = X + β Δ(X)`, the `i`-th derivative is
`D^iX'(x) = D^iX(x) + β ∑_c D^{|c|}Δ(X x) [D^{|B_1|}X(x), …]` over the ordered finite partitions `c`
of `Fin i` (Mathlib's `iteratedFDeriv_comp`). In the coordinates of the standard basis, the
multilinear maps become arrays of vectors, and the term is linear in the array of jets of `Δ` with
coefficients polynomial in the arrays of jets of `X` (`sections/07-pf-composition.tex:3`).
-/

public section

open Finset
open scoped Topology

namespace MatrixChaos

variable {d : ℕ}

/-- The tuple of standard basis vectors selected by `a`. -/
@[expose] noncomputable def basisTuple {n : ℕ} (a : Fin n → Fin d) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j => EuclideanSpace.single (a j) 1

/-- A multilinear map is the sum over the standard basis tuples. -/
theorem flowJet_expand {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) G)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    L w = ∑ a : Fin n → Fin d, (∏ l, w l (a l)) • L (basisTuple a) := by
  have hw : w = fun j => ∑ i, (w j i) • EuclideanSpace.single i (1 : ℝ) := by
    funext j
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (w j)]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  conv_lhs => rw [hw]
  rw [ContinuousMultilinearMap.map_sum]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun a => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  rfl

/-- The operator norm of a multilinear map is at most the sum of its values on basis tuples. -/
theorem flowJet_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) G) :
    ‖L‖ ≤ ∑ a : Fin n → Fin d, ‖L (basisTuple a)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (sum_nonneg fun _ _ => norm_nonneg _) fun w => ?_
  rw [flowJet_expand L w, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_smul, mul_comm]
  gcongr
  rw [Real.norm_eq_abs, abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun l _ => by
    simpa using PiLp.norm_apply_le (w l) (a l))

/-- Arrays of vectors indexed by the orders `m ≤ i` and the basis tuples of `Fin m`: the jets of
orders `≤ i` in coordinates. -/
abbrev JetArr (d i : ℕ) := (m : Fin (i + 1)) → (Fin m → Fin d) → EuclideanSpace ℝ (Fin d)

/-- The jets of orders `≤ i` of `f` at `x`, in coordinates. -/
@[expose] noncomputable def jetArr (i : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : JetArr d i :=
  fun m a => iteratedFDeriv ℝ m f x (basisTuple a)

/-- The Faà di Bruno term of order `i` in the direction `a`: bilinear in the arrays of jets `p` of
the inner map (polynomially) and `g` of the outer map (linearly). -/
@[expose] noncomputable def faaTerm {i : ℕ} (a : Fin i → Fin d) (p g : JetArr d i) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ c : OrderedFinpartition i, ∑ a' : Fin c.length → Fin d,
    (∏ l : Fin c.length, p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩
        (a ∘ c.emb l) (a' l)) •
      g ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ a'

/-- **The recursion of one Euler step**: `D^i(X + β Δ(X))(x) = D^iX(x) + β ∑_c D^{|c|}Δ(X x)[…]`,
in coordinates. -/
theorem iteratedFDeriv_step_basisTuple {i : ℕ}
    {X Δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {β : ℝ}
    (hX : ContDiff ℝ i X) (hΔ : ContDiff ℝ i Δ) (x : EuclideanSpace ℝ (Fin d)) (a : Fin i → Fin d) :
    iteratedFDeriv ℝ i (fun y => X y + β • Δ (X y)) x (basisTuple a) =
      iteratedFDeriv ℝ i X x (basisTuple a) + β • faaTerm a (jetArr i X x) (jetArr i Δ (X x)) := by
  have hcomp : ContDiff ℝ i (fun y => Δ (X y)) := hΔ.comp hX
  rw [show (fun y => X y + β • Δ (X y)) = X + fun y => β • Δ (X y) from rfl,
    iteratedFDeriv_add_apply hX.contDiffAt (hcomp.const_smul β).contDiffAt,
    iteratedFDeriv_const_smul_apply' hcomp.contDiffAt,
    add_apply, smul_apply]
  congr 2
  rw [show (fun y => Δ (X y)) = Δ ∘ X from rfl,
    iteratedFDeriv_comp hΔ.contDiffAt hX.contDiffAt le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply, faaTerm]
  refine sum_congr rfl fun c _ => ?_
  rw [flowJet_expand]
  rfl

end MatrixChaos
