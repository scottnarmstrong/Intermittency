module

public import AnomalousScaling.Ext.Increment.Tree.Defs
import AnomalousScaling.Weighted.Basic.Pullback

/-!
# The pullback identity of the maximal observable

AZ, Lemma 14.3 (`l.inc.level`, `sections/14-increments.tex:25-27`): the pullback identity of Lemma
8.3(a) for the maximal observable `S'*` of an observable. The one for `S'°` is
`IsWindowObservable.obsAffine_rigidPull`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- **AZ Lemma 14.3, for Lemma 8.3(a)**: the pullback identity `S'*_V(a) = S'*_{(I,0,l)}(a^V)` of the
maximal observable formed from an observable, with `a^V = Rᵗ a(R(x + ·)) R` for `V = (R, x, l)`. -/
theorem IsWindowObservable.obsMaximal_rigidPull [NeZero d] {n : ℤ} {h : ℕ} {p : ℝ}
    {O : Window d → (Vec d → ℝ) → ℝ≥0∞} (hO : IsWindowObservable n h p O) (σbar : ℤ → ℝ) (Cδ : ℝ)
    {V : Window d} (hn : n + 2 ≤ V.scale) (a : CoeffField d) :
    obsMaximal O σbar Cδ V a =
      obsMaximal O σbar Cδ (baseWindow d V.scale) (rigidPull V.rot V.centre a) := by
  have hQ := V.rot.2
  have hQt := orthogonal_transpose_mem hQ
  have hV := carrier_baseWindow_eq_preimage V
  have hle {W : Window d} {b : CoeffField d} {u : H1Function W.carrier} {g : Vec d → Vec d}
      (hu : IsAdmissiblePair W b u g)
      (hN : normalizedSize σbar Cδ W.scale W.carrier u.toFun g ≤ 1) :
      O W u.toFun ≤ obsMaximal O σbar Cδ W b :=
    le_iSup_of_le u (le_iSup_of_le g (le_iSup₂_of_le hu hN le_rfl))
  refine le_antisymm (iSup_le fun u ↦ iSup_le fun g ↦ iSup₂_le fun hu hN ↦ ?_)
    (iSup_le fun u' ↦ iSup_le fun g' ↦ iSup₂_le fun hu hN ↦ ?_)
  · obtain ⟨u', hfun, -, hg', hsol', hN'⟩ :=
      exists_pair_rigidPull hQ hV σbar Cδ V.scale hu.1 hu.2
    rw [hO.pullback hn u.memL2, ← hfun]
    exact hle ⟨hg', hsol'⟩ (hN'.trans hN)
  · have hadd (v w : Vec d) : matVecMul (V.rot : Mat d) (v + w) =
        matVecMul (V.rot : Mat d) v + matVecMul (V.rot : Mat d) w := Matrix.mulVec_add _ v w
    -- the inverse motion maps `W_V` to the cube
    have hback : V.carrier = (fun x ↦ matVecMul (matTranspose (V.rot : Mat d))
        (x + -matVecMul (V.rot : Mat d) V.centre)) ⁻¹' (baseWindow d V.scale).carrier := by
      ext x
      rw [hV, Set.mem_preimage, Set.mem_preimage, hadd, matVecMul_matVecMul_transpose hQ,
        neg_add_cancel_right]
    obtain ⟨u, hfun, -, hg, hsol, hN'⟩ := exists_pair_rigidPull hQt hback σbar Cδ V.scale hu.1 hu.2
    have hcancel : (fun z ↦ u.toFun (matVecMul (V.rot : Mat d) (z + V.centre))) = u'.toFun := by
      funext z
      simp only [hfun, hadd, add_neg_cancel_right, matVecMul_transpose_matVecMul hQ]
    have hfield : rigidPull (matTranspose (V.rot : Mat d)) (-matVecMul (V.rot : Mat d) V.centre)
        (rigidPull V.rot V.centre a) = a := by
      have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
      have h2 : matTranspose (matTranspose (V.rot : Mat d)) = V.rot := Matrix.transpose_transpose _
      funext x
      rw [rigidPull_rigidPull hQt, orthogonal_mul_transpose hQ, h2, neg_add_cancel,
        rigidPull, h1, Matrix.one_mul, Matrix.mul_one, add_zero]
      exact congrArg a (Matrix.one_mulVec x)
    rw [hfield] at hsol
    rw [← hcancel, ← hO.pullback hn u.memL2]
    exact hle ⟨hg, hsol⟩ (hN'.trans hN)

end AnomalousScaling.Weighted
