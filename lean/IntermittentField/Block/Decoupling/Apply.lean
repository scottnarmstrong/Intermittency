module

public import AnomalousScaling.Frozen.Defs.grandCell
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Block.Decoupling.Pair
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.meanFactor
import IntermittentField.Block.Decoupling.Sigma
import IntermittentField.Block.Decoupling.Split
import IntermittentField.Block.Remainders.Measurable
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Proof.Recurrence.Cells

/-! # The pieces of the test map, indexed by the pairs of a slot's scale

`03:92–98`: the pair-level test `Ψ_i` is split by the weights `v_{k,α}` into the tests `Φ_{k,α}`
that Theorem 3.18 of AZ is applied to; the pieces add up to `Ψ_i`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Block
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ} (M : ABKModel d) {m L L' : ℤ} (D : Design d r)

/-- The grand cells of the pair `i` of ambient scale, at the scale of every slot. -/
@[expose] noncomputable def dcG (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (i : pairIndex d D.ambient L' L m) (ω : ℤ → ShellField d)
    (k : Fin r) : DcCells D L' i.1 k → Mat d :=
  fun y ↦ grandCell M (hs k) (i := dcPairEquiv (D.slot_le k) ha (hs k).2.1 i) y ω

/-- The piece `Φ_{k,α}` of the test map at the ambient pair `i`. -/
@[expose] noncomputable def dcPhiAt (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (b : ℝ) (S : Fin r → Fin d → ℝ) (E : ℝ) {Ω' : Type}
    (Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d)
    (k : Fin r) (α : Fin d) (i : pairIndex d D.ambient L' L m) (z : (ℤ → ShellField d) × Ω')
    (A : Mat d) : Mat d :=
  E⁻¹ • ((dcV D i.1 (dcG M D hs ha i z.1) S k α / dcWeight D i.1 (dcG M D hs ha i z.1) S) •
    dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i.1 (dcG M D hs ha i z.1) b)
      (fun x t p ↦ Θ i.1 x.1 t z.2 p) A)

/-- The lagged factor of the ambient pair, as an object of the block. -/
@[expose] noncomputable def dcP {a L' L m : ℤ} (i : pairIndex d a L' L m) (ω : ℤ → ShellField d) :
    Mat d :=
  bkobjP M m L L' (latticePt a i.1.1, latticePt a i.1.2) ω

/-- The centred coarse slope of the ambient pair, as an object of the block. -/
@[expose] noncomputable def dcB {a L' L m : ℤ} (i : pairIndex d a L' L m) (ω : ℤ → ShellField d) :
    Mat d :=
  bkobjSig M m L L' (latticePt a i.1.1, latticePt a i.1.2) ω -
    ∫ ω', bkobjSig M m L L' (latticePt a i.1.1, latticePt a i.1.2) ω' ∂M.P.toMeasure

/-- AZ's functional of the piece `Φ_{k,α}`, written over the ambient pairs. -/
@[expose] noncomputable def dcGk (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (b : ℝ) (S : Fin r → Fin d → ℝ) (E : ℝ) {Ω' : Type}
    (Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d)
    (k : Fin r) (α : Fin d) (z : (ℤ → ShellField d) × Ω') : ℝ :=
  (∑ᶠ i : pairIndex d D.ambient L' L m,
    matInner (dcPhiAt M D hs ha b S E Θ k α i z (dcP M i z.1)) (dcB M i z.1)) /
    Nat.card (pairIndex d D.ambient L' L m)

variable {M D} {hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m} {ha : D.ambient + 2 ≤ L'} {b : ℝ}
  {S : Fin r → Fin d → ℝ} {E : ℝ} {Ω' : Type}
  {Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d}

/-- The pieces add up to the test map. -/
theorem dcPhiAt_sum [Nonempty (Fin r)] [Nonempty (Fin d)] (hS : ∀ k α, 1 / 8 ≤ S k α) (hE : E ≠ 0)
    (i : pairIndex d D.ambient L' L m) (z : (ℤ → ShellField d) × Ω') (A : Mat d) :
    ∑ k, ∑ α, E • dcPhiAt M D hs ha b S E Θ k α i z A =
      dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i.1 (dcG M D hs ha i z.1) b)
        (fun x t p ↦ Θ i.1 x.1 t z.2 p) A := by
  have h := t318_split_sum (d := d) (v := fun p : Fin r × Fin d ↦
    dcV D i.1 (dcG M D hs ha i z.1) S p.1 p.2) (fun p ↦ dcV_pos D _ _ hS p.1 p.2)
    (dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i.1 (dcG M D hs ha i z.1) b)
        (fun x t p ↦ Θ i.1 x.1 t z.2 p) A)
  rw [← Fintype.sum_prod_type']
  simp only [dcPhiAt, dcWeight, Fintype.sum_prod_type] at h ⊢
  simp only [smul_smul, mul_inv_cancel_left₀ hE]
  exact h

/-- Growth and Lipschitz bounds of the pieces, with the weight as the majorant (`03:92–93`). -/
theorem dcPhiAt_bounds [Nonempty (Fin r)] [Nonempty (Fin d)] {K : ℝ} (hK : D.HasMarginalConstant K)
    (hb : 3 / 4 ≤ b) (hS : ∀ k α, 1 / 8 ≤ S k α) {AΘ LΘ : ℝ} (hA0 : 0 ≤ AΘ) (hL0 : 0 ≤ LΘ)
    (hA : ∀ i x Tq ω' p, √(∑ j, matInner (Θ i x Tq ω' p j) (Θ i x Tq ω' p j)) ≤ AΘ)
    (hL : ∀ i x Tq ω' U A A', √(∑ j, matInner (Θ i x Tq ω' (U, A) j - Θ i x Tq ω' (U, A') j)
        (Θ i x Tq ω' (U, A) j - Θ i x Tq ω' (U, A') j)) ≤
      LΘ * √(∑ j, matInner (U j) (U j)) * matrixOperatorNorm (A - A'))
    (hEA : 6 * K * AΘ ≤ E) (hEL : 6 * K * LΘ ≤ E) (hE : 0 < E) (k : Fin r) (α : Fin d)
    (i : pairIndex d D.ambient L' L m) (z : (ℤ → ShellField d) × Ω') :
    (∀ A, matrixOperatorNorm (dcPhiAt M D hs ha b S E Θ k α i z A) ≤
      dcV D i.1 (dcG M D hs ha i z.1) S k α) ∧
    ∀ A A', matrixOperatorNorm (dcPhiAt M D hs ha b S E Θ k α i z A -
        dcPhiAt M D hs ha b S E Θ k α i z A') ≤
      dcV D i.1 (dcG M D hs ha i z.1) S k α * matrixOperatorNorm (A - A') := by
  obtain ⟨h1, h2⟩ := dcPsi_bounds D hK ha i.1 (dcG M D hs ha i z.1) hb S hS
    (fun x t p ↦ Θ i.1 x.1 t z.2 p) hA0 hL0 (fun x t p ↦ hA _ _ _ _ _)
    (fun x t U A A' ↦ hL _ _ _ _ _ _ _)
  have hv (p : Fin r × Fin d) : 0 < dcV D i.1 (dcG M D hs ha i z.1) S p.1 p.2 :=
    dcV_pos D _ _ hS p.1 p.2
  have hV : dcWeight D i.1 (dcG M D hs ha i z.1) S =
      ∑ p : Fin r × Fin d, dcV D i.1 (dcG M D hs ha i z.1) S p.1 p.2 := by
    rw [dcWeight, Fintype.sum_prod_type]
  have key : ∀ (X : Mat d) (c t : ℝ), 0 ≤ t → c ≤ E * t →
      matrixOperatorNorm X ≤ c * dcWeight D i.1 (dcG M D hs ha i z.1) S →
      matrixOperatorNorm (E⁻¹ • ((dcV D i.1 (dcG M D hs ha i z.1) S k α /
        dcWeight D i.1 (dcG M D hs ha i z.1) S) • X)) ≤
        dcV D i.1 (dcG M D hs ha i z.1) S k α * t := by
    intro X c t ht hc hX
    rw [hV] at hX ⊢
    have := t318_split hv hX (k, α)
    rw [blk_matrixOperatorNorm_smul, abs_of_pos (inv_pos.2 hE)]
    calc _ ≤ E⁻¹ * (c * dcV D i.1 (dcG M D hs ha i z.1) S k α) :=
          mul_le_mul_of_nonneg_left this (inv_pos.2 hE).le
      _ ≤ E⁻¹ * (E * t * dcV D i.1 (dcG M D hs ha i z.1) S k α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (hv (k, α)).le)
            (inv_pos.2 hE).le
      _ = _ := by field_simp
  refine ⟨fun A ↦ ?_, fun A A' ↦ ?_⟩
  · have := key _ (6 * K * AΘ) 1 zero_le_one (by linarith) (h1 A)
    simpa [dcPhiAt] using this
  · have hn := matrixOperatorNorm_nonneg (A - A')
    simp only [dcPhiAt, ← smul_sub]
    exact key _ _ _ hn (by nlinarith) (h2 A A')

/-- The grand cell of the pair `i` at slot `k` is the cube matrix of the cell. -/
theorem dcG_eq_cubeMatrix [NeZero d] (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (i : pairIndex d D.ambient L' L m) (ω : ℤ → ShellField d) (k : Fin r)
    (y : DcCells D L' i.1 k) :
    dcG M D hs ha i ω k y = cubeMatrix M.nu_pos L' (latticePt D.ambient i.1.2)
      (cube (latticePt (D.slot k) (y : Fin d → ℤ)) (D.slot k)) ω := by
  unfold dcG grandCell
  rw [← latticePt_dcScale (D.slot_le k) i.1.2]
  exact (cubeMatrix_eq_cellMatrix M.nu_pos (hs k).1 y.2 ω).symm

/-- The pieces are measurable for the past of the coarse cube and the extra randomness. -/
theorem measurable_dcPhiAt [NeZero d] [mΩ : MeasurableSpace Ω']
    (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (hΘ : ∀ i x Tq, Measurable fun q : Ω' × ((Fin r → Mat d) × Mat d) ↦ Θ i x Tq q.1 q.2)
    (k : Fin r) (α : Fin d) (i : pairIndex d D.ambient L' L m) (A : Mat d) :
    Measurable[(sigmaLE M L' (cube (latticePt D.ambient i.1.2) L')).prod mΩ]
      fun z ↦ dcPhiAt M D hs ha b S E Θ k α i z A := by
  let : MeasurableSpace (ℤ → ShellField d) :=
    sigmaLE M L' (cube (latticePt D.ambient i.1.2) L')
  have hG (j : Fin r) (y : DcCells D L' i.1 j) :
      Measurable fun z : (ℤ → ShellField d) × Ω' ↦ dcG M D hs ha i z.1 j y := by
    have h := dc_measurable_cubeMatrix_cell M (hs j).1 y.2
    rw [latticePt_dcScale (D.slot_le j)] at h
    simp only [dcG_eq_cubeMatrix]
    exact h.comp measurable_fst
  have hGe (j : Fin r) (y : DcCells D L' i.1 j) (a c : Fin d) :
      Measurable fun z : (ℤ → ShellField d) × Ω' ↦ dcG M D hs ha i z.1 j y a c :=
    (measurable_pi_apply c).comp ((measurable_pi_apply a).comp (hG j y))
  have hu (j : Fin r) (x : pairCells d D.ambient L' i.1)
      (t : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (a c : Fin d) :
      Measurable fun z : (ℤ → ShellField d) × Ω' ↦
        dcU D ha i.1 (dcG M D hs ha i z.1) b j x t a c := by
    simp only [dcU, Matrix.smul_apply, smul_eq_mul]
    exact (hGe _ _ a c).const_mul _
  have hΨ := measurable_dcPsi (Z := (ℤ → ShellField d) × Ω') (fun t ↦ (D.law t).toReal)
    (fun z ↦ dcU D ha i.1 (dcG M D hs ha i z.1) b) (fun z x t p ↦ Θ i.1 x.1 t z.2 p) A hu
    (fun x t j a c ↦ by
      refine (measurable_pi_apply c).comp ((measurable_pi_apply a).comp ((measurable_pi_apply j).comp
        ((hΘ i.1 x.1 t).comp (measurable_snd.prodMk (Measurable.prodMk ?_ measurable_const)))))
      exact Measurable.of_eval fun k ↦ Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦
        hu k x t a c)
  have hv (j : Fin r) (β : Fin d) :
      Measurable fun z : (ℤ → ShellField d) × Ω' ↦ dcV D i.1 (dcG M D hs ha i z.1) S j β := by
    simp only [dcV, cellAvg, finsum_eq_sum_of_fintype]
    exact measurable_const.add ((Finset.measurable_sum _ fun y _ ↦
      bkrem_measurable_sq (X := fun z : (ℤ → ShellField d) × Ω' ↦ dcG M D hs ha i z.1 j y)
        (Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ hGe j y a c) β).div_const _)
  have hV : Measurable fun z : (ℤ → ShellField d) × Ω' ↦
      dcWeight D i.1 (dcG M D hs ha i z.1) S :=
    Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun β _ ↦ hv j β
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ ?_
  simp only [dcPhiAt, Matrix.smul_apply, smul_eq_mul]
  exact (((hv k α).div hV).mul
    ((measurable_pi_apply c).comp ((measurable_pi_apply a).comp hΨ))).const_mul _

theorem dc_matInner_smul_left (c : ℝ) (X B : Mat d) : matInner (c • X) B = c * matInner X B := by
  simp only [matInner, matTranspose, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

theorem dc_matInner_sum_left {ι : Type*} (s : Finset ι) (X : ι → Mat d) (B : Mat d) :
    matInner (∑ k ∈ s, X k) B = ∑ k ∈ s, matInner (X k) B := by
  simp only [matInner, matTranspose, Matrix.transpose_sum, Finset.sum_mul, Matrix.trace_sum]

/-- The test matrix `U` of the design is `b⁻¹` times the cube matrix of the cell of the tuple. -/
theorem dcU_eq [NeZero d] (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (b : ℝ) (i : pairIndex d D.ambient L' L m) (ω : ℤ → ShellField d)
    (j : Fin r) (x : pairCells d D.ambient L' i.1)
    (t : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
    dcU D ha i.1 (dcG M D hs ha i ω) b j x t = b⁻¹ • cubeMatrix M.nu_pos L'
      (latticePt D.ambient i.1.2) (cube (latticePt D.ambient (x : Fin d → ℤ) +
        latticePt (D.slot j) (t j : Fin d → ℤ)) (D.slot j)) ω := by
  rw [dcU, dcG_eq_cubeMatrix, dcCellEquiv_val, latticePt_add, latticePt_dcScale (D.slot_le j)]

/-- The pair-cell average of the design average is the pairing of `Ψ` with the slope, averaged
over the pairs (`03:92`). -/
theorem dc_pairCellAvg_eq (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (b : ℝ) (ω : ℤ → ShellField d) (ω' : Ω')
    (U : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Fin r → Mat d)
    (hU : ∀ (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) t,
      U i.1 x.1 t = fun j ↦ dcU D ha i.1 (dcG M D hs ha i ω) b j x t)
    (P B : pairIndex d D.ambient L' L m → Mat d) :
    pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) (fun i x ↦
        ∑' Tq, (D.law Tq).toReal * ∑ j, matInner (Θ i.1 x.1 Tq ω' (U i.1 x.1 Tq, P i) j)
          (U i.1 x.1 Tq j * B i)) =
      (∑ᶠ i : pairIndex d D.ambient L' L m, matInner (dcPsi (fun t ↦ (D.law t).toReal)
        (dcU D ha i.1 (dcG M D hs ha i ω) b) (fun x t p ↦ Θ i.1 x.1 t ω' p) (P i)) (B i)) /
        Nat.card (pairIndex d D.ambient L' L m) := by
  rw [Proof.pairCellAvg_eq_pairAvg]
  congr 1
  refine finsum_congr fun i ↦ ?_
  rw [dcPsi_pairing, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_fintype]
  simp only [hU]

/-- The statement's `F` at a point, as the pairing of `Ψ` with the slope averaged over the pairs. -/
theorem dc_F_eq [NeZero d] (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L')
    (Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d) (z : (ℤ → ShellField d) × Ω')
    (Ui : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → (ℤ → ShellField d) → Fin r → Mat d)
    (hUi : ∀ i x Tq ω j, Ui i x Tq ω j = (meanFactor M L)⁻¹ • cubeMatrix M.nu_pos L'
      (latticePt D.ambient i.2) (cube (latticePt D.ambient x +
        latticePt (D.slot j) (Tq j : Fin d → ℤ)) (D.slot j)) ω) :
    pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) (fun i x ↦
        ∑' Tq, (D.law Tq).toReal * ∑ j, matInner
          (Θ i.1 x.1 Tq z.2 (Ui i.1 x.1 Tq z.1,
            bkobjP M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1) j)
          (Ui i.1 x.1 Tq z.1 j *
            (bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1 -
              ∫ ω', bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω'
                ∂M.P.toMeasure))) =
      (∑ᶠ i : pairIndex d D.ambient L' L m, matInner (dcPsi (fun t ↦ (D.law t).toReal)
        (dcU D ha i.1 (dcG M D hs ha i z.1) (meanFactor M L)) (fun x t p ↦ Θ i.1 x.1 t z.2 p)
        (dcP M i z.1)) (dcB M i z.1)) / Nat.card (pairIndex d D.ambient L' L m) :=
  dc_pairCellAvg_eq hs ha _ z.1 z.2 (fun i x t ↦ Ui i x t z.1)
    (fun i x t ↦ funext fun j ↦ by rw [hUi, dcU_eq]) (dcP M · z.1) (dcB M · z.1)

/-- AZ's functional of the piece `Φ_{k,α}` over the pairs of the slot's scale is the same sum over
the ambient pairs, with the objects of the block. -/
theorem dc_slot_eq [NeZero d] (hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (ha : D.ambient + 2 ≤ L') (b : ℝ) (S : Fin r → Fin d → ℝ) (E : ℝ)
    (Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
      (Fin r → Mat d) × Mat d → Fin r → Mat d)
    (k : Fin r) (α : Fin d) (z : (ℤ → ShellField d) × Ω') :
    (∑ᶠ ι : pairIndex d (D.slot k) L' L m, matInner
        (dcPhiAt M D hs ha b S E Θ k α ((dcPairEquiv (D.slot_le k) ha (hs k).2.1).symm ι) z
          (laggedFactor M (hs k) ι z.1))
        (coarseSlope M (hs k) ι z.1 - ∫ ω, coarseSlope M (hs k) ι ω ∂M.P.toMeasure)) /
      Nat.card (pairIndex d (D.slot k) L' L m) =
    dcGk M D hs ha b S E Θ k α z := by
  unfold dcGk dcP dcB
  set e := dcPairEquiv (d := d) (m := m) (D.slot_le k) ha (hs k).2.1
  have : Fintype (pairIndex d D.ambient L' L m) :=
    @Fintype.ofFinite _ (Proof.finite_pairIndex d D.ambient L' L m)
  have : Fintype (pairIndex d (D.slot k) L' L m) :=
    @Fintype.ofFinite _ (Proof.finite_pairIndex d (D.slot k) L' L m)
  simp only [finsum_eq_sum_of_fintype]
  congr 1
  · rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hl1 : latticePt (D.slot k) (e i).1.1 = latticePt D.ambient i.1.1 :=
      latticePt_dcScale (D.slot_le k) _
    have hl2 : latticePt (D.slot k) (e i).1.2 = latticePt D.ambient i.1.2 :=
      latticePt_dcScale (D.slot_le k) _
    have h1 := bkobj_eq_laggedFactor M (hs k) (e i)
    have h2 := bkobj_eq_coarseSlope M (hs k) (e i)
    rw [hl1, hl2] at h1 h2
    rw [← h1, ← h2, Equiv.symm_apply_apply]
  · exact_mod_cast Nat.card_congr e.symm

theorem dc_matInner_zero_left (B : Mat d) : matInner 0 B = 0 := by
  simp [matInner, matTranspose]

/-- A vanishing random variable satisfies any bound. -/
theorem dc_zero {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (F : Z → ℝ) (hF : ∀ z, F z = 0)
    (X : ENNReal) : Integrable F μ ∧ ENNReal.ofReal |∫ z, F z ∂μ| ≤ X := by
  rw [show F = fun _ ↦ 0 from funext hF]
  simp

theorem dcPsi_of_isEmpty {X T : Type*} [Fintype X] [Fintype T] [IsEmpty (Fin r)] (w : T → ℝ)
    (u : Fin r → X → T → Mat d) (Θ : X → T → (Fin r → Mat d) × Mat d → Fin r → Mat d) (A : Mat d) :
    dcPsi w u Θ A = 0 := by
  simp [dcPsi]

/-- The pieces recombine to the pairing of `Ψ` with the slope (`03:97`). -/
theorem dc_combine [Nonempty (Fin r)] [Nonempty (Fin d)] (hS : ∀ k α, 1 / 8 ≤ S k α) (hE : E ≠ 0)
    (z : (ℤ → ShellField d) × Ω') (P B : pairIndex d D.ambient L' L m → Mat d) :
    ∑ k, ∑ α, E * ((∑ᶠ i : pairIndex d D.ambient L' L m, matInner (dcPhiAt M D hs ha b S E Θ k α i z (P i)) (B i)) /
        Nat.card (pairIndex d D.ambient L' L m)) =
      (∑ᶠ i : pairIndex d D.ambient L' L m, matInner (dcPsi (fun t ↦ (D.law t).toReal)
        (dcU D ha i.1 (dcG M D hs ha i z.1) b)
        (fun x t p ↦ Θ i.1 x.1 t z.2 p) (P i)) (B i)) / Nat.card (pairIndex d D.ambient L' L m) := by
  classical
  have : Fintype (pairIndex d D.ambient L' L m) :=
    @Fintype.ofFinite _ (Proof.finite_pairIndex d D.ambient L' L m)
  simp only [finsum_eq_sum_of_fintype]
  have h1 (k : Fin r) (α : Fin d) : E * ((∑ i, matInner (dcPhiAt M D hs ha b S E Θ k α i z (P i))
      (B i)) / Nat.card (pairIndex d D.ambient L' L m)) = (∑ i, E * matInner
        (dcPhiAt M D hs ha b S E Θ k α i z (P i)) (B i)) /
          Nat.card (pairIndex d D.ambient L' L m) := by
    rw [mul_div_assoc', Finset.mul_sum]
  simp only [h1, ← Finset.sum_div]
  congr 1
  calc _ = ∑ k, ∑ i, ∑ α, E * matInner (dcPhiAt M D hs ha b S E Θ k α i z (P i)) (B i) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ α, E * matInner (dcPhiAt M D hs ha b S E Θ k α i z (P i)) (B i) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [← dcPhiAt_sum hS hE i z (P i)]
        simp only [dc_matInner_sum_left, dc_matInner_smul_left]

end IntermittentField
