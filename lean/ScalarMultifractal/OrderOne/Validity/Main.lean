module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Genealogy.Descent.Average
import AnomalousScaling.TwoLevel.Window.Objects
import ScalarMultifractal.OrderOne.Validity.FaceBound

/-!
# Validity of the structure functions of every order `p > 0`, at `ν > 0` and at `ν = 0`

The validity clauses of Theorem 3.5 and Proposition 6.3 of *The multifractal structure*
(`sections/02-results.tex:67-73`, `sections/06-pressure.tex:52-69`): the cell average inside `𝒮_p(m; n)` and `𝒮⁰_p(N)`
is a.e. measurable and its mean is in `(0, ∞)`. Finiteness is the face bound. Positivity is `𝒮_1 ≥ 3/4` (Jensen,
`scale_face`) and, below the order one, the comparison of orders of `FaceBound`. Hence at fixed scales
`log 𝒮_p(m; n) → log 𝒮⁰_p(m - n)` as `ν ↓ 0`.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Validity

/-- A family of moments, finite in every order, with `𝒮_q ≤ K_{p,q} 𝒮_p` for `p ≤ q` and positive from the order one
on, is positive in every order. -/
private theorem pos_of_order_comparison {S : ℝ → ℝ≥0∞} (h1 : ∀ p : ℝ, 1 ≤ p → 0 < S p)
    (h : ∀ p q : ℝ, 0 < p → p ≤ q → ∃ K : ℝ, S q ≤ ENNReal.ofReal K * S p) {p : ℝ} (hp : 0 < p) :
    0 < S p := by
  obtain ⟨K, hK⟩ := h p (max p 1) hp (le_max_left _ _)
  refine pos_iff_ne_zero.2 fun h0 ↦ (h1 _ (le_max_right p 1)).ne' ?_
  rw [h0, mul_zero] at hK
  exact le_antisymm hK zero_le

/-- The integrand of `𝒮⁰_p(N)` is a.e. measurable. -/
private theorem aemeasurable_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (p : ℝ) (N : ℤ), 2 ≤ N →
        AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)) M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := exconv_tendsto_cell d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p N hN ↦ ?_⟩
  have := (finite_cellIndex d (-N) (-2)).fintype
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine ENNReal.measurable_ofReal.comp_aemeasurable
    ((Finset.aemeasurable_fun_sum _ fun y _ ↦ ?_).div_const _)
  have hsub := (gndesc_cell_subset (n := -N) (s := 0) (x := 0) (y := y.1) (by omega) (by simp)).2
  rw [TwoLevel.latticePt_zero] at hsub
  exact (H γ hγ hle M hM hrot e' he 1 le_rfl 0 (-N) y hsub).1.pow_const p

/-- **Validity of the structure functions, every order `p > 0`.** For small `γ` and every law, `𝒮_p(m; n)`, for every
`ν > 0` and all scales `m ≥ n + 2`, and `𝒮⁰_p(N)`, for every `N ≥ 2`, have an a.e. measurable integrand and a value in
`(0, ∞)`. There is no condition on the molecular ratio and no upper limit for the order. -/
theorem exists_structureFn_valid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 0 < p →
        (∀ (m n : ℤ) (hm : n + 2 ≤ m),
          AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω)) e') ^ p)) M.P.toMeasure ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (fun ω ↦ ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cv, -, HV⟩ := exists_structureFn_face_bound d
  obtain ⟨C0, -, γ1, hγ1, H0⟩ := exists_inviscidStructureFn_face_bound d hd cstar hcstar
  obtain ⟨γ2, hγ2, HF⟩ := scale_face d hd cstar hcstar
  obtain ⟨γ3, hγ3, HM⟩ := aemeasurable_inviscid d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min hγ1 (lt_min hγ2 hγ3),
    fun γ hγ hle M hM hrot e' he p hp ↦ ⟨fun m n hm ↦ ?_, fun N hN ↦ ?_⟩⟩
  · have hle2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hB := (HV M e' he m n hm).2
    refine ⟨(exconv_measurable_cellAvg M hm
      (f := fun B ↦ Book.Ch02.vecNorm (matVecMul (matTranspose B) e') ^ p)
      ((gndesc_continuous_vecNorm_transpose e').measurable.pow_const p)).aemeasurable, ?_,
      (hB p hp).1.trans_lt ENNReal.ofReal_lt_top⟩
    refine pos_of_order_comparison (S := fun q ↦ structureFn M e' q m n hm) (fun q hq ↦ ?_)
      (fun r q hr hrq ↦ ⟨_, (hB r hr).2 q hrq⟩) hp
    exact (ENNReal.ofReal_pos.2 (by positivity)).trans_le
      ((HF γ hγ hle2 M hM hrot e' he q hq).1 m n hm)
  · have hle2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hB := (H0 γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he N hN).2
    refine ⟨HM γ hγ (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) M hM hrot e' he p N hN, ?_,
      (hB p hp).1.trans_lt ENNReal.ofReal_lt_top⟩
    refine pos_of_order_comparison (S := fun q ↦ inviscidStructureFn M e' q N hN) (fun q hq ↦ ?_)
      (fun r q hr hrq ↦ ⟨_, (hB r hr).2 q hrq⟩) hp
    exact (ENNReal.ofReal_pos.2 (by positivity)).trans_le
      ((HF γ hγ hle2 M hM hrot e' he q hq).2 N hN)

/-- **Transport to `ν = 0` at fixed scales.** For every order `p > 0` and all scales `m ≥ n + 2`,
`log 𝒮_p(m; n) → log 𝒮⁰_p(m - n)` as `ν ↓ 0`, for one law. -/
theorem exists_tendsto_log_structureFn (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 0 < p → ∀ (m n : ℤ) (hm : n + 2 ≤ m),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          Real.log (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p m n hm).toReal)
          (comap Subtype.val (𝓝[>] 0))
          (𝓝 (Real.log (inviscidStructureFn M e' p (m - n) (by omega)).toReal)) := by
  obtain ⟨γ1, hγ1, HL⟩ := exjoin_structure_limit d hd cstar hcstar
  obtain ⟨γ2, hγ2, HV⟩ := exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle M hM hrot e' he p hp m n hm ↦ ?_⟩
  obtain ⟨-, h0, htop⟩ := (HV γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he p hp).2 (m - n) (by omega)
  exact ((ENNReal.tendsto_toReal htop.ne).comp
    (HL γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he p hp m n hm)).log
      (ENNReal.toReal_pos h0.ne' htop.ne).ne'

end ScalarMultifractal.OrderOne.Validity
