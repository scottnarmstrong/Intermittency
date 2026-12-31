module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Ext.Scale.FaceZero
import IntermittentField.Inviscid.Cells.Bound

/-!
# The structure functions at a fixed depth: the bounds given by the faces

A cell matrix `𝔹_Q` of scale `n` in `□_m` is an average over faces, so `|𝔹_Qᵗ e'| ≤ C 3^{m-n}` with `C = C(d)`: in
every environment and for every `ν > 0` (`exconv_face_le`), and almost surely at `ν = 0` (`scale_face_zero_le`). At a
fixed depth this bounds the moments of all orders, uniformly in the viscosity, and compares two orders `p ≤ q` by
`𝒮_q ≤ (C 3^{m-n})^{q-p} 𝒮_p` (Theorem 3.5, used in `sections/06-pressure.tex:52-57`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Validity

variable {d : ℕ}

/-- For values in `[0, K]` the averages of two powers `p ≤ q` satisfy `⨍ v^q ≤ K^{q-p} ⨍ v^p`. -/
private theorem cellAvg_rpow_le {s : Set (Fin d → ℤ)} (hs : s.Finite) {v : s → ℝ} {K p q : ℝ}
    (h0 : ∀ y, 0 ≤ v y) (hK : ∀ y, v y ≤ K) (hp : 0 < p) (hpq : p ≤ q) :
    cellAvg s (fun y ↦ v y ^ q) ≤ K ^ (q - p) * cellAvg s fun y ↦ v y ^ p := by
  have := hs.fintype
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
  calc v y ^ q = v y ^ (q - p) * v y ^ p := by
        rw [← Real.rpow_add_of_nonneg (h0 y) (sub_nonneg.2 hpq) hp.le, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 y) (hK y) (sub_nonneg.2 hpq))
        (Real.rpow_nonneg (h0 y) p)

/-- The face bound at `ν > 0`, with one constant `C = C(d)` for all viscosities, laws and scales: the observed cell
matrices, the structure functions of every order `p > 0`, and the comparison of two orders. -/
theorem exists_structureFn_face_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
      ∀ (m n : ℤ) (hm : n + 2 ≤ m),
        (∀ (ω : ℤ → ShellField d) (y : cellIndex d n (m - 2)), Book.Ch02.vecNorm (matVecMul (matTranspose
          (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω)) e') ≤ C * (3 : ℝ) ^ (m - n)) ∧
        ∀ p : ℝ, 0 < p →
          structureFn M e' p m n hm ≤ ENNReal.ofReal ((C * (3 : ℝ) ^ (m - n)) ^ p) ∧
          ∀ q : ℝ, p ≤ q → structureFn M e' q m n hm ≤
            ENNReal.ofReal ((C * (3 : ℝ) ^ (m - n)) ^ (q - p)) * structureFn M e' p m n hm := by
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  refine ⟨C, hC, fun M e' he m n hm ↦ ?_⟩
  have hv : ∀ (ω : ℤ → ShellField d) (y : cellIndex d n (m - 2)), Book.Ch02.vecNorm (matVecMul
      (matTranspose (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp) ω)) e') ≤
        C * (3 : ℝ) ^ (m - n) := fun ω y ↦
    (exconv_vecNorm_transpose_le_frobNorm _ he).trans (HC M.nu_pos hm _ ω).2
  refine ⟨hv, fun p hp ↦ ⟨?_, fun q hpq ↦ ?_⟩⟩
  · refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity)
      fun y ↦ Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _) (hv ω y) hp.le)).trans ?_
    simp
  · unfold structureFn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (cellAvg_rpow_le (finite_cellIndex d n (m - 2))
      (fun _ ↦ Book.Ch02.vecNorm_nonneg _) (hv ω) hp hpq)

/-- The face bound at `ν = 0`: almost surely for the cell matrices of `u⁰_0`, and for the structure functions
`𝒮⁰_p(N)` of every order `p > 0`, with the comparison of two orders. -/
theorem exists_inviscidStructureFn_face_bound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        (∀ᵐ ω ∂M.P.toMeasure, ∀ y : cellIndex d (-N) (-2), Book.Ch02.vecNorm (matVecMul (matTranspose
          (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ≤ C * (3 : ℝ) ^ N) ∧
        ∀ p : ℝ, 0 < p →
          inviscidStructureFn M e' p N hN ≤ ENNReal.ofReal ((C * (3 : ℝ) ^ N) ^ p) ∧
          ∀ q : ℝ, p ≤ q → inviscidStructureFn M e' q N hN ≤
            ENNReal.ofReal ((C * (3 : ℝ) ^ N) ^ (q - p)) * inviscidStructureFn M e' p N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, γA, hγA, H⟩ := scale_face_zero_le d hd cstar hcstar
  refine ⟨C, hC, γA, hγA, fun γ hγ hle M hM hrot e' he N hN ↦ ?_⟩
  have hfin : (cellIndex d (-N) (-2)).Finite := finite_cellIndex d (-N) (-2)
  have := hfin.to_subtype
  have hv : ∀ᵐ ω ∂M.P.toMeasure, ∀ y : cellIndex d (-N) (-2), Book.Ch02.vecNorm (matVecMul
      (matTranspose (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ≤ C * (3 : ℝ) ^ N := by
    refine ae_all_iff.2 fun y ↦ ?_
    filter_upwards [H γ hγ hle M hM hrot (n := -N) (m := 0) (by omega) (y := y) (by simp)] with ω hω
    simpa using (exconv_vecNorm_transpose_le_frobNorm _ he).trans hω.2
  refine ⟨hv, fun p hp ↦ ⟨?_, fun q hpq ↦ ?_⟩⟩
  · refine (lintegral_mono_ae (hv.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le
      (by positivity) fun y ↦ Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _) (hω y) hp.le))).trans ?_
    simp
  · unfold inviscidStructureFn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hv.mono fun ω hω ↦ ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (cellAvg_rpow_le hfin
      (fun _ ↦ Book.Ch02.vecNorm_nonneg _) hω hp hpq)

end ScalarMultifractal.OrderOne.Validity
