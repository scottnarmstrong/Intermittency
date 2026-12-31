module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Crossover.Columns.Moments
import ScalarMultifractal.Increments.Direction.Seminorm

/-! # A dominant slope

Lemma 11.1 (`sections/11-increments.tex:15-28`). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal

noncomputable section

/-- Lemma 11.1 (a dominant slope). For `l ≥ n + 2`, `p ≥ 2`, unit vectors `e` and `e'`, if
`0 < 𝓢_p(l; n) < ∞` there is a deterministic unit `f` such that for every `ζ ∈ ℝ^d` the cell average
`Y(ζ) = ⨍_{Q ∈ 𝒞_n(□_{l−2})} |e·𝔹_{□_l,Q} ζ|^p` is integrable and
`𝔼[Y(ζ)]^{1/p} ≥ d⁻¹ |f·ζ| 𝓢_p(l; n)^{1/p}`. -/
theorem dominant_slope (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (n l : ℤ) (hl : n + 2 ≤ l)
    (p : ℝ) (hp : 2 ≤ p) (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1)
    (he' : Book.Ch02.vecNorm e' = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let Y : Vec d → (ℤ → ShellField d) → ℝ := fun ζ ω ↦
      cellAvg (cellIndex d n (l - 2)) fun y ↦
        |vecDot e (matVecMul (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ζ)| ^ p
    0 < structureFn M e' p l n hl → structureFn M e' p l n hl < ⊤ →
    ∃ f : Vec d, Book.Ch02.vecNorm f = 1 ∧ ∀ ζ : Vec d,
      Integrable (Y ζ) M.P.toMeasure ∧
      (d : ℝ)⁻¹ * |vecDot f ζ| * (structureFn M e' p l n hl).toReal ^ (1 / p) ≤
        (∫ ω, Y ζ ω ∂M.P.toMeasure) ^ (1 / p) := by
  classical
  have : NeZero d := ⟨by omega⟩
  intro Y hS hStop
  have hp0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let I := cellIndex d n (l - 2)
  let : Fintype I := (finite_cellIndex d n (l - 2)).fintype
  let W (y : I) (ω : ℤ → ShellField d) : Vec d :=
    matVecMul (matTranspose (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e
  have hW (y : I) : Measurable (W y) := measurable_pi_iff.2 fun i ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_cellMatrix M.nu_pos hl (by simp) j i).mul_const _
  have hI : Nonempty I := by
    by_contra h
    have h := not_nonempty_iff.1 h
    simp [structureFn, cellAvg, I] at hS
  have hlow := (columns_signedPerm_moment_bounds hd hcstar M hM hRot hl hp e he).2.2
  have hupp := (columns_signedPerm_moment_bounds hd hcstar M hM hRot hl hp e' he').2.2
  dsimp only at hlow hupp
  have hF : structureFn M e p l n hl = ∫⁻ ω, ENNReal.ofReal
      ((∑ y, Book.Ch02.vecNorm (W y ω) ^ p) / Fintype.card I) ∂M.P.toMeasure := by
    simp only [structureFn, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, W, I]
  have hc : ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hZ := ne_top_of_le_ne_top hStop.ne hupp.1
  have hfin : structureFn M e p l n hl ≠ ⊤ :=
    ne_top_of_le_ne_top (fun h ↦ hZ (by rw [h, ENNReal.mul_top hc])) hlow.2
  have hs : ENNReal.ofReal ((d : ℝ) ^ (-p / 2) * (structureFn M e' p l n hl).toReal) ≤
      structureFn M e p l n hl := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hStop.ne]
    exact (mul_le_mul_right hupp.2 _).trans hlow.1
  obtain ⟨f, hf, H⟩ := exists_dominant_direction (by omega : 0 < d) hp hW
    (mul_pos (by positivity) (ENNReal.toReal_pos hS.ne' hStop.ne)) (hF ▸ hs) (hF ▸ hfin)
  have hY (ζ : Vec d) : (fun ω ↦ (∑ y, |vecDot (W y ω) ζ| ^ p) / Fintype.card I) = Y ζ := by
    funext ω
    simp only [Y, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, W, I]
    refine congrArg (· / _) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [vecDot_comm, vecDot_matVecMul_transpose, vecDot_comm]
  refine ⟨f, hf, fun ζ ↦ ⟨hY ζ ▸ (H ζ).1, ?_⟩⟩
  have h := (H ζ).2
  rw [hY ζ] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_mul hd0.le,
    show -p / 2 * (1 / p) = -(1 / 2) by field_simp, Real.rpow_neg hd0.le, ← Real.sqrt_eq_rpow, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hd0.le]
  ring

end

end ScalarMultifractal
