module

public import IntermittentField.Signed.Mollify.Smooth
public import IntermittentField.Signed.Mollify.Kernel

/-!
# `x ↦ T(ρ_ε(x - ·))` is smooth, with derivatives `T(∂ρ_ε(x - ·))`

`sections/07-inviscid.tex:219-225`: for a bounded functional `T` on `H^s` test functions supported in `O`
(`SgmolBounded`) and `ε` with `B(x, ε) ⊆ O` on an open set `W`, the mollified distribution
`S_ε T (x) = T(ρ_ε(x - ·))` is smooth on `W`, with `∂_w S_ε T (x) = T((∂_w ρ_ε)(x - ·))`.
-/

public section

namespace IntermittentField

open MeasureTheory Metric FourierTransform

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The kernel `ρ_ε` is even when `ρ` is. -/
theorem sgmolRho_even {ρ : E → ℝ} (heven : ∀ x, ρ (-x) = ρ x) (ε : ℝ) (x : E) :
    sgmolRho ρ ε (-x) = sgmolRho ρ ε x := by
  simp [sgmolRho, ← heven (ε⁻¹ • x)]

/-- `ρ_ε(x - ·)` is a test function supported in `B(x, ε)`. -/
theorem sgmolRho_shift_mem {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1)
    {ε : ℝ} (hε : 0 < ε) {O : Set E} {x : E} (hxO : ball x ε ⊆ O) :
    (fun y ↦ sgmolRho ρ ε (x - y)) ∈ SgmolTest O := by
  refine ⟨(sgmolRho_contDiff hρ ε).comp (contDiff_const.sub contDiff_id),
    (sgmolRho_hasCompactSupport hsupp hε).comp_homeomorph (Homeomorph.subLeft x), ?_⟩
  have hts : tsupport (fun y ↦ sgmolRho ρ ε (x - y)) = (fun y ↦ x - y) ⁻¹' tsupport (sgmolRho ρ ε) := by
    rw [tsupport, tsupport, show (fun y ↦ sgmolRho ρ ε (x - y)) = sgmolRho ρ ε ∘ (Homeomorph.subLeft x) from rfl,
      Function.support_comp_eq_preimage, ← (Homeomorph.subLeft x).preimage_closure]
    rfl
  rw [hts]
  intro y hy
  apply hxO
  have := tsupport_sgmolRho_subset hsupp hε hy
  rw [mem_ball_zero_iff] at this
  rw [mem_ball, dist_comm, dist_eq_norm]
  exact this

/-- **`S_ε T` is smooth** (07:219-225): for `T` a bounded linear functional on `H^s` test functions supported
in `O`, the map `x ↦ T(ρ_ε(x - ·))` is smooth on every open `W` with `B(x, ε) ⊆ O` for `x ∈ W`, and its
derivative in the direction `w` is `T((∂_w ρ_ε)(x - ·))`. -/
theorem sgmol_contDiff_apply {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (heven : ∀ x, ρ (-x) = ρ x)
    (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} {T : (E → ℝ) → ℝ} (hT : SgmolBounded s O T)
    {ε : ℝ} (hε : 0 < ε) {W : Set E} (hW : IsOpen W) (hWO : ∀ x ∈ W, ball x ε ⊆ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ T (fun y ↦ sgmolRho ρ ε (x - y))) W ∧
      ∀ x ∈ W, ∀ w : E, fderiv ℝ (fun x ↦ T (fun y ↦ sgmolRho ρ ε (x - y))) x w =
        T (fun y ↦ fderiv ℝ (sgmolRho ρ ε) (x - y) w) := by
  obtain ⟨Z, hZ, hrep⟩ := sgmol_riesz hT
  have hκ := sgmolRho_contDiff hρ ε
  have hc := sgmolRho_hasCompactSupport hsupp hε
  have he := sgmolRho_even heven ε
  have hG := sgmol_contDiff_fourier hκ hc hZ s
  have heq : Set.EqOn (fun x ↦ T (fun y ↦ sgmolRho ρ ε (x - y)))
      (fun x : E ↦ (𝓕 (fun ξ : E ↦ starRingEnd ℂ (Z ξ) * sgmolJ s (sgmolRho ρ ε) ξ) x).re) W :=
    fun x hx ↦ sgmol_apply_eq he hrep (sgmolRho_shift_mem hρ hsupp hε (hWO x hx))
  refine ⟨hG.contDiffOn.congr heq, fun x hx w ↦ ?_⟩
  rw [(Filter.eventuallyEq_of_mem (hW.mem_nhds hx) heq).fderiv_eq]
  exact sgmol_fderiv_apply hκ hc he hZ hrep (sgmolRho_shift_mem hρ hsupp hε (hWO x hx)) w

end IntermittentField
