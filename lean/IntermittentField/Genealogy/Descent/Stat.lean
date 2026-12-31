module

public import IntermittentField.Genealogy.Descent.Tile
public import IntermittentField.Genealogy.Descent.Stationary
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.neZero_of_model
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Block.Decoupling.Reindex
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Frozen.cube_isDomain

/-! # Expected cell averages of the matrices `𝔹_{W_s(Q),Q}` are stationary (`06:8`, `06:29`)

For `a ≥ b` and `G` a nonnegative continuous function of two matrices, the expected average of
`G(𝔹_{W_a(Q),Q}, 𝔹_{W_b(Q),Q})` over `Q ∈ 𝒞_n(□_l)` does not depend on `l ≥ a - 2`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Translating the cell by a point of the coarse lattice translates its ancestor of any larger scale. -/
theorem gndesc_descentCentre_add_lattice {n b : ℤ} (hn : n ≤ b - 2) {z : Fin d → ℤ}
    (hz : ∀ i, (3 : ℤ) ^ (b - 2 - n).toNat ∣ z i) (y : Fin d → ℤ) :
    descentCentre n b (z + y) = latticePt n z + descentCentre n b y := by
  choose w hw using hz
  have hzw : latticePt n z = latticePt (b - 2) w := by
    ext i
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, hw i]
    push_cast
    rw [← mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    ring_nf
  have hc : cellOf (b - 2) (latticePt n (z + y)) = w + cellOf (b - 2) (latticePt n y) := by
    ext i
    simp only [cellOf, Pi.add_apply]
    have : latticePt n (z + y) i / (3 : ℝ) ^ (b - 2) =
        latticePt n y i / (3 : ℝ) ^ (b - 2) + (w i : ℝ) := by
      have := congrFun hzw i
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_add] at this ⊢
      field_simp
      linarith
    rw [this, round_add_intCast]
    ring
  unfold descentCentre
  rw [hc, hzw]
  ext i
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.cast_add]
  ring

/-- The ancestor of a cell of `□_{a-2}` at scale `a` is the origin cube. -/
theorem gndesc_descentCentre_zero {n a : ℤ} (hna : n ≤ a - 2) {r : Fin d → ℤ}
    (hr : r ∈ cellIndex d n (a - 2)) : descentCentre n a r = 0 := by
  have := gndesc_descentCentre_add (d := d) (n := n) (s := a) hna (z := 0) (fun i ↦ dvd_zero _) hr
  rw [zero_add] at this
  rw [this]
  ext i
  simp [latticePt]

/-- Stationarity under the translation `y ↦ z + y`, `z ∈ 3^{a-2} ℤ^d`, of the cell `Q_y` and its ancestors. -/
theorem gndesc_lintegral_descent_add (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n a b l : ℤ} (hna : n + 2 ≤ a) (hnb : n + 2 ≤ b) (hba : b ≤ a)
    {G : Mat d × Mat d → ℝ≥0∞} (hG : Measurable G) {z r : Fin d → ℤ}
    (hz : z ∈ subcubeIndex d n (a - 2) l) (hr : r ∈ cellIndex d n (a - 2)) :
    haveI := neZero_of_model M
    ∫⁻ ω, G (cubeMatrix M.nu_pos a (descentCentre n a (z + r)) (cube (latticePt n (z + r)) n) ω,
        cubeMatrix M.nu_pos b (descentCentre n b (z + r)) (cube (latticePt n (z + r)) n) ω)
        ∂M.P.toMeasure =
      ∫⁻ ω, G (cubeMatrix M.nu_pos a (descentCentre n a r) (cube (latticePt n r) n) ω,
        cubeMatrix M.nu_pos b (descentCentre n b r) (cube (latticePt n r) n) ω) ∂M.P.toMeasure := by
  have hz1 := hz.1
  have hz2 : ∀ i, (3 : ℤ) ^ (b - 2 - n).toNat ∣ z i := fun i ↦
    (pow_dvd_pow _ (by omega)).trans (hz1 i)
  have h0 := gndesc_descentCentre_zero (n := n) (a := a) (by omega) hr
  rw [gndesc_descentCentre_add (by omega) hz1 hr, gndesc_descentCentre_add_lattice (by omega) hz2,
    latticePt_add, h0]
  have hb : cube (latticePt n r) n ⊆ cube (descentCentre n b r) b :=
    gndesc_cube_subset_descentCentre (by omega) (by omega : b ≤ (a - 2) + 2) hr
  have ha : cube (latticePt n r) n ⊆ cube 0 a := by
    have := (gndesc_cell_subset (n := n) (s := a) (x := 0) hna (by simpa using hr)).2
    rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at this
  simpa only [add_zero] using gndesc_lintegral_translate d hd cstar γ hcstar M hM hRot
    (latticePt n z) 0 (descentCentre n b r) (latticePt n r) ha hb hG

/-- The expected average of `G(𝔹_{W_a(Q),Q}, 𝔹_{W_b(Q),Q})` over `Q ∈ 𝒞_n(□_l)` does not depend on
`l ≥ a - 2` (`b ≤ a`, `G ≥ 0` measurable): stationarity and the tiling of `𝒞_n(□_l)` by `z + 𝒞_n(□_{a-2})`. -/
theorem gndesc_lintegral_cellAvg_descent (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) {n a b l : ℤ} (hna : n + 2 ≤ a) (hnb : n + 2 ≤ b) (hba : b ≤ a)
    (hal : a - 2 ≤ l) {G : Mat d × Mat d → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n l) fun y ↦
        G (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω,
          cubeMatrix M.nu_pos b (descentCentre n b y) (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure =
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (a - 2)) fun y ↦
        G (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω,
          cubeMatrix M.nu_pos b (descentCentre n b y) (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure := by
  have := neZero_of_model M
  have hav : ∀ k, a - 2 ≤ k →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦
        G (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω,
          cubeMatrix M.nu_pos b (descentCentre n b y) (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure =
      (Nat.card (cellIndex d n k) : ℝ≥0∞)⁻¹ * ∑ᶠ y : cellIndex d n k, ∫⁻ ω, ENNReal.ofReal
        (G (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω,
          cubeMatrix M.nu_pos b (descentCentre n b y) (cube (latticePt n y) n) ω))
        ∂M.P.toMeasure := fun k hk ↦ by
    refine gndesc_lintegral_cellAvg (finite_cellIndex d n k) _ (fun y ↦ ?_) fun y ω ↦ hG0 _
    have hQ : ∀ c, n + 2 ≤ c → c ≤ a → cube (latticePt n (y : Fin d → ℤ)) n ⊆
        cube (descentCentre n c y) c := fun c h1 h2 ↦
      gndesc_cube_subset_descentCentre (by omega) (by omega) y.2
    exact hG.comp_aemeasurable
      ((gndesc_aemeasurable_cubeMatrix M a _ (cube_isDomain _ _).1.measurableSet
        (hQ a hna le_rfl)).prodMk
        (gndesc_aemeasurable_cubeMatrix M b _ (cube_isDomain _ _).1.measurableSet
          (hQ b hnb hba)))
  refine (hav l hal).trans (Eq.trans ?_ (hav (a - 2) le_rfl).symm)
  refine gndesc_avg_tile (d := d) (n := n) (k := a - 2) (l := l) (by omega) hal
    (fun y ↦ ∫⁻ ω, ENNReal.ofReal
      (G (cubeMatrix M.nu_pos a (descentCentre n a y) (cube (latticePt n y) n) ω,
        cubeMatrix M.nu_pos b (descentCentre n b y) (cube (latticePt n y) n) ω))
      ∂M.P.toMeasure) fun z hz r hr ↦ ?_
  exact gndesc_lintegral_descent_add d hd cstar γ hcstar M hM hRot hna hnb hba
    hG.ennreal_ofReal hz hr

end IntermittentField
