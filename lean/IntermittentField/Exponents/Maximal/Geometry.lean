module

public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Weighted.Defs.Window
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.Tactic.Positivity

/-!
# Geometry of the cube `Q_*` of Lemma 8.4

`sections/08-exponents.tex:160–170`. For a window `w = (Id, z, L)` and a lattice point `z_*` of `R₀ℤ^d` within
`R₀/2` of `z` in the norm `|·|_∞`, the cube `Q_* = z_* + □_{l_*+j_d}` contains `W_w`, the closed neighbourhood
`N_{ρ₂}(V)` of the parent window `V`, and lies at distance at least `√d R₀` from `Ω_w = N_{ρ_c+3}(w)`; and
`U_* ⊆ ½D`. Everything is in the sup norm of `Vec d`.
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Root
open AnomalousScaling.Weighted

namespace IntermittentField

variable {d : ℕ}

/-- The sup norm is at most the Euclidean norm. -/
theorem exmax_norm_le_vecNorm (x : Vec d) : ‖x‖ ≤ vecNorm x :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The window cube of a window without rotation is the cube of its centre. -/
theorem exmax_carrier_of_rot_one {w : Window d} (h : w.rot = 1) :
    w.carrier = cube w.centre w.scale := by
  have h1 : matVecMul (w.rot : Mat d) = id := by
    rw [h]
    exact funext Matrix.one_mulVec
  rw [Window.carrier, rotCube, h1, Set.image_id]

/-- The choice of `j_d`: `3^{j_d}` dominates `8(ρ_c+3)(√d+1)`. -/
theorem exmax_exists_jd (d : ℕ) :
    ∃ jd : ℕ, 1 ≤ jd ∧ 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (8 * (rhoC d + 3) * (Real.sqrt d + 1))
    (by norm_num : (1 : ℝ) < 3)
  exact ⟨n + 1, by omega, hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

private theorem rhoC_ge : 1 ≤ rhoC d + 3 ∧ rho2 d ≤ rhoC d + 3 := by
  have h : (0 : ℝ) ≤ (3 : ℝ) ^ cG d := by positivity
  unfold rhoC rho2
  constructor <;> linarith only [h]

/-- The three containments of Lemma 8.4 for `Q_*`, with `R₀ = 3^{l_*}`, `t = 3^{scale V}`: `W_w ⊆ Q_*`,
`closure N_{ρ₂}(V) ⊆ Q_*`, and the distance from `Ω_w` to the complement of `Q_*`. -/
theorem exmax_geom {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    {w V : Window d} (hw : w.rot = 1) (hV : V.rot = 1) {ls : ℤ} {zs : Vec d}
    (hws : w.scale ≤ V.scale) (hsc : 81 * (3 : ℝ) ^ V.scale ≤ (3 : ℝ) ^ ls)
    (hcz : ‖w.centre - zs‖ ≤ (3 : ℝ) ^ ls / 2) (hvc : ‖V.centre - w.centre‖ ≤ (3 : ℝ) ^ V.scale / 18) :
    w.carrier ⊆ cube zs (ls + jd) ∧ closure (V.nbhd (rho2 d)) ⊆ cube zs (ls + jd) ∧
      ∀ y ∈ w.nbhd (rhoC d + 3), ∀ x ∈ (cube zs (ls + jd))ᶜ,
        Real.sqrt d * (3 : ℝ) ^ ls ≤ vecNorm (y - x) := by
  obtain ⟨hA1, hA2⟩ := (rhoC_ge (d := d))
  set R := (3 : ℝ) ^ ls with hR
  set t := (3 : ℝ) ^ V.scale with ht
  set a := (3 : ℝ) ^ w.scale with ha
  set J := (3 : ℝ) ^ jd with hJ
  set u := Real.sqrt d with hu
  set A := rhoC d + 3 with hA
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hR0 : 0 < R := zpow_pos (by norm_num) _
  have ht0 : 0 < t := zpow_pos (by norm_num) _
  have hat : a ≤ t := zpow_le_zpow_right₀ (by norm_num) hws
  have hQ : (3 : ℝ) ^ (ls + jd) = R * J := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hAu : 0 ≤ A * u := by positivity
  have hJ' : 8 * A * u + 8 * A ≤ J := by nlinarith only [hjd]
  have ht81 : t ≤ R / 81 := by linarith only [hsc]
  have hmem : ∀ x, x ∈ cube zs (ls + jd) ↔ ‖x - zs‖ < R * J / 2 := fun x ↦ by
    rw [mem_cube_iff_norm_sub_lt, hQ, mul_div_assoc]
  -- the key size relations, all multiples of `R`
  have hρ2 : rho2 d * u ≤ A * u := mul_le_mul_of_nonneg_right hA2 hu0
  have hρ0 : 0 ≤ rho2 d := by unfold rho2; positivity
  refine ⟨fun y hy ↦ ?_, ?_, fun y hy x hx ↦ ?_⟩
  · rw [exmax_carrier_of_rot_one hw, mem_cube_iff_norm_sub_lt] at hy
    rw [hmem]
    have h1 := norm_sub_le_norm_sub_add_norm_sub y w.centre zs
    nlinarith only [h1, hy, hcz, hat, ht81, hR0, hJ', hAu, hA1]
  · have hsub : V.nbhd (rho2 d) ⊆ Metric.closedBall zs (R / 2 + R * (A * u + 1) / 81) := by
      rintro x ⟨y, hy, hxy⟩
      rw [exmax_carrier_of_rot_one hV, mem_cube_iff_norm_sub_lt] at hy
      rw [mem_closedBall_iff_norm]
      have h1 := norm_sub_le_norm_sub_add_norm_sub x y V.centre
      have h2 := norm_sub_le_norm_sub_add_norm_sub x V.centre w.centre
      have h3 := norm_sub_le_norm_sub_add_norm_sub x w.centre zs
      have h4 := exmax_norm_le_vecNorm (x - y)
      have h5 : rho2 d * u * t ≤ A * u * (R / 81) :=
        mul_le_mul hρ2 ht81 ht0.le hAu
      nlinarith only [h1, h2, h3, h4, hxy, hy, hvc, hcz, h5, ht81, hR0, hA1, ht0]
    refine (closure_minimal hsub Metric.isClosed_closedBall).trans fun x hx ↦ ?_
    rw [hmem, ← dist_eq_norm]
    rw [Metric.mem_closedBall] at hx
    nlinarith only [hx, hR0, hJ', hAu, hA1]
  · obtain ⟨y', hy', hyy'⟩ := hy
    rw [exmax_carrier_of_rot_one hw, mem_cube_iff_norm_sub_lt] at hy'
    rw [Set.mem_compl_iff, hmem, not_lt] at hx
    have h1 := norm_sub_le_norm_sub_add_norm_sub y y' w.centre
    have h2 := norm_sub_le_norm_sub_add_norm_sub y w.centre zs
    have h3 := norm_sub_le_norm_sub_add_norm_sub x y zs
    have h4 := exmax_norm_le_vecNorm (y - x)
    have h5 := exmax_norm_le_vecNorm (y - y')
    have h6 : A * u * a ≤ A * u * (R / 81) := mul_le_mul_of_nonneg_left (hat.trans ht81) hAu
    rw [norm_sub_rev x y] at h3
    have hyy'' : vecNorm (y - y') < A * u * a := hyy'
    have hy'' : ‖y' - w.centre‖ < a / 2 := hy'
    have h7 : R * (8 * A * u + 8 * A) ≤ R * J := mul_le_mul_of_nonneg_left hJ' hR0.le
    have h8 : u * R ≤ A * u * R := by
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.2 hA1) hu0) hR0.le]
    have h9 : R ≤ A * R := by nlinarith only [hA1, hR0]
    have h10 : A * u * (R / 81) ≤ A * u * R := by
      have := mul_le_mul_of_nonneg_left (show R / 81 ≤ R by linarith only [hR0]) hAu
      exact this
    nlinarith only [h1, h2, h3, h4, h5, hyy'', hy'', hcz, hx, h6, hat, ht81, hR0, h7, h8, h9, h10,
      hAu, hu0]

/-- `exmax_geom` for a window `w = (Id, z, L)` which is a child of a window `V` of scale `L + h`:
the distance of the centres is at most `3^{L+h-2}/2`. -/
theorem exmax_geom_child {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    {h : ℕ} {w V : Window d} (hw : w.rot = 1) (hVs : V.scale = w.scale + h)
    (hz : ∃ z ∈ cellIndex d 0 h, w = childWindow h V z) {ls : ℤ} {zs : Vec d}
    (hsc : V.scale + 4 ≤ ls) (hcz : ‖w.centre - zs‖ ≤ (3 : ℝ) ^ ls / 2) :
    w.carrier ⊆ cube zs (ls + jd) ∧ closure (V.nbhd (rho2 d)) ⊆ cube zs (ls + jd) ∧
      ∀ y ∈ w.nbhd (rhoC d + 3), ∀ x ∈ (cube zs (ls + jd))ᶜ,
        Real.sqrt d * (3 : ℝ) ^ ls ≤ vecNorm (y - x) := by
  obtain ⟨z, hz, hwz⟩ := hz
  have hV : V.rot = 1 := by rw [← hw, hwz]; rfl
  have hws : w.scale ≤ V.scale := by omega
  have hscale : w.scale = V.scale - h := by rw [hwz]; rfl
  have hcen : w.centre = V.centre + (3 : ℝ) ^ (V.scale - h - 2) • fun i ↦ (z i : ℝ) := by
    rw [hwz]; rfl
  have hzn : ‖fun i ↦ (z i : ℝ)‖ < (3 : ℝ) ^ (h : ℤ) / 2 := by
    have hz' : ∀ i, -(2⁻¹ * (3 : ℝ) ^ h) < z i ∧ (z i : ℝ) < 2⁻¹ * 3 ^ h := by
      simpa [cellIndex] using hz
    rw [zpow_natCast]
    refine (pi_norm_lt_iff (by positivity)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith only [(hz' i).1, (hz' i).2]
  have hvc : ‖V.centre - w.centre‖ ≤ (3 : ℝ) ^ V.scale / 18 := by
    rw [hcen, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]
    have e : (3 : ℝ) ^ V.scale = (3 : ℝ) ^ (V.scale - h - 2) * 3 ^ (h : ℤ) * 9 := by
      rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      have : (9 : ℝ) = 3 ^ (2 : ℤ) := by norm_num
      rw [this, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hzn.le (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (V.scale - h - 2))
    nlinarith only [this, zpow_pos (by norm_num : (0 : ℝ) < 3) (V.scale - h - 2),
      zpow_pos (by norm_num : (0 : ℝ) < 3) (h : ℤ)]
  refine exmax_geom hjd hw hV hws ?_ hcz hvc
  have : (3 : ℝ) ^ (V.scale + 4) ≤ (3 : ℝ) ^ ls := zpow_le_zpow_right₀ (by norm_num) hsc
  rwa [zpow_add₀ (by norm_num), mul_comm, show (3 : ℝ) ^ (4 : ℤ) = 81 by norm_num] at this

/-- `U_* ⊆ ½D`: the cube `U_*` of side `3^{l_*+j_d+4}` around a point within `R₀/2` of a centre of
norm below `1/18` lies in `(-1/4, 1/4)^d` when `R₀ 3^{j_d+4} ≤ 1/9`. -/
theorem exmax_geom_half {jd : ℕ} {ls : ℤ} {zs c : Vec d} (hc : ‖c‖ < 1 / 18)
    (hcz : ‖c - zs‖ ≤ (3 : ℝ) ^ ls / 2) (hR : (3 : ℝ) ^ ls * 3 ^ (jd + 4) ≤ 1 / 9) :
    cube zs (ls + jd + 4) ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := by
  intro y hy
  rw [mem_cube_iff_norm_sub_lt] at hy
  have hQ : (3 : ℝ) ^ (ls + jd + 4) = (3 : ℝ) ^ ls * 3 ^ (jd + 4) := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_ofNat, pow_add]
    ring
  have hR0 : 0 < (3 : ℝ) ^ ls := zpow_pos (by norm_num) _
  have h1 := norm_sub_le_norm_sub_add_norm_sub y zs 0
  have h2 := norm_sub_le_norm_sub_add_norm_sub zs c 0
  rw [norm_sub_rev zs c] at h2
  have hone : (1 : ℝ) ≤ 3 ^ (jd + 4) := one_le_pow₀ (by norm_num)
  rw [hQ] at hy
  intro i _
  have hi := norm_le_pi_norm y i
  rw [Real.norm_eq_abs] at hi
  simp only [sub_zero] at h1 h2
  rw [Set.mem_Ioo, ← abs_lt]
  nlinarith only [hi, h1, h2, hy, hc, hcz, hR, hone, hR0]

end IntermittentField
