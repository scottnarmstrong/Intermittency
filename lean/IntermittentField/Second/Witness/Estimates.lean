module

public import IntermittentField.Second.Local.Defs

import IntermittentField.Second.Local.Decay
import IntermittentField.Second.Local.Dirichlet
import IntermittentField.Second.Local.Profiles
import IntermittentField.Second.Frac.Energy
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Localizing the integrals of (e.second.M) (`sections/10-second.tex:134, 138`)

Let `φ = e_i` and `g = 0` near `x`, and `s, s' ≤ r ≤ 1`. By (e.second.dirichlet) and
(e.second.decay), `∫_D φ · 𝖩_s 𝖶_{s'} e_i` differs from `∫_{ℝ^d} e_i · 𝖩^∞_s 𝖶^∞_{s'} e_i` by
`O(r^{d+1})` (`scwit_A`), and `∫_D g 𝖴_s · ∇𝖴^i_{s'} = O(r^{2d})` (`scwit_C`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- The weight `(1 + |z|/s)^{-d}` of (e.second.decay). -/
private noncomputable def scwit_w (d : ℕ) (s : ℝ) (z : Vec d) : ℝ := ((1 + ‖z‖ / s) ^ d)⁻¹

private theorem scwit_w_nonneg {s : ℝ} (hs : 0 < s) (z : Vec d) : 0 ≤ scwit_w d s z := by
  unfold scwit_w; positivity

/-- `∫ (1 + |z|/s)^{-2d} dz ≤ K s^d`. -/
private theorem scwit_w_sq (hd : 2 ≤ d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s →
    Integrable (fun z : Vec d ↦ scwit_w d s z ^ 2) ∧
      ∫ z : Vec d, scwit_w d s z ^ 2 = K * s ^ d := by
  have h1 : Integrable fun z : Vec d ↦ scwit_w d 1 z ^ 2 := by
    refine (integrable_one_add_norm (E := Vec d) (μ := volume) (r := ((2 * d : ℕ) : ℝ))
      (by rw [Module.finrank_fin_fun]; exact_mod_cast (by omega : d < 2 * d))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [scwit_w, div_one]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_comm, pow_mul, inv_pow]
  refine ⟨∫ z : Vec d, scwit_w d 1 z ^ 2, integral_nonneg fun z ↦ sq_nonneg _, fun s hs ↦ ?_⟩
  have e : (fun z : Vec d ↦ scwit_w d s z ^ 2) = fun z ↦ scwit_w d 1 (s⁻¹ • z) ^ 2 := by
    funext z
    rw [scwit_w, scwit_w, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, div_one,
      inv_mul_eq_div]
  rw [e]
  refine ⟨h1.comp_smul (inv_ne_zero hs.ne'), ?_⟩
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z : Vec d ↦ scwit_w d 1 z ^ 2) hs.le,
    Module.finrank_fin_fun, smul_eq_mul, mul_comm]

/-- Away from the origin the weight of scale `s` is `O(s^d)`, with the decay of the weight of
scale one. -/
private theorem scwit_w_tail {ϑ s : ℝ} (hϑ : 0 < ϑ) (hs : 0 < s) {z : Vec d} (hz : ϑ ≤ ‖z‖) :
    scwit_w d s z ≤ (1 + ϑ⁻¹) ^ d * s ^ d * scwit_w d 1 z := by
  have h : (1 + ‖z‖ / s)⁻¹ ≤ (1 + ϑ⁻¹) * s * (1 + ‖z‖)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ ϑ⁻¹ * ‖z‖ := by
      rw [inv_mul_eq_div]; exact (one_le_div hϑ).2 hz
    have h2 : (1 + ϑ⁻¹) * s * (1 + ‖z‖ / s) = (1 + ϑ⁻¹) * (s + ‖z‖) := by field_simp
    have h3 : 0 ≤ (1 + ϑ⁻¹) * s := mul_nonneg (by positivity) hs.le
    rw [one_mul, h2]
    nlinarith only [h1, h3, norm_nonneg z]
  have := pow_le_pow_left₀ (by positivity) h d
  simpa only [scwit_w, div_one, mul_pow, inv_pow] using this

/-- (e.second.decay) in terms of the weight. -/
private theorem scwit_decay (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (j i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ABKModel d, M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ →
      PointRangeDependence M → IsRotationInvariant M → ∀ s : ℝ, 0 < s → ∀ (z : Vec d) (a b : Fin d),
        |soloc_Jinf μ₀ hd j i s z a b| ≤ C * scwit_w d s z ∧
        |soloc_Winf μ₀ hd j i s z a b| ≤ C * scwit_w d s z ∧
        |soloc_Uinf μ₀ hd j i s z b| ≤ C * ((s + ‖z‖) * scwit_w d s z) := by
  obtain ⟨C, hC0, hC⟩ := soloc_decay μ₀ hd j i
  refine ⟨C, hC0, fun M h1 h2 h3 s hs z a b ↦ ?_⟩
  obtain ⟨hJ, hW, hU⟩ := hC M h1 h2 h3 s hs z a b
  have hb : 0 < 1 + ‖z‖ / s := by positivity
  have e : (1 + ‖z‖ / s) ^ (-(d : ℝ)) = scwit_w d s z := by
    rw [Real.rpow_neg hb.le, Real.rpow_natCast, scwit_w]
  refine ⟨e ▸ hJ, e ▸ hW, hU.trans_eq ?_⟩
  rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_one, e, mul_assoc, ← mul_assoc s,
    mul_add, mul_one, mul_div_cancel₀ _ hs.ne']

private theorem scwit_le_add_sq {r : ℝ} (hr : 0 < r) (t : ℝ) : |t| ≤ r + t ^ 2 / r := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hr, ← sq_abs t]
  nlinarith only [sq_nonneg (|t| - r), sq_nonneg r, sq_nonneg (|t|)]

private theorem scwit_mul_le_add_sq {r : ℝ} (hr : 0 < r) (u t : ℝ) :
    |u * t| ≤ r * u ^ 2 + t ^ 2 / r := by
  have h : r * u ^ 2 + t ^ 2 / r - |u * t| =
      ((r * |u| - |t|) ^ 2 + r * |u| * |t| + 0) / r := by
    rw [abs_mul, ← sq_abs u, ← sq_abs t]; field_simp; ring
  exact sub_nonneg.1 (h ▸ by positivity)

/-- The replacement of `φ` by `e_i`, of `𝖩_s`, `𝖶_{s'}` by the profiles of the whole space, and of
`D` by `ℝ^d`, in the first integral of (e.second.M). -/
theorem scwit_A [NeZero d] (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (j i : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) {ϑ Φ : ℝ} (hϑ : 0 < ϑ) {φ : Vec d → Vec d} (hφ : Continuous φ)
    (hΦ : ∀ y a, |φ y a| ≤ Φ) (hφ1 : ∀ y, ‖y - x‖ < ϑ → φ y = Pi.single i 1)
    (hball : ∀ y, ‖y - x‖ < ϑ → y ∈ cube (0 : Vec d) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ABKModel d, M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ →
      PointRangeDependence M → IsRotationInvariant M → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ s s' : ℝ, 0 < s → s ≤ r → 0 < s' → s' ≤ r →
        IntegrableOn (fun y ↦ φ y ⬝ᵥ ((soloc_J μ₀ j i s x y * soloc_W μ₀ j i s' x y) *ᵥ
          Pi.single i 1)) (cube (0 : Vec d) 0) ∧
        |(∫ y in cube (0 : Vec d) 0, φ y ⬝ᵥ ((soloc_J μ₀ j i s x y * soloc_W μ₀ j i s' x y) *ᵥ
            Pi.single i 1)) -
          ∫ z : Vec d, ∑ b, soloc_Jinf μ₀ hd j i s z i b * soloc_Winf μ₀ hd j i s' z b i| ≤
          C * r ^ (d + 1) := by
  obtain ⟨C₁, hC₁, hdec⟩ := scwit_decay μ₀ hd j i
  obtain ⟨C₂, hC₂, hdir⟩ := soloc_dirichlet μ₀ hd j i hx
  obtain ⟨K, hK, hw⟩ := scwit_w_sq hd
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans (hΦ x i)
  set A : ℝ := (1 + ϑ⁻¹) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  set B₁ : ℝ := Φ * C₂ * (C₁ + C₁ * K + 1 + C₂ ^ 2) + Φ * (C₁ ^ 2 * K + C₂ ^ 2) +
    (Φ + 1) * C₁ ^ 2 * A ^ 2 * K with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  refine ⟨d * d * B₁ + d * C₁ ^ 2 * A ^ 2 * K, by positivity,
    fun M hlaw hs hR r hr hr1 s s' hs0 hsr hs0' hsr' ↦ ?_⟩
  set D : Set (Vec d) := cube (0 : Vec d) 0 with hD
  have hDm : MeasurableSet D := by rw [hD, sofrac_cube_eq]; exact (isOpen_set_pi finite_univ
    fun _ _ ↦ isOpen_Ioo).measurableSet
  have hvol : volume D = 1 := sofrac_volume_cube
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
  obtain ⟨hJd, -, -⟩ := hdir M hlaw hs hR s hs0
  obtain ⟨-, hint, hle⟩ := hdir M hlaw hs hR s' hs0'
  set J := soloc_J μ₀ j i s x with hJ
  set W := soloc_W μ₀ j i s' x with hW
  set Jw := soloc_Jinf μ₀ hd j i s with hJw
  set Ww := soloc_Winf μ₀ hd j i s' with hWw
  set Δ : Vec d → ℝ := fun y ↦ ∑ b, ((soloc_U μ₀ j i s' x y b - soloc_Uinf μ₀ hd j i s' (y - x) b) ^ 2 +
    ∑ a, (W y a b - Ww (y - x) a b) ^ 2) with hΔ
  have hΔW : ∀ y b, (W y b i - Ww (y - x) b i) ^ 2 ≤ Δ y := fun y b ↦ by
    refine le_trans ?_ (Finset.single_le_sum (fun b _ ↦ add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)) (Finset.mem_univ i))
    exact (Finset.single_le_sum (f := fun a ↦ (W y a i - Ww (y - x) a i) ^ 2)
      (fun a _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hsd : s ^ d ≤ r ^ d := pow_le_pow_left₀ hs0.le hsr d
  have hsd' : s' ^ d ≤ r ^ d := pow_le_pow_left₀ hs0'.le hsr' d
  have hJwb : ∀ z a b, |Jw z a b| ≤ C₁ * scwit_w d s z := fun z a b ↦
    (hdec M hlaw hs hR s hs0 z a b).1
  have hWwb : ∀ z a b, |Ww z a b| ≤ C₁ * scwit_w d s' z := fun z a b ↦
    (hdec M hlaw hs hR s' hs0' z a b).2.1
  -- the weight of scale `≤ r` away from `x`
  have htail : ∀ t : ℝ, 0 < t → t ≤ r → ∀ z : Vec d, ϑ ≤ ‖z‖ →
      scwit_w d t z ≤ A * r ^ d * scwit_w d 1 z := fun t ht htr z hz ↦
    (scwit_w_tail hϑ ht hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le htr d) hA0) (scwit_w_nonneg one_pos z))
  set G : Vec d → ℝ := fun z ↦ ∑ b, Jw z i b * Ww z b i with hG
  have hfar : ∀ z : Vec d, ϑ ≤ ‖z‖ → ∀ a b b' a' : Fin d,
      |Jw z a b * Ww z b' a'| ≤ C₁ ^ 2 * A ^ 2 * r ^ (2 * d) * scwit_w d 1 z ^ 2 := by
    intro z hz a b b' a'
    rw [abs_mul]
    have h1 := (hJwb z a b).trans (mul_le_mul_of_nonneg_left (htail s hs0 hsr z hz) hC₁)
    have h2 := (hWwb z b' a').trans (mul_le_mul_of_nonneg_left (htail s' hs0' hsr' z hz) hC₁)
    refine (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans_eq ?_
    rw [two_mul, pow_add]; ring
  have hwx : ∀ t : ℝ, 0 < t → Integrable (fun y : Vec d ↦ scwit_w d t (y - x) ^ 2) ∧
      ∫ y in D, scwit_w d t (y - x) ^ 2 ≤ K * t ^ d := fun t ht ↦ by
    have h1 := (hw t ht).1.comp_sub_right x
    refine ⟨h1, (setIntegral_le_integral h1 (Filter.Eventually.of_forall fun _ ↦
      sq_nonneg _)).trans_eq ?_⟩
    rw [integral_sub_right_eq_self (fun z ↦ scwit_w d t z ^ 2) x]
    exact (hw t ht).2
  -- integrability
  have hJm : ∀ a b, Measurable fun y ↦ J y a b := fun a b ↦
    (continuous_iff_continuousAt.2 fun y ↦
      (soloc_J_hasFDerivAt hlaw j i hs0 hx a b y).1.continuousAt).measurable
  have hWm : ∀ a b, Measurable fun y ↦ W y a b := fun a b ↦
    measurable_fderiv_apply_const ℝ (fun z ↦ soloc_U μ₀ j i s' x z b) (Pi.single a 1)
  have hwle : ∀ t : ℝ, 0 < t → ∀ z : Vec d, scwit_w d t z ≤ 1 := fun t ht z ↦
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hJb : ∀ y a b, |J y a b| ≤ C₁ + C₂ * s ^ d := fun y a b ↦ by
    have h1 := (hJwb (y - x) a b).trans (mul_le_of_le_one_right hC₁ (hwle s hs0 _))
    have h2 := abs_sub_abs_le_abs_sub (J y a b) (Jw (y - x) a b)
    linarith [hJd y a b]
  have hWi : ∀ a b, IntegrableOn (fun y ↦ W y a b) D := fun a b ↦ by
    have hmeas := (hWm a b).aestronglyMeasurable (μ := volume.restrict D)
    refine ((integrable_const (C₁ + 1)).add (hint.add (integrable_const 0))).mono' hmeas
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have h1 := (hWwb (y - x) a b).trans (mul_le_of_le_one_right hC₁ (hwle s' hs0' _))
    have h2 := abs_sub_abs_le_abs_sub (W y a b) (Ww (y - x) a b)
    have h3 := scwit_le_add_sq one_pos (W y a b - Ww (y - x) a b)
    have h4 : (W y a b - Ww (y - x) a b) ^ 2 ≤ Δ y := by
      refine le_trans ?_ (Finset.single_le_sum (fun b _ ↦ add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)) (Finset.mem_univ b))
      exact (Finset.single_le_sum (f := fun a ↦ (W y a b - Ww (y - x) a b) ^ 2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [div_one] at h3
    simp only [Pi.add_apply, add_zero, Real.norm_eq_abs]
    change |W y a b| ≤ C₁ + 1 + Δ y
    linarith
  have hexp : ∀ y, φ y ⬝ᵥ ((J y * W y) *ᵥ Pi.single i 1) =
      ∑ a, ∑ b, φ y a * (J y a b * W y b i) := fun y ↦ by
    simp only [mulVec_single_one, dotProduct, col_apply, mul_apply, Finset.mul_sum]
  have hFi : IntegrableOn (fun y ↦ φ y ⬝ᵥ ((J y * W y) *ᵥ Pi.single i 1)) D := by
    simp only [hexp]
    refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
    refine ((hWi b i).bdd_mul (c := C₁ + C₂ * s ^ d) (hJm a b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hJb y a b)).bdd_mul (c := Φ)
      ((continuous_apply a).comp hφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ hΦ y a)
  have hGm : Continuous G := continuous_finsetSum _ fun b _ ↦
    ((soloc_inf_continuous hlaw hs hR hd j i hs0 i b).1).mul
      ((soloc_inf_continuous hlaw hs hR hd j i hs0' b i).2.1)
  have hGi : Integrable G := by
    refine (((hw s hs0).1.add (hw s' hs0').1).const_mul (d * C₁ ^ 2)).mono'
      hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ show
      ‖Jw z i b * Ww z b i‖ ≤ C₁ ^ 2 * (scwit_w d s z ^ 2 + scwit_w d s' z ^ 2) from ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul (hJwb z i b) (hWwb z b i) (abs_nonneg _)
        (mul_nonneg hC₁ (scwit_w_nonneg hs0 z))).trans ?_
      have h1 := two_mul_le_add_sq (scwit_w d s z) (scwit_w d s' z)
      have h2 := mul_nonneg (scwit_w_nonneg hs0 z) (scwit_w_nonneg hs0' z)
      rw [show C₁ * scwit_w d s z * (C₁ * scwit_w d s' z) =
        C₁ ^ 2 * (scwit_w d s z * scwit_w d s' z) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.add_apply,
        mul_assoc]
  have hGx := hGi.comp_sub_right x
  refine ⟨hFi, ?_⟩
  -- the bound in `D`
  set Bd : Vec d → ℝ := fun y ↦
    Φ * C₂ * r ^ d * (C₁ * r + C₁ / r * scwit_w d s' (y - x) ^ 2 + r + Δ y / r) +
      Φ * (r * C₁ ^ 2 * scwit_w d s (y - x) ^ 2 + Δ y / r) +
      (Φ + 1) * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) * scwit_w d 1 (y - x) ^ 2 with hBd
  have hpt : ∀ y, ‖φ y ⬝ᵥ ((J y * W y) *ᵥ Pi.single i 1) - G (y - x)‖ ≤ d * d * Bd y := by
    intro y
    have hGsum : G (y - x) =
        ∑ a, ∑ b, (Pi.single i 1 : Vec d) a * (Jw (y - x) a b * Ww (y - x) b i) := by
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha]) (by simp)]
      simp [hG]
    rw [hexp, hGsum, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun b _ ↦ show _ ≤ Bd y from ?_)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    set z := y - x with hz
    have e : φ y a * (J y a b * W y b i) -
          (Pi.single i 1 : Vec d) a * (Jw z a b * Ww z b i) =
        φ y a * ((J y a b - Jw z a b) * W y b i) +
          φ y a * (Jw z a b * (W y b i - Ww z b i)) +
          (φ y a - (Pi.single i 1 : Vec d) a) * (Jw z a b * Ww z b i) := by ring
    rw [Real.norm_eq_abs, e]
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · have h1 : |J y a b - Jw z a b| ≤ C₂ * r ^ d :=
        (hJd y a b).trans (mul_le_mul_of_nonneg_left hsd hC₂)
      have h2 : |W y b i| ≤ C₁ * r + C₁ / r * scwit_w d s' z ^ 2 + r + Δ y / r := by
        have h3 := abs_sub_abs_le_abs_sub (W y b i) (Ww z b i)
        have h4 := scwit_le_add_sq hr (W y b i - Ww z b i)
        have h5 := (le_abs_self _).trans (scwit_le_add_sq hr (scwit_w d s' z))
        have h6 : |Ww z b i| ≤ C₁ * r + C₁ / r * scwit_w d s' z ^ 2 :=
          (hWwb z b i).trans ((mul_le_mul_of_nonneg_left h5 hC₁).trans_eq (by ring))
        have h7 := div_le_div_of_nonneg_right (hΔW y b) hr.le
        linarith
      rw [abs_mul, abs_mul]
      refine (mul_le_mul (hΦ y a) (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
        (by positivity) hΦ0).trans_eq (by ring)
    · rw [abs_mul]
      refine mul_le_mul (hΦ y a) ?_ (abs_nonneg _) hΦ0
      refine (scwit_mul_le_add_sq hr _ _).trans (add_le_add ?_
        (div_le_div_of_nonneg_right (hΔW y b) hr.le))
      rw [mul_assoc, ← mul_pow, ← sq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hJwb z a b) 2) hr.le
    · rcases lt_or_ge ‖z‖ ϑ with h | h
      · rw [hφ1 y h, sub_self, zero_mul, abs_zero]
        positivity
      rw [abs_mul]
      have h1 : |φ y a - (Pi.single i 1 : Vec d) a| ≤ Φ + 1 := by
        refine (abs_sub _ _).trans (add_le_add (hΦ y a) ?_)
        rw [Pi.single_apply]; split_ifs <;> simp
      exact (mul_le_mul h1 (hfar z h a b b i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  -- integrate
  have hI1 : Integrable (fun _ : Vec d ↦ C₁ * r) (volume.restrict D) := integrable_const _
  have hI2 : IntegrableOn (fun y ↦ C₁ / r * scwit_w d s' (y - x) ^ 2) D :=
    ((hwx s' hs0').1.const_mul _).integrableOn
  have hI3 : Integrable (fun _ : Vec d ↦ r) (volume.restrict D) := integrable_const _
  have hI4 : IntegrableOn (fun y ↦ Δ y / r) D := hint.div_const _
  have hI5 : IntegrableOn (fun y ↦ r * C₁ ^ 2 * scwit_w d s (y - x) ^ 2) D :=
    ((hwx s hs0).1.const_mul _).integrableOn
  have hI6 : IntegrableOn (fun y ↦ (Φ + 1) * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) *
      scwit_w d 1 (y - x) ^ 2) D := ((hwx 1 one_pos).1.const_mul _).integrableOn
  have hI12 : IntegrableOn (fun y ↦ C₁ * r + C₁ / r * scwit_w d s' (y - x) ^ 2) D := hI1.add hI2
  have hI123 : IntegrableOn (fun y ↦ C₁ * r + C₁ / r * scwit_w d s' (y - x) ^ 2 + r) D :=
    hI12.add hI3
  have hI1234 : IntegrableOn (fun y ↦ Φ * C₂ * r ^ d *
      (C₁ * r + C₁ / r * scwit_w d s' (y - x) ^ 2 + r + Δ y / r)) D :=
    (hI123.add hI4).const_mul _
  have hI54 : IntegrableOn (fun y ↦ Φ * (r * C₁ ^ 2 * scwit_w d s (y - x) ^ 2 + Δ y / r)) D :=
    (hI5.add hI4).const_mul _
  have hIa : IntegrableOn (fun y ↦ Φ * C₂ * r ^ d *
      (C₁ * r + C₁ / r * scwit_w d s' (y - x) ^ 2 + r + Δ y / r) +
        Φ * (r * C₁ ^ 2 * scwit_w d s (y - x) ^ 2 + Δ y / r)) D := hI1234.add hI54
  have hBdi : IntegrableOn Bd D := hIa.add hI6
  have h1D : ∀ c : ℝ, ∫ _ in D, c = c := fun c ↦ by
    rw [setIntegral_const, measureReal_def, hvol, ENNReal.toReal_one, one_smul]
  have hpow1 : r ^ d / r ≤ r := by
    rw [div_le_iff₀ hr, ← sq]; exact pow_le_pow_of_le_one hr.le hr1 hd
  have hpow2 : r ^ (2 * d) / r ≤ r := by
    rw [div_le_iff₀ hr, ← sq]; exact pow_le_pow_of_le_one hr.le hr1 (by omega)
  have hΔr : (∫ y in D, Δ y) / r ≤ C₂ ^ 2 * (r ^ (2 * d) / r) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right (hle.trans ?_) hr.le
    rw [mul_pow, two_mul, pow_add, sq (s' ^ d)]
    gcongr
  have hQ' : (∫ y in D, scwit_w d s' (y - x) ^ 2) ≤ K * r ^ d :=
    (hwx s' hs0').2.trans (mul_le_mul_of_nonneg_left hsd' hK)
  have hQ : (∫ y in D, scwit_w d s (y - x) ^ 2) ≤ K * r ^ d :=
    (hwx s hs0).2.trans (mul_le_mul_of_nonneg_left hsd hK)
  have hQ1 : (∫ y in D, scwit_w d 1 (y - x) ^ 2) ≤ K := by
    simpa using (hwx 1 one_pos).2
  have hBdle : ∫ y in D, Bd y ≤ B₁ * r ^ (d + 1) := by
    have e : ∫ y in D, Bd y =
        Φ * C₂ * r ^ d * (C₁ * r + C₁ / r * (∫ y in D, scwit_w d s' (y - x) ^ 2) + r +
          (∫ y in D, Δ y) / r) +
        Φ * (r * C₁ ^ 2 * (∫ y in D, scwit_w d s (y - x) ^ 2) + (∫ y in D, Δ y) / r) +
        (Φ + 1) * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) * ∫ y in D, scwit_w d 1 (y - x) ^ 2 := by
      simp only [hBd]
      rw [integral_add hIa hI6, integral_add hI1234 hI54]
      simp only [integral_const_mul]
      rw [integral_add hI123 hI4, integral_add hI12 hI3, integral_add hI1 hI2,
        integral_add hI5 hI4]
      simp only [integral_const_mul, integral_div, h1D]
    have t1 : C₁ / r * (∫ y in D, scwit_w d s' (y - x) ^ 2) ≤ C₁ * K * r := by
      refine (mul_le_mul_of_nonneg_left hQ' (div_nonneg hC₁ hr.le)).trans ?_
      rw [show C₁ / r * (K * r ^ d) = C₁ * K * (r ^ d / r) by ring]
      exact mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hC₁ hK)
    have t2 : r * C₁ ^ 2 * (∫ y in D, scwit_w d s (y - x) ^ 2) ≤ C₁ ^ 2 * K * (r ^ d * r) :=
      (mul_le_mul_of_nonneg_left hQ (by positivity)).trans_eq (by ring)
    have t3 : r ^ (2 * d) ≤ r ^ (d + 1) := pow_le_pow_of_le_one hr.le hr1 (by omega)
    have t4 : (∫ y in D, Δ y) / r ≤ C₂ ^ 2 * (r ^ d * r) := by
      refine hΔr.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      rw [div_le_iff₀ hr, mul_assoc, ← sq, ← pow_add]
      exact pow_le_pow_of_le_one hr.le hr1 (by omega)
    have t5 : (∫ y in D, Δ y) / r ≤ C₂ ^ 2 * r :=
      hΔr.trans (mul_le_mul_of_nonneg_left hpow2 (sq_nonneg _))
    rw [e, hB₁, pow_succ]
    have a1 : Φ * C₂ * r ^ d * (C₁ * r + C₁ / r * (∫ y in D, scwit_w d s' (y - x) ^ 2) + r +
        (∫ y in D, Δ y) / r) ≤ Φ * C₂ * (C₁ + C₁ * K + 1 + C₂ ^ 2) * (r ^ d * r) := by
      refine (mul_le_mul_of_nonneg_left (show _ ≤ (C₁ + C₁ * K + 1 + C₂ ^ 2) * r by
        linarith only [t1, t5]) (by positivity)).trans_eq (by ring)
    have a2 : Φ * (r * C₁ ^ 2 * (∫ y in D, scwit_w d s (y - x) ^ 2) + (∫ y in D, Δ y) / r) ≤
        Φ * (C₁ ^ 2 * K + C₂ ^ 2) * (r ^ d * r) :=
      (mul_le_mul_of_nonneg_left (add_le_add t2 t4) hΦ0).trans_eq (by ring)
    have a3 : (Φ + 1) * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) * (∫ y in D, scwit_w d 1 (y - x) ^ 2) ≤
        (Φ + 1) * C₁ ^ 2 * A ^ 2 * K * (r ^ d * r) := by
      rw [← pow_succ]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left t3 (by positivity)) hQ1
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq (by ring)
    exact (add_le_add (add_le_add a1 a2) a3).trans_eq (by ring)
  -- the part of `ℝ^d` outside `D`
  have hout : |∫ y in Dᶜ, G (y - x)| ≤ d * C₁ ^ 2 * A ^ 2 * K * r ^ (d + 1) := by
    set c : ℝ := d * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) with hc
    have h1 : ‖∫ y in Dᶜ, G (y - x)‖ ≤ ∫ y in Dᶜ, c * scwit_w d 1 (y - x) ^ 2 := by
      refine norm_integral_le_of_norm_le ((hwx 1 one_pos).1.const_mul c).integrableOn
        ((ae_restrict_iff' hDm.compl).2 (Filter.Eventually.of_forall fun y hy ↦ ?_))
      have hz : ϑ ≤ ‖y - x‖ := not_lt.1 fun h ↦ hy (hball y h)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ hfar _ hz i b b i).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      ring
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ y in Dᶜ, scwit_w d 1 (y - x) ^ 2 ≤ K := by
      refine (setIntegral_le_integral (hwx 1 one_pos).1 (Filter.Eventually.of_forall fun _ ↦
        sq_nonneg _)).trans_eq ?_
      rw [integral_sub_right_eq_self (fun z ↦ scwit_w d 1 z ^ 2) x, (hw 1 one_pos).2, one_pow,
        mul_one]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [show d * C₁ ^ 2 * A ^ 2 * K * r ^ (d + 1) = d * C₁ ^ 2 * A ^ 2 * r ^ (d + 1) * K by ring,
      hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr1 (by omega)) (by positivity)) hK
  have hsplit : (∫ y in D, φ y ⬝ᵥ ((J y * W y) *ᵥ Pi.single i 1)) - ∫ z, G z =
      (∫ y in D, (φ y ⬝ᵥ ((J y * W y) *ᵥ Pi.single i 1) - G (y - x))) -
        ∫ y in Dᶜ, G (y - x) := by
    rw [integral_sub hFi hGx.integrableOn, ← integral_sub_right_eq_self G x,
      ← integral_add_compl hDm hGx]
    ring
  have hin : |∫ y in D, (φ y ⬝ᵥ ((J y * W y) *ᵥ Pi.single i 1) - G (y - x))| ≤
      d * d * B₁ * r ^ (d + 1) := by
    refine (norm_integral_le_of_norm_le (hBdi.const_mul (d * d))
      (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, mul_assoc (d * d : ℝ) B₁]
    exact mul_le_mul_of_nonneg_left hBdle (by positivity)
  rw [hsplit, add_mul]
  exact (abs_sub _ _).trans (add_le_add hin hout)

/-- The second integral of (e.second.M): `g = 0` near `x`, and away from `x` both `𝖴_s` and
`∇𝖴_{s'}` are `O(r^d)` in `L²(D)`. -/
theorem scwit_C [NeZero d] (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (j i : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) {ϑ Λ : ℝ} (hϑ : 0 < ϑ) {g : Vec d → ℝ}
    (hΛ : ∀ y, |g y| ≤ Λ) (hg : ∀ y, ‖y - x‖ < ϑ → g y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ABKModel d, M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀ →
      PointRangeDependence M → IsRotationInvariant M → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ s s' : ℝ, 0 < s → s ≤ r → 0 < s' → s' ≤ r →
        |∫ y in cube (0 : Vec d) 0, g y *
            (soloc_U μ₀ j i s x y ⬝ᵥ (soloc_W μ₀ j i s' x y *ᵥ Pi.single i 1))| ≤
          C * r ^ (2 * d) := by
  obtain ⟨C₁, hC₁, hdec⟩ := scwit_decay μ₀ hd j i
  obtain ⟨C₂, hC₂, hdir⟩ := soloc_dirichlet μ₀ hd j i hx
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ x)
  set A : ℝ := (1 + ϑ⁻¹) ^ d with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨d * Λ * (2 * C₁ ^ 2 * A ^ 2 + 2 * C₂ ^ 2), by positivity,
    fun M hlaw hs hR r hr hr1 s s' hs0 hsr hs0' hsr' ↦ ?_⟩
  have hvol : volume (cube (0 : Vec d) 0) = 1 := sofrac_volume_cube
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
  set Δ : ℝ → Vec d → ℝ := fun t y ↦
    ∑ b, ((soloc_U μ₀ j i t x y b - soloc_Uinf μ₀ hd j i t (y - x) b) ^ 2 +
      ∑ a, (soloc_W μ₀ j i t x y a b - soloc_Winf μ₀ hd j i t (y - x) a b) ^ 2) with hΔ
  have hΔ' : ∀ t : ℝ, 0 < t → t ≤ r → IntegrableOn (Δ t) (cube (0 : Vec d) 0) ∧
      ∫ y in cube (0 : Vec d) 0, Δ t y ≤ C₂ ^ 2 * r ^ (2 * d) := fun t ht htr ↦ by
    obtain ⟨-, h1, h2⟩ := hdir M hlaw hs hR t ht
    refine ⟨h1, h2.trans ?_⟩
    rw [mul_pow, two_mul, pow_add, sq (t ^ d)]
    gcongr
  have hterm : ∀ (t : ℝ) (y : Vec d) (b : Fin d),
      (soloc_U μ₀ j i t x y b - soloc_Uinf μ₀ hd j i t (y - x) b) ^ 2 ≤ Δ t y ∧
      (soloc_W μ₀ j i t x y b i - soloc_Winf μ₀ hd j i t (y - x) b i) ^ 2 ≤ Δ t y := by
    intro t y b
    have h0 : ∀ c ∈ Finset.univ,
        0 ≤ (soloc_U μ₀ j i t x y c - soloc_Uinf μ₀ hd j i t (y - x) c) ^ 2 +
          ∑ a, (soloc_W μ₀ j i t x y a c - soloc_Winf μ₀ hd j i t (y - x) a c) ^ 2 :=
      fun c _ ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
    constructor
    · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)).trans
        (Finset.single_le_sum h0 (Finset.mem_univ b))
    · refine le_trans ?_ (Finset.single_le_sum h0 (Finset.mem_univ i))
      exact (Finset.single_le_sum
        (f := fun a ↦ (soloc_W μ₀ j i t x y a i - soloc_Winf μ₀ hd j i t (y - x) a i) ^ 2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans (le_add_of_nonneg_left (sq_nonneg _))
  have htail : ∀ t : ℝ, 0 < t → t ≤ r → ∀ z : Vec d, ϑ ≤ ‖z‖ →
      scwit_w d t z ≤ A * r ^ d * scwit_w d 1 z := fun t ht htr z hz ↦
    (scwit_w_tail hϑ ht hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.le htr d) hA0) (scwit_w_nonneg one_pos z))
  have hw1 : ∀ z : Vec d, scwit_w d 1 z ≤ 1 ∧ (1 + ‖z‖) * scwit_w d 1 z ≤ 1 := fun z ↦ by
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine ⟨?_, ?_⟩ <;> simp only [scwit_w, div_one]
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    · rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (le_self_pow₀ h1 (by omega))
  set Bd : Vec d → ℝ := fun y ↦
    d * Λ * (2 * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) + Δ s y + Δ s' y) with hBd
  have hpt : ∀ y, ‖g y * (soloc_U μ₀ j i s x y ⬝ᵥ (soloc_W μ₀ j i s' x y *ᵥ Pi.single i 1))‖ ≤
      Bd y := by
    intro y
    have hΔ0 : ∀ t, 0 ≤ Δ t y := fun t ↦ Finset.sum_nonneg fun b _ ↦
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)
    have hB0 : 0 ≤ Bd y := by
      have := hΔ0 s; have := hΔ0 s'; simp only [hBd]; positivity
    rcases lt_or_ge ‖y - x‖ ϑ with h | h
    · rw [hg y h, zero_mul, norm_zero]; exact hB0
    set z := y - x with hz
    have hU : ∀ b, |soloc_U μ₀ j i s x y b| ≤
        C₁ * A * r ^ d + |soloc_U μ₀ j i s x y b - soloc_Uinf μ₀ hd j i s z b| := by
      intro b
      have h1 := (hdec M hlaw hs hR s hs0 z b b).2.2
      have h2 : (s + ‖z‖) * scwit_w d s z ≤ A * r ^ d := by
        refine (mul_le_mul_of_nonneg_left (htail s hs0 hsr z h)
          (add_nonneg hs0.le (norm_nonneg _))).trans ?_
        have h3 : (s + ‖z‖) * scwit_w d 1 z ≤ 1 :=
          (mul_le_mul_of_nonneg_right (add_le_add (hsr.trans hr1) le_rfl)
            (scwit_w_nonneg one_pos z)).trans (hw1 z).2
        rw [mul_left_comm]
        exact mul_le_of_le_one_right (mul_nonneg hA0 (pow_nonneg hr.le _)) h3
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hC₁)
      have h5 := abs_sub_abs_le_abs_sub (soloc_U μ₀ j i s x y b) (soloc_Uinf μ₀ hd j i s z b)
      rw [mul_assoc]
      linarith
    have hW : ∀ b, |soloc_W μ₀ j i s' x y b i| ≤
        C₁ * A * r ^ d + |soloc_W μ₀ j i s' x y b i - soloc_Winf μ₀ hd j i s' z b i| := by
      intro b
      have h1 := (hdec M hlaw hs hR s' hs0' z b i).2.1
      have h2 : scwit_w d s' z ≤ A * r ^ d :=
        (htail s' hs0' hsr' z h).trans (mul_le_of_le_one_right
          (mul_nonneg hA0 (pow_nonneg hr.le _)) (hw1 z).1)
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hC₁)
      have h5 := abs_sub_abs_le_abs_sub (soloc_W μ₀ j i s' x y b i) (soloc_Winf μ₀ hd j i s' z b i)
      rw [mul_assoc]
      linarith
    have hprod : ∀ b, |soloc_U μ₀ j i s x y b * soloc_W μ₀ j i s' x y b i| ≤
        2 * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) + Δ s y + Δ s' y := by
      intro b
      have h1 := (hterm s y b).1
      have h2 := (hterm s' y b).2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (hU b) 2
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (hW b) 2
      rw [sq_abs] at h3 h4
      rw [← hz] at h1 h2
      have e : (C₁ * A * r ^ d) ^ 2 = C₁ ^ 2 * A ^ 2 * r ^ (2 * d) := by
        rw [two_mul d, pow_add]; ring
      have h5 := add_sq_le (a := C₁ * A * r ^ d)
        (b := |soloc_U μ₀ j i s x y b - soloc_Uinf μ₀ hd j i s z b|)
      have h6 := add_sq_le (a := C₁ * A * r ^ d)
        (b := |soloc_W μ₀ j i s' x y b i - soloc_Winf μ₀ hd j i s' z b i|)
      rw [sq_abs, e] at h5 h6
      have h7 := two_mul_le_add_sq (|soloc_U μ₀ j i s x y b|) (|soloc_W μ₀ j i s' x y b i|)
      rw [sq_abs, sq_abs] at h7
      rw [abs_mul]
      linarith
    have e : soloc_U μ₀ j i s x y ⬝ᵥ (soloc_W μ₀ j i s' x y *ᵥ Pi.single i 1) =
        ∑ b, soloc_U μ₀ j i s x y b * soloc_W μ₀ j i s' x y b i := by
      simp only [mulVec_single_one, dotProduct, col_apply]
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hBd]
    refine (mul_le_mul (hΛ y) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ ↦ hprod b)) (abs_nonneg _) hΛ0).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hI : IntegrableOn (fun y ↦ 2 * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) + Δ s y)
      (cube (0 : Vec d) 0) := (integrable_const _).add (hΔ' s hs0 hsr).1
  have hI' : IntegrableOn (fun y ↦ 2 * C₁ ^ 2 * A ^ 2 * r ^ (2 * d) + Δ s y + Δ s' y)
      (cube (0 : Vec d) 0) := hI.add (hΔ' s' hs0' hsr').1
  refine (norm_integral_le_of_norm_le (hI'.const_mul (d * Λ))
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, integral_add hI (hΔ' s' hs0' hsr').1,
    integral_add (integrable_const _) (hΔ' s hs0 hsr).1, setIntegral_const, measureReal_def, hvol,
    ENNReal.toReal_one, one_smul, mul_assoc (d * Λ : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := (hΔ' s hs0 hsr).2
  have h2 := (hΔ' s' hs0' hsr').2
  linarith

end IntermittentField
