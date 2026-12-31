module

public import IntermittentField.Second.Local.Defs

import IntermittentField.Second.Spectrum.Density
import IntermittentField.Second.Spectrum.Positive
import IntermittentField.Second.Spectrum.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import AnomalousScaling.Root.Near.Radius

/-! # Integrability of the spectrum of one shell

The entries of `𝖪̂` and the functions `f_s` are integrable, also after division by `|p|`; and
(e.second.spectrum) in the two forms used in the proof of Lemma 13.3
(`sections/10-second.tex:121-122`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

theorem soloc_vecNorm_sq (p : Vec d) : Book.Ch02.vecNorm p ^ 2 = p ⬝ᵥ p := by
  unfold Book.Ch02.vecNorm
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ sq (p i)

theorem soloc_vecNorm_pos {p : Vec d} (hp : p ≠ 0) : 0 < Book.Ch02.vecNorm p :=
  (norm_pos_iff.2 hp).trans_le (sospec_norm_le_vecNorm p)

theorem soloc_abs_le_vecNorm (p : Vec d) (i : Fin d) : |p i| ≤ Book.Ch02.vecNorm p :=
  (norm_le_pi_norm p i).trans (sospec_norm_le_vecNorm p)

theorem soloc_n_abs_le (p : Vec d) (i : Fin d) : |soloc_n p i| ≤ 1 := by
  have h0 : 0 ≤ Book.Ch02.vecNorm p := (norm_nonneg _).trans (sospec_norm_le_vecNorm p)
  rw [soloc_n, abs_div, abs_of_nonneg h0]
  exact div_le_one_of_le₀ (soloc_abs_le_vecNorm p i) h0

theorem soloc_n_measurable (i : Fin d) : Measurable fun p : Vec d ↦ soloc_n p i :=
  (measurable_pi_apply i).div Root.rootNear_continuous_vecNorm.measurable

theorem soloc_perp_abs_le (e : Fin d) (p : Vec d) (b : Fin d) : |soloc_perp e p b| ≤ 2 := by
  unfold soloc_perp
  have h1 : |(if b = e then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have h2 : |soloc_n p e * soloc_n p b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (soloc_n_abs_le p e) (soloc_n_abs_le p b) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le
  exact (abs_sub _ _).trans (by linarith)

/-- An integrable continuous function stays integrable after division by `|p|`, in `d ≥ 2`. -/
theorem soloc_div_integrable (hd : 2 ≤ d) {g : Vec d → ℝ} (hg : Continuous g)
    (hi : Integrable g) : Integrable fun p ↦ g p / Book.Ch02.vecNorm p := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    hg.continuousOn
  have h1 : IntegrableOn (fun p : Vec d ↦ (Book.Ch02.vecNorm p)⁻¹) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by simp; omega)
      (by simp; omega) (Filter.Eventually.of_forall fun p ↦ ?_)
      Root.rootNear_continuous_vecNorm.measurable.inv.aestronglyMeasurable
    rcases eq_or_ne p 0 with rfl | hp
    · simp [Book.Ch02.vecNorm]
    rw [one_mul, Real.rpow_neg_one, norm_inv, Real.norm_of_nonneg (soloc_vecNorm_pos hp).le]
    exact inv_anti₀ (norm_pos_iff.2 hp) (sospec_norm_le_vecNorm p)
  refine (hi.norm.add ((h1.integrable_indicator measurableSet_ball).const_mul C)).mono'
    (hg.measurable.div Root.rootNear_continuous_vecNorm.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have h0 : 0 ≤ Book.Ch02.vecNorm p := (norm_nonneg _).trans (sospec_norm_le_vecNorm p)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  rw [Pi.add_apply, norm_div, Real.norm_of_nonneg h0]
  by_cases hp : p ∈ ball (0 : Vec d) 1
  · rw [Set.indicator_of_mem hp, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (hC p (ball_subset_closedBall hp)) h0).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  · have h2 : 1 ≤ Book.Ch02.vecNorm p :=
      (not_lt.1 fun h ↦ hp (mem_ball_zero_iff.2 h)).trans (sospec_norm_le_vecNorm p)
    rw [Set.indicator_of_notMem hp, mul_zero, add_zero]
    exact div_le_self (norm_nonneg _) h2

variable {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

theorem soloc_Khat_continuous (hs : PointRangeDependence M) (a b l c : Fin d) :
    Continuous (sospecKhat μ₀ a b l c) :=
  continuous_iff_continuousAt.2 fun p ↦
    (sospec_Khat_analytic hlaw hs a b l c p (Set.mem_univ _)).continuousAt

theorem soloc_Khat_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (a b l c : Fin d) : Integrable (sospecKhat μ₀ a b l c) := by
  have h : ∀ p, |sospecKhat μ₀ a b l c p| ≤
      (sospecKhat μ₀ a b a b p + sospecKhat μ₀ l c l c p) / 2 := by
    intro p
    have key : ∀ σ : ℝ, 0 ≤ sospecKhat μ₀ a b a b p + 2 * σ * sospecKhat μ₀ a b l c p +
        σ ^ 2 * sospecKhat μ₀ l c l c p := by
      intro σ
      set ξ : Mat d := Matrix.single a b 1 + σ • Matrix.single l c 1 with hξ
      have hsum : ∀ g : Fin d → Fin d → ℝ, ∑ a', ∑ b', ξ a' b' * g a' b' = g a b + σ * g l c := by
        intro g
        simp only [hξ, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, add_mul,
          smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, ite_and,
          Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      have h0 := sospec_fourier_nonneg hlaw hs ξ p
      have e : ∑ a', ∑ b', ∑ l', ∑ c', ξ a' b' * ξ l' c' * sospecKhat μ₀ a' b' l' c' p =
          ∑ a', ∑ b', ξ a' b' * (sospecKhat μ₀ a' b' a b p + σ * sospecKhat μ₀ a' b' l c p) := by
        refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [← hsum fun l' c' ↦ sospecKhat μ₀ a' b' l' c' p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c' _ ↦ by ring
      rw [e, hsum fun a' b' ↦ sospecKhat μ₀ a' b' a b p + σ * sospecKhat μ₀ a' b' l c p,
        sospec_Khat_swap hlaw hR a b l c] at h0
      linarith
    have h1 := key 1
    have h2 := key (-1)
    rw [abs_le]
    constructor <;> linarith
  refine (((sospec_Khat_diag_integrable hlaw hs a b).add
    (sospec_Khat_diag_integrable hlaw hs l c)).div_const 2).mono'
    (soloc_Khat_continuous hlaw hs a b l c).aestronglyMeasurable
    (Filter.Eventually.of_forall h)

/-- `(e.second.spectrum)` at the frequency `s p`. -/
theorem soloc_structure (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d)
    {s : ℝ} (hs0 : 0 < s) {p : Vec d} (hp : p ≠ 0) (a b c : Fin d) :
    ∑ l, soloc_n p l * sospecKhat μ₀ a b l c (s • p) =
      sospecF μ₀ hd (s * Book.Ch02.vecNorm p) *
        (soloc_n p a * (if b = c then 1 else 0) - soloc_n p b * (if a = c then 1 else 0)) := by
  have hv : Book.Ch02.vecNorm (s • p) = s * Book.Ch02.vecNorm p := by
    have h1 : Book.Ch02.vecNorm (s • p) ^ 2 = (s * Book.Ch02.vecNorm p) ^ 2 := by
      rw [mul_pow, soloc_vecNorm_sq, soloc_vecNorm_sq, smul_dotProduct, dotProduct_smul, smul_smul,
        smul_eq_mul, sq]
    have h2 : ∀ q : Vec d, 0 ≤ Book.Ch02.vecNorm q := fun q ↦
      (norm_nonneg _).trans (sospec_norm_le_vecNorm q)
    exact (pow_left_inj₀ (h2 _) (mul_nonneg hs0.le (h2 p)) two_ne_zero).1 h1
  have hn : ∀ i, (s • p) i / (s * Book.Ch02.vecNorm p) = soloc_n p i := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, soloc_n, mul_div_mul_left _ _ hs0.ne']
  have h := sospec_structure hlaw hs hR hd (s • p) (smul_ne_zero hs0.ne' hp) a b c
  rw [hv] at h
  simp only [hn] at h
  exact h

/-- The contraction of (e.second.spectrum) with `n_{l'}`: the multiplier of `𝖴` and `𝖶`. -/
theorem soloc_structure_perp (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 < s) {p : Vec d} (hp : p ≠ 0) (b e : Fin d) :
    ∑ l', ∑ l, soloc_n p l' * soloc_n p l * sospecKhat μ₀ l' b l e (s • p) =
      sospecF μ₀ hd (s * Book.Ch02.vecNorm p) * soloc_perp e p b := by
  have h1 : ∑ i, soloc_n p i * soloc_n p i = 1 := by
    have h : Book.Ch02.vecNorm p ≠ 0 := (soloc_vecNorm_pos hp).ne'
    simp only [soloc_n, div_mul_div_comm, ← Finset.sum_div, ← sq (Book.Ch02.vecNorm p),
      soloc_vecNorm_sq]
    exact div_self fun h' ↦ hp (dotProduct_self_eq_zero.1 h')
  have h2 : ∀ l', ∑ l, soloc_n p l' * soloc_n p l * sospecKhat μ₀ l' b l e (s • p) =
      sospecF μ₀ hd (s * Book.Ch02.vecNorm p) * ((if b = e then 1 else 0) *
        (soloc_n p l' * soloc_n p l') -
        soloc_n p b * (soloc_n p l' * (if l' = e then 1 else 0))) := by
    intro l'
    simp only [mul_assoc (soloc_n p l'), ← Finset.mul_sum]
    rw [soloc_structure hlaw hs hR hd hs0 hp]
    ring
  simp only [h2, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [soloc_perp, mul_comm (soloc_n p e)]

theorem soloc_f_nonneg (hs : PointRangeDependence M) (hd : 2 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (p : Vec d) : 0 ≤ soloc_f μ₀ hd s p :=
  mul_nonneg (pow_nonneg hs0 _) (sospec_F_nonneg hlaw hs hd _)

theorem soloc_f_continuous (hs : PointRangeDependence M) (hd : 2 ≤ d) (s : ℝ) :
    Continuous (soloc_f μ₀ hd s) := by
  have h : Continuous (sospecF μ₀ hd) := continuous_iff_continuousAt.2 fun t ↦
    (sospec_F_analytic hlaw hs hd t (Set.mem_univ _)).continuousAt
  exact continuous_const.mul (h.comp (continuous_const.mul Root.rootNear_continuous_vecNorm))

theorem soloc_f_one_integrable (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) : Integrable (soloc_f μ₀ hd 1) := by
  refine (sospec_F_integrable hlaw hs hR hd).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [soloc_f]

end IntermittentField
