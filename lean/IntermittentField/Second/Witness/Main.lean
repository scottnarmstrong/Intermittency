module

public import IntermittentField.Second.Local.Defs
public import IntermittentField.Second.Spectrum.Constant

import IntermittentField.Second.Local.Spectral
import IntermittentField.Second.Local.Whole
import IntermittentField.Second.Spectrum.Density
import IntermittentField.Second.Sphere.Mean
import IntermittentField.Second.Sphere.Polar
import IntermittentField.Second.Witness.Plancherel

/-! # The main term of (e.second.M) (`sections/10-second.tex:134-138`)

By (e.second.fourier) and Plancherel's identity,
`∫ e_i · 𝖩^∞_s 𝖶^∞_{s'} e_i = (2π)^{-d} ∫ n_j² (1 - n_i²)² f_s f_{s'}`, the mean of `n_j² (1 - n_i²)²`
over the sphere is `(d+1)(d+3)/(d(d+2)(d+4))`, and for `{s, s'} = {r, r/3}` the substitution
`u = rp` turns `(2π)^{-d} ∫ f_s f_{s'}` into `3^{-d} r^d I₀₁`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- The Fourier integral of the main term. -/
private theorem scwit_plancherel_profiles (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) (j i : Fin d) {s s' : ℝ} (hs0 : 0 < s) (hs0' : 0 < s') :
    ∫ z : Vec d, ∑ b, soloc_Jinf μ₀ hd j i s z i b * soloc_Winf μ₀ hd j i s' z b i =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ p : Vec d, (soloc_n p j ^ 2 * (1 - soloc_n p i ^ 2) ^ 2) *
        (soloc_f μ₀ hd s p * soloc_f μ₀ hd s' p) := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨C, hC⟩ := sospec_F_bounded hlaw hs hd
  have hfC : ∀ t : ℝ, 0 < t → ∀ p : Vec d, soloc_f μ₀ hd t p ≤ t ^ d * C := fun t ht p ↦
    mul_le_mul_of_nonneg_left (hC _) (pow_nonneg ht.le _)
  have hL2 : ∀ {t : ℝ}, 0 < t → ∀ {g : Vec d → ℝ}, Integrable g →
      (∀ p, |g p| ≤ 2 * soloc_f μ₀ hd t p) → MemLp g 2 := by
    intro t ht g hg hgb
    refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 ?_
    simp only [sq]
    refine hg.bdd_mul (c := 2 * (t ^ d * C)) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    exact (hgb p).trans (mul_le_mul_of_nonneg_left (hfC t ht p) zero_le_two)
  have hv : ∀ p : Vec d, Book.Ch02.vecNorm (-p) = Book.Ch02.vecNorm p := fun p ↦ by
    unfold Book.Ch02.vecNorm
    rw [WithLp.toLp_neg, norm_neg]
  have hn : ∀ (p : Vec d) k, soloc_n (-p) k = -soloc_n p k := fun p k ↦ by
    simp only [soloc_n, hv, Pi.neg_apply, neg_div]
  have hf : ∀ (t : ℝ) (p : Vec d), soloc_f μ₀ hd t (-p) = soloc_f μ₀ hd t p := fun t p ↦ by
    simp only [soloc_f, hv]
  have key := fun b : Fin d ↦ scwit_plancherel
    (g := fun p ↦ soloc_Jhat μ₀ hd j i s p i b) (h := fun p ↦ soloc_What μ₀ hd j i s' p b i)
    (soloc_Jhat_integrable hlaw hs hR hd j i hs0 i b)
    (soloc_What_integrable hlaw hs hR hd j i hs0' b i)
    (hL2 hs0 (soloc_Jhat_integrable hlaw hs hR hd j i hs0 i b)
      (soloc_Jhat_abs_le hlaw hs hd j i hs0.le · i b))
    (hL2 hs0' (soloc_What_integrable hlaw hs hR hd j i hs0' b i)
      (soloc_What_abs_le hlaw hs hd j i hs0'.le · b i))
    (fun p ↦ by simp only [soloc_Jhat, hn, hf]; ring)
    (fun p ↦ by simp only [soloc_What, soloc_perp, hn, hf]; ring)
  have hgh : ∀ b, Integrable fun p : Vec d ↦
      soloc_Jhat μ₀ hd j i s p i b * soloc_What μ₀ hd j i s' p b i := fun b ↦
    (soloc_What_integrable hlaw hs hR hd j i hs0' b i).bdd_mul (c := 2 * (s ^ d * C))
      (soloc_Jhat_integrable hlaw hs hR hd j i hs0 i b).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ (soloc_Jhat_abs_le hlaw hs hd j i hs0.le p i b).trans
        (mul_le_mul_of_nonneg_left (hfC s hs0 p) zero_le_two))
  have h1 : ∫ z : Vec d, ∑ b, soloc_Jinf μ₀ hd j i s z i b * soloc_Winf μ₀ hd j i s' z b i =
      ∑ b, ((2 * Real.pi) ^ d)⁻¹ *
        ∫ p : Vec d, soloc_Jhat μ₀ hd j i s p i b * soloc_What μ₀ hd j i s' p b i := by
    rw [integral_finsetSum _ fun b _ ↦ by exact (key b).1]
    exact Finset.sum_congr rfl fun b _ ↦ (key b).2
  rw [h1, ← Finset.mul_sum, ← integral_finsetSum _ fun b _ ↦ hgh b]
  congr 1
  have : NeZero d := ⟨Nat.ne_of_gt i.pos⟩
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Vec d))] with p hp
  have hsq : ∑ b, soloc_n p b ^ 2 = 1 := by
    have h0 : Book.Ch02.vecNorm p ≠ 0 := (soloc_vecNorm_pos hp).ne'
    have e : ∑ b, p b ^ 2 = Book.Ch02.vecNorm p ^ 2 := by
      rw [soloc_vecNorm_sq]
      exact Finset.sum_congr rfl fun b _ ↦ sq _
    simp only [soloc_n, div_pow]
    rw [← Finset.sum_div, e, div_self (pow_ne_zero 2 h0)]
  have e : ∀ b, soloc_Jhat μ₀ hd j i s p i b * soloc_What μ₀ hd j i s' p b i =
      (soloc_n p j ^ 2 * (1 - soloc_n p i ^ 2) *
        (soloc_f μ₀ hd s p * soloc_f μ₀ hd s' p)) *
          (soloc_n p b ^ 2 - (if b = i then soloc_n p i ^ 2 else 0)) := fun b ↦ by
    simp only [soloc_Jhat, soloc_What, soloc_perp, ite_true]
    split_ifs with h
    · subst h; ring
    · ring
  simp only [e]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsq, Finset.sum_ite_eq' Finset.univ i,
    ite_eq_left (Finset.mem_univ i)]
  ring

/-- The main term at the scales `s, s'` with `f_s f_{s'}` as for `{s, s'} = {r, r/3}`: it equals
`(d+1)(d+3)/(d(d+2)(d+4)) 3^{-d} r^d I₀₁`. -/
theorem scwit_main (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    (hd : 2 ≤ d) {j i : Fin d} (hij : i ≠ j) {s s' r : ℝ} (hr : 0 < r)
    (hss : s = r ∧ s' = r / 3 ∨ s = r / 3 ∧ s' = r) :
    ∫ z : Vec d, ∑ b, soloc_Jinf μ₀ hd j i s z i b * soloc_Winf μ₀ hd j i s' z b i =
      ((d : ℝ) + 1) * (d + 3) / (d * (d + 2) * (d + 4)) *
        (((3 : ℝ) ^ d)⁻¹ * r ^ d * sospecI01 μ₀ hd) := by
  have hr3 : 0 < r / 3 := by positivity
  have hs0 : 0 < s := by rcases hss with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have hs0' : 0 < s' := by rcases hss with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hdpos : 0 < d := by omega
  rw [scwit_plancherel_profiles hlaw hs hR hd j i hs0 hs0']
  set F : ℝ → ℝ := sospecF μ₀ hd with hF
  set h : ℝ → ℝ := fun t ↦ s ^ d * F (s * t) * (s' ^ d * F (s' * t)) with hh
  have hnorm : ∀ q : EuclideanSpace ℝ (Fin d), Book.Ch02.vecNorm q.ofLp = ‖q‖ := fun q ↦ rfl
  have mp := PiLp.volume_preserving_ofLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hfi : Integrable fun p : Vec d ↦ soloc_f μ₀ hd s p * soloc_f μ₀ hd s' p := by
    obtain ⟨C, hC⟩ := sospec_F_bounded hlaw hs hd
    refine (soloc_f_integrable hlaw hs hR hd hs0).mul_bdd (c := s' ^ d * C)
      (soloc_f_continuous hlaw hs hd s').aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (soloc_f_nonneg hlaw hs hd hs0'.le p)]
    exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg hs0'.le _)
  have hhi : Integrable fun q : EuclideanSpace ℝ (Fin d) ↦ h ‖q‖ :=
    (mp.integrable_comp_of_integrable hfi : _)
  have hg : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ j ^ 2 * (1 - ξ i ^ 2) ^ 2)
      (Metric.sphere 0 1) := by
    have hc : ∀ k : Fin d, Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ ξ k := fun k ↦
      (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)
    exact (((hc j).pow 2).mul ((continuous_const.sub ((hc i).pow 2)).pow 2)).continuousOn
  have hpol := (scsph_polar hdpos hg (h := h) hhi).2
  rw [scsph_mean_d01 hdpos hij] at hpol
  have h1 : ∫ p : Vec d, (soloc_n p j ^ 2 * (1 - soloc_n p i ^ 2) ^ 2) *
        (soloc_f μ₀ hd s p * soloc_f μ₀ hd s' p) =
      ∫ q : EuclideanSpace ℝ (Fin d),
        ((‖q‖⁻¹ • q) j ^ 2 * (1 - (‖q‖⁻¹ • q) i ^ 2) ^ 2) * h ‖q‖ := by
    rw [← mp.integral_comp hemb (fun p : Vec d ↦
      (soloc_n p j ^ 2 * (1 - soloc_n p i ^ 2) ^ 2) *
        (soloc_f μ₀ hd s p * soloc_f μ₀ hd s' p))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have e : ∀ k, soloc_n q.ofLp k = (‖q‖⁻¹ • q) k := fun k ↦ by
      rw [soloc_n, hnorm, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
    simp only [e, soloc_f, hnorm, hh, hF]
  have h2 : ∫ q : EuclideanSpace ℝ (Fin d), h ‖q‖ = ((3 : ℝ) ^ d)⁻¹ * r ^ d *
      ∫ u : Vec d, F (Book.Ch02.vecNorm u) * F (Book.Ch02.vecNorm u / 3) := by
    set G : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ F ‖q‖ * F (‖q‖ / 3) with hG
    have e : ∀ q : EuclideanSpace ℝ (Fin d), h ‖q‖ = (r ^ d * (r / 3) ^ d) * G (r • q) := by
      intro q
      have e3 : r * ‖q‖ / 3 = r / 3 * ‖q‖ := by ring
      simp only [hh, hG, norm_smul, Real.norm_of_nonneg hr.le, e3]
      rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
    have e4 : ∫ q, G q = ∫ u : Vec d, F (Book.Ch02.vecNorm u) * F (Book.Ch02.vecNorm u / 3) :=
      mp.integral_comp hemb
        (fun u : Vec d ↦ F (Book.Ch02.vecNorm u) * F (Book.Ch02.vecNorm u / 3))
    simp only [e]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume G r (hR := hr.le),
      finrank_euclideanSpace_fin, smul_eq_mul, e4, div_pow]
    field_simp
  rw [h1, hpol, h2, sospecI01]
  ring

end IntermittentField
