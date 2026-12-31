module

public import IntermittentField.Frozen.Defs.sphereProb
public import Mathlib.Analysis.InnerProductSpace.PiL2

import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Second.Sphere.Gauss
import IntermittentField.Second.Sphere.Polar

/-!
# Monomial means on the unit sphere (`sections/10-second.tex:136-138`)

`scsph_mean_prod`: the mean over `σ = sphereProb d` of `∏_k ξ_k^{2 m_k}` is
`∏_k ∏_{j<m_k} (1/2 + j) / ∏_{j<∑ m} (d/2 + j)` (polar factorization against the Gaussian).
Consequences: `scsph_moment` (the means `1/d`, `3/(d(d+2))`, `15/(d(d+2)(d+4))` of `ξ_i², ξ_i⁴, ξ_i⁶`)
and `scsph_mean_d01`: the mean of `ξ_j²(1-ξ_i²)²` is `(d+1)(d+3)/(d(d+2)(d+4))` for `i ≠ j`.
-/

public section

open MeasureTheory Set Real Finset

namespace IntermittentField

variable {d : ℕ}

private theorem scsph_continuous_coord (i : Fin d) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) => x i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private theorem scsph_gamma_add_nat {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Gamma (a + n) = Gamma a * ∏ j ∈ range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (by positivity)]
    ring

/-- The mean over the unit sphere of `∏_k ξ_k^{2 m_k}`. -/
theorem scsph_mean_prod (hd : 0 < d) (m : Fin d → ℕ) :
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∏ k, ξ.1 k ^ (2 * m k) ∂sphereProb d =
      (∏ k, ∏ j ∈ range (m k), ((1 : ℝ) / 2 + j)) / ∏ j ∈ range (∑ k, m k), ((d : ℝ) / 2 + j) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set n := ∑ k, m k with hn
  obtain ⟨hint, hrad⟩ := scsph_gauss_radial hd n
  obtain ⟨-, hrad0⟩ := scsph_gauss_radial hd 0
  have hg : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => ∏ k, x k ^ (2 * m k))
      (Metric.sphere 0 1) :=
    (continuous_finsetProd _ fun k _ => (scsph_continuous_coord k).pow _).continuousOn
  obtain ⟨-, hpol⟩ := scsph_polar hd hg (h := fun r : ℝ => r ^ (2 * n) * exp (-r ^ 2)) hint
  have hP : ∫ p : EuclideanSpace ℝ (Fin d), (∏ k, (‖p‖⁻¹ • p) k ^ (2 * m k)) *
      (‖p‖ ^ (2 * n) * exp (-‖p‖ ^ 2)) = ∏ k, Gamma (m k + 1 / 2) := by
    rw [← scsph_gauss_prod m]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with p hp
    have hp' : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum]
    rw [← hn, inv_pow]
    field_simp
  rw [hP] at hpol
  have hQ : ∫ p : EuclideanSpace ℝ (Fin d), ‖p‖ ^ (2 * 0) * exp (-‖p‖ ^ 2) = ∏ k : Fin d, Gamma (1 / 2) := by
    have := scsph_gauss_prod (d := d) (fun _ => 0)
    simpa using this
  rw [hrad0, Gamma_one_half_eq] at hQ
  have hGm : ∀ k, Gamma (m k + 1 / 2) = √π * ∏ j ∈ range (m k), ((1 : ℝ) / 2 + j) := fun k => by
    rw [add_comm, scsph_gamma_add_nat (by norm_num) (m k), Gamma_one_half_eq]
  have hGd : Gamma (d / 2 + n) = Gamma (d / 2) * ∏ j ∈ range n, ((d : ℝ) / 2 + j) :=
    scsph_gamma_add_nat (by positivity) n
  have hGpos : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hPd : 0 < ∏ j ∈ range n, ((d : ℝ) / 2 + j) := prod_pos fun j _ => by positivity
  simp only [hGm, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hpol
  rw [hrad, hGd] at hpol
  simp only [Nat.cast_zero, add_zero, prod_const, card_univ, Fintype.card_fin] at hQ
  have hs : 0 < √π ^ d := by positivity
  rw [eq_div_iff hPd.ne']
  refine mul_left_cancel₀ hs.ne' ?_
  generalize (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ∏ k, ξ.1 k ^ (2 * m k) ∂sphereProb d) = I at hpol ⊢
  generalize ∏ j ∈ range n, ((d : ℝ) / 2 + j) = Pd at hpol hPd ⊢
  linear_combination (-1 : ℝ) * hpol - (I * Pd) * hQ

/-- The means of `ξ_i^{2k}` over the unit sphere: `1/d`, `3/(d(d+2))`, `15/(d(d+2)(d+4))` for
`k = 1, 2, 3`. -/
theorem scsph_moment (hd : 0 < d) (i : Fin d) (k : ℕ) :
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ξ.1 i ^ (2 * k) ∂sphereProb d =
      ∏ j ∈ range k, ((2 * j + 1) / (d + 2 * j) : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h := scsph_mean_prod hd (Pi.single i k)
  have e1 : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∏ l, ξ.1 l ^ (2 * (Pi.single i k : Fin d → ℕ) l) = ξ.1 i ^ (2 * k) := fun ξ => by
    rw [prod_eq_single i] <;> simp +contextual
  have e2 : ∏ l, ∏ j ∈ range ((Pi.single i k : Fin d → ℕ) l), ((1 : ℝ) / 2 + j) =
      ∏ j ∈ range k, ((1 : ℝ) / 2 + j) := by
    rw [prod_eq_single i] <;> simp +contextual
  simp only [e1, e2, sum_pi_single', Finset.mem_univ, ↓reduceIte] at h
  rw [h, ← prod_div_distrib]
  exact prod_congr rfl fun j _ => by field_simp; ring

/-- The mixed means `E[ξ_i^{2a} ξ_j^{2b}]`, `i ≠ j`. -/
private theorem scsph_mean_two (hd : 0 < d) {i j : Fin d} (hij : i ≠ j) (a b : ℕ) :
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ξ.1 i ^ (2 * a) * ξ.1 j ^ (2 * b)
        ∂sphereProb d =
      (∏ l ∈ range a, ((1 : ℝ) / 2 + l)) * (∏ l ∈ range b, ((1 : ℝ) / 2 + l)) /
        ∏ l ∈ range (a + b), ((d : ℝ) / 2 + l) := by
  set m : Fin d → ℕ := fun k => if k = i then a else if k = j then b else 0 with hm
  have h := scsph_mean_prod hd m
  have hsub : ∀ {M : Type} [CommMonoid M] (G : Fin d → M), (∀ k, k ≠ i → k ≠ j → G k = 1) →
      ∏ k, G k = G i * G j := fun G hG => by
    rw [← prod_pair hij]
    exact (prod_subset (subset_univ _) fun k _ hk => hG k (by grind) (by grind)).symm
  have e1 : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∏ l, ξ.1 l ^ (2 * m l) = ξ.1 i ^ (2 * a) * ξ.1 j ^ (2 * b) := fun ξ => by
    rw [hsub (fun l => ξ.1 l ^ (2 * m l)) fun k hki hkj => by simp [hm, hki, hkj]]
    simp [hm, hij.symm]
  have e2 : ∏ l, ∏ q ∈ range (m l), ((1 : ℝ) / 2 + q) =
      (∏ l ∈ range a, ((1 : ℝ) / 2 + l)) * (∏ l ∈ range b, ((1 : ℝ) / 2 + l)) := by
    rw [hsub (fun l => ∏ q ∈ range (m l), ((1 : ℝ) / 2 + q)) fun k hki hkj => by simp [hm, hki, hkj]]
    simp [hm, hij.symm]
  have e3 : ∑ l, m l = a + b := by
    rw [← sum_subset (s₁ := {i, j}) (subset_univ _) (fun k _ hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hm, hk.1, hk.2]), sum_pair hij]
    simp [hm, hij.symm]
  simp only [e1, e2, e3] at h
  exact h

/-- **The mean of `n_j²(1 - n_i²)²` over the unit sphere** (`i ≠ j`, so `d ≥ 2`):
`(d+1)(d+3) / (d(d+2)(d+4))`. -/
theorem scsph_mean_d01 (hd : 0 < d) {i j : Fin d} (hij : i ≠ j) :
    ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ξ.1 j ^ 2 * (1 - ξ.1 i ^ 2) ^ 2
        ∂sphereProb d = ((d : ℝ) + 1) * (d + 3) / (d * (d + 2) * (d + 4)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have := Dimension.isProbabilityMeasure_sphereProb hd
  have hc : ∀ l : Fin d, Continuous fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => ξ.1 l :=
    fun l => (scsph_continuous_coord l).comp continuous_subtype_val
  have hI : ∀ a b : ℕ, Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      ξ.1 i ^ (2 * a) * ξ.1 j ^ (2 * b)) (sphereProb d) := fun a b =>
    (((hc i).pow _).mul ((hc j).pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ξ.1 j ^ 2 * (1 - ξ.1 i ^ 2) ^ 2 =
      ξ.1 i ^ (2 * 0) * ξ.1 j ^ (2 * 1) - 2 * (ξ.1 i ^ (2 * 1) * ξ.1 j ^ (2 * 1)) +
        ξ.1 i ^ (2 * 2) * ξ.1 j ^ (2 * 1) := fun ξ => by ring
  simp_rw [e]
  have h1 : Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      ξ.1 i ^ (2 * 0) * ξ.1 j ^ (2 * 1) - 2 * (ξ.1 i ^ (2 * 1) * ξ.1 j ^ (2 * 1))) (sphereProb d) :=
    (hI 0 1).sub ((hI 1 1).const_mul 2)
  rw [integral_add h1 (hI 2 1), integral_sub (hI 0 1) ((hI 1 1).const_mul 2), integral_const_mul,
    scsph_mean_two hd hij, scsph_mean_two hd hij, scsph_mean_two hd hij]
  simp only [prod_range_succ, prod_range_zero]
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have h4 : (d : ℝ) + 4 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end IntermittentField
