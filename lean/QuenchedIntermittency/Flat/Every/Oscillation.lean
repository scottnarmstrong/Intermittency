module

public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Limit.Lip

/-! # The oscillation of a continuous function on a ball (proof of Corollary 3.8(c), `07:112`)

The least eigenvalue of `G_Q(u_1,…,u_d)` is the square of `inf_ξ ‖u_ξ - (u_ξ)_Q‖_{L̲²(Q)}`
(Lemma 5.2(a)): for continuous `u_k` the map `ξ ↦ ‖∑ ξ_k u_k - (·)_Q‖_{L̲²(Q)}` is Lipschitz, and
it vanishes only at a function that is constant on `Q`. -/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support IntermittentField

namespace QuenchedIntermittency.Flat

variable {d : ℕ}

/-- The oscillation of Corollary 3.8(c): `‖u - (u)_U‖_{L̲²(U)} = M(U; u)` for `l = 0`. -/
theorem qievery_sqrt_average_eq {U : Set (Vec d)} (u : Vec d → ℝ) :
    Real.sqrt (⨍ x in U, (u x - ⨍ y in U, u y) ^ 2) = cubeOscillation U 0 u := by
  have h : ∀ f : Vec d → ℝ, ⨍ x in U, f x = volumeAverage U f := fun f ↦ by
    simp [average, volumeAverage]
  simp only [h, cubeOscillation, normalizedL2On, zpow_neg, zpow_zero, inv_one, one_mul]

/-- A function with zero oscillation on a bounded open set of positive volume is constant there. -/
theorem qievery_const_of_cubeOscillation_eq_zero {U : Set (Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hpos : 0 < (volume U).toReal) {u : Vec d → ℝ}
    (hu : Continuous u) (h : cubeOscillation U 0 u = 0) : ∃ a : ℝ, ∀ x ∈ U, u x = a := by
  refine ⟨volumeAverage U u, ?_⟩
  set g : Vec d → ℝ := fun x ↦ (u x - volumeAverage U u) ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  have hint : IntegrableOn g U :=
    (hgc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have h0 : ∫ x in U, g x ≤ 0 := by
    have : volumeAverage U g ≤ 0 := by
      have h' : Real.sqrt (volumeAverage U g) = 0 := by
        simpa [cubeOscillation, normalizedL2On, hg] using h
      exact (Real.sqrt_eq_zero'.1 h')
    unfold volumeAverage at this
    exact nonpos_of_mul_nonpos_right this (inv_pos.2 hpos)
  have hae : g =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).1
      (le_antisymm h0 (integral_nonneg fun x ↦ sq_nonneg _))
  have := Measure.eqOn_open_of_ae_eq hae hU hgc.continuousOn continuousOn_const
  intro x hx
  have := this hx
  simp only [hg, Pi.zero_apply] at this
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)

/-- The `L̲²(U)` seminorm of a combination is at most the combination of the seminorms. -/
private theorem qievery_normalizedL2On_sum_le {U : Set (Vec d)} (hm : MeasurableSet U)
    (hb : Bornology.IsBounded U) {n : ℕ} {u : Fin n → Vec d → ℝ} (hu : ∀ k, Continuous (u k))
    (c : Fin n → ℝ) (s : Finset (Fin n)) :
    normalizedL2On U (fun x ↦ ∑ k ∈ s, c k * u k x) ≤ ∑ k ∈ s, |c k| * normalizedL2On U (u k) := by
  have hmem : ∀ t : Finset (Fin n), MemLp (fun x ↦ ∑ k ∈ t, c k * u k x) 2 (volume.restrict U) :=
    fun t ↦ exosc_memLp_of_continuous hm hb (by fun_prop)
  induction s using Finset.induction_on with
  | empty =>
    simp [normalizedL2On, volumeAverage]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (normalizedL2On_add_le (f := fun x ↦ c a * u a x) (g := fun x ↦ ∑ k ∈ s, c k * u k x)
      (exosc_memLp_of_continuous hm hb (by fun_prop)) (hmem s)).trans ?_
    rw [normalizedL2On_const_mul]
    exact add_le_add_right ih _

/-- The oscillation of `∑ ξ_k u_k` on a bounded open set is Lipschitz in `ξ`. -/
theorem qievery_continuous_oscillation_sum [NeZero d] {U : Set (Vec d)} (hm : MeasurableSet U)
    (hb : Bornology.IsBounded U) (hpos : 0 < (volume U).toReal) {u : Fin d → Vec d → ℝ}
    (hu : ∀ k, Continuous (u k)) :
    Continuous fun ξ : Vec d ↦ cubeOscillation U 0 (fun x ↦ ∑ k, ξ k * u k x) := by
  have hfin : volume U ≠ ⊤ := hb.measure_lt_top.ne
  refine (LipschitzWith.of_dist_le_mul (K := (∑ k, normalizedL2On U (u k)).toNNReal)
    fun ξ η ↦ ?_).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ ↦ normalizedL2On_nonneg _ _)]
  have hc : ∀ ζ : Vec d, Continuous fun x ↦ ∑ k, ζ k * u k x := fun ζ ↦ by fun_prop
  refine (exosc_oscillation_sub_le hm hpos hfin 0 (exosc_memLp_of_continuous hm hb (hc ξ))
    (exosc_memLp_of_continuous hm hb (hc η))).trans ?_
  have e : (fun x ↦ ∑ k, ξ k * u k x - ∑ k, η k * u k x) = fun x ↦ ∑ k, (ξ k - η k) * u k x := by
    funext x; simp [sub_mul, Finset.sum_sub_distrib]
  rw [e]
  simp only [zpow_neg, zpow_zero, inv_one, one_mul]
  refine (qievery_normalizedL2On_sum_le hm hb hu (fun k ↦ ξ k - η k) Finset.univ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have : |ξ k - η k| ≤ dist ξ η := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using norm_le_pi_norm (ξ - η) k
  rw [mul_comm (normalizedL2On U (u k))]
  exact mul_le_mul_of_nonneg_right this (normalizedL2On_nonneg _ _)

end QuenchedIntermittency.Flat
