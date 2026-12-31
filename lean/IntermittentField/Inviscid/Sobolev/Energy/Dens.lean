module

public import IntermittentField.Inviscid.Sobolev.Energy.Approx
public import IntermittentField.Inviscid.Balance.Event.Duality
import IntermittentField.Inviscid.Balance.Flux.Pairing

/-!
# A density principle for `H^{-θ}`–`H^θ` pairings

`sections/07-inviscid.tex:244`. If `G_n` are bounded in `H^{-θ}`, `Λ` is a continuous functional of `J^θ g`,
and `∫ G_n φ → Λ(J^θ φ)` for smooth real `φ` with compact support in an open set `O`, then the same holds for
every real `g ∈ H^θ` with compact support in `O` (`ivsob_dens`).
-/

public section

open MeasureTheory TemperedDistribution Filter Topology Homogenization SpontaneousStochasticity

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "L2" d => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- **Density principle** (07:244). -/
theorem ivsob_dens {θ : ℝ} {O : Set (Vec d)} (hO : IsOpen O) {G : ℕ → Vec d → ℝ} {A : ℝ}
    (hG : ∀ n, HasSobolevNormLE (-θ) (G n) A) (Λ : (L2 d) →L[ℝ] ℝ)
    (hsm : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O → ∀ S q : L2 d,
      (S : (Eucl d) → ℂ) =ᵐ[volume] (fun x ↦ Complex.ofReal (φ (WithLp.ofLp x))) →
      besselPotential _ ℂ θ (Lp.toTemperedDistribution S) = Lp.toTemperedDistribution q →
      Tendsto (fun n ↦ ∫ x, G n x * φ x) atTop (𝓝 (Λ q)))
    {g : Vec d → ℝ} (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ O) (v p : L2 d)
    (hv : (v : (Eucl d) → ℂ) =ᵐ[volume] fun x ↦ Complex.ofReal (g (WithLp.ofLp x)))
    (hp : besselPotential _ ℂ θ (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution p) :
    Tendsto (fun n ↦ ∫ x, G n x * g x) atTop (𝓝 (Λ p)) := by
  obtain ⟨φ, S, V, h, hlim⟩ := ivsob_approx θ hO hgc hgO v p hv hp
  have mk : ∀ {f : Vec d → ℝ} {u t : L2 d}, (u : (Eucl d) → ℂ) =ᵐ[volume]
      (fun x ↦ Complex.ofReal (f (WithLp.ofLp x))) →
      besselPotential _ ℂ θ (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution t →
      HasSobolevNormLE θ f ‖t‖ := fun hu ht ↦ ⟨_, _, hu, ht, le_rfl⟩
  have hδ : Tendsto (fun k ↦ ‖p - V k‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := p)).sub hlim).norm
  have hdiff k : HasSobolevNormLE θ (fun x ↦ g x - φ k x) ‖p - V k‖ := by
    refine ⟨v - S k, p - V k, ?_, ?_, le_rfl⟩
    · filter_upwards [Lp.coeFn_sub v (S k), hv, (h k).2.2.2.1] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      push_cast
      rfl
    · change besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (v - S k)) =
        Lp.toTemperedDistributionCLM ℂ volume 2 (p - V k)
      simp only [map_sub]
      exact congrArg₂ (· - ·) hp (h k).2.2.2.2
  have hbound n k : |(∫ x, G n x * g x) - ∫ x, G n x * φ k x| ≤ A * ‖p - V k‖ := by
    have hGg : Integrable (fun x ↦ G n x * g x) volume :=
      (ivflux_memLp (hG n)).integrable_mul (ivflux_memLp (mk hv hp))
    have hGφ : Integrable (fun x ↦ G n x * φ k x) volume :=
      (ivflux_memLp (hG n)).integrable_mul (ivflux_memLp (mk (h k).2.2.2.1 (h k).2.2.2.2))
    have := ivbal_dual_le (hG n) (hdiff k)
    simpa only [mul_sub, integral_sub hGg hGφ] using this
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have h2 := hδ.const_mul (A + ‖Λ‖)
  rw [mul_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hsm (φ k) (h k).1 (h k).2.1 (h k).2.2.1 (S k) (V k)
    (h k).2.2.2.1 (h k).2.2.2.2) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h3 := hN n hn
  have h4 : |Λ (V k) - Λ p| ≤ ‖Λ‖ * ‖p - V k‖ := by
    rw [← map_sub, ← Real.norm_eq_abs, ← norm_neg, ← map_neg, neg_sub]
    exact Λ.le_opNorm _
  rw [Real.dist_eq] at h3 ⊢
  have h5 := hbound n k
  calc |(∫ x, G n x * g x) - Λ p|
      = |((∫ x, G n x * g x) - ∫ x, G n x * φ k x) + ((∫ x, G n x * φ k x) - Λ (V k)) +
          (Λ (V k) - Λ p)| := by ring_nf
    _ ≤ |(∫ x, G n x * g x) - ∫ x, G n x * φ k x| + |(∫ x, G n x * φ k x) - Λ (V k)| +
          |Λ (V k) - Λ p| := (abs_add_three _ _ _)
    _ < ε := by nlinarith [h3, h4, h5, hk, abs_nonneg ((∫ x, G n x * φ k x) - Λ (V k))]
end IntermittentField
