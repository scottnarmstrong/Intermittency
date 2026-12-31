module

public import IntermittentField.Second.Green.Harmonic
public import IntermittentField.Second.Green.C1
import IntermittentField.Second.Green.Split
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Interior `C¹` regularity of a weak solution of `-Δw = b`, `b ∈ L^∞`

`sections/10-second.tex:69` (Lemma 13.2(i), the part in the interior of the extended domain). Let `Q` be a
cube of side `3^M`, `b ∈ L^∞(Q)` and `w ∈ L¹(Q)` with weak gradient `G` and `-Δw = b` weakly in `Q`. With `F`
the Newtonian field of `b` (SS), `G + F` is componentwise weakly harmonic (`sgh_harmonic`) and `F` is Hölder
(SS), so `w` is `C¹` (`sgint_c1_of_field`).
-/

public section

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Newton Metric Homogenization
  Algsuperdiff.Section4.Provider.ExcessDecay.Schauder WithLp
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The components of the Newtonian field are continuous on the closed cube. -/
theorem sgint_field_continuousOn (hd : 2 ≤ d) {z : Vec d} {M : ℤ} {b : Vec d → ℝ}
    (hb : MemLp b ∞ (volume.restrict (openCube z ((3 : ℝ) ^ M)))) (k : Fin d) :
    ContinuousOn (fun x => newtonField z ((3 : ℝ) ^ M) b x k) (closure (openCube z ((3 : ℝ) ^ M))) := by
  obtain ⟨C, hC, hH⟩ := newton_field_scaled_holder d hd
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set B := lpNorm b ∞ (volume.restrict (openCube z ((3 : ℝ) ^ M)))
  set A : ℝ := (C / (1 - 1 / 2)) * (3 : ℝ) ^ M * B / (3 : ℝ) ^ ((1 / 2 : ℝ) * (M : ℝ)) with hA
  have hApos : 0 ≤ A := by
    have : 0 ≤ B := lpNorm_nonneg
    rw [hA]; positivity
  -- `‖toLp 2 v‖ ≤ d * ‖v‖` in the sup norm
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, ∀ t : ℝ, 0 ≤ t → t < η → A * t ^ (1 / 2 : ℝ) < ε := by
    refine ⟨(ε / (A + 1)) ^ 2, by positivity, fun t ht htη => ?_⟩
    have h1 : t ^ (1 / 2 : ℝ) < ε / (A + 1) := by
      calc t ^ (1 / 2 : ℝ) < ((ε / (A + 1)) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow ht htη (by norm_num)
        _ = ε / (A + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc A * t ^ (1 / 2 : ℝ) ≤ (A + 1) * t ^ (1 / 2 : ℝ) := by
          gcongr; linarith
      _ < (A + 1) * (ε / (A + 1)) := by gcongr
      _ = ε := by field_simp
  refine ⟨η / (d + 1), by positivity, fun x' hx' hdist => ?_⟩
  have hnorm : ‖(toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d))‖ ≤ (d + 1) * dist x' x := by
    have hs : ∀ i, |(x' - x) i| ≤ dist x' x := fun i => by
      rw [← Real.norm_eq_abs]; exact (dist_eq_norm x' x ▸ norm_le_pi_norm (x' - x) i)
    have h2 : ‖(toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤ ((d + 1) * dist x' x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      calc ∑ i, (x' - x) i ^ 2 ≤ ∑ _i : Fin d, dist x' x ^ 2 :=
            Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs i) 2
        _ = d * dist x' x ^ 2 := by simp
        _ ≤ ((d + 1) * dist x' x) ^ 2 := by
            have := sq_nonneg (dist x' x); nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
  have hlt : (d + 1) * dist x' x < η := by
    have : dist x' x < η / (d + 1) := hdist
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hH' := hH z M b hb (1 / 2) (by norm_num) (by norm_num) x' hx' x hx
  have hpos : 0 < (3 : ℝ) ^ ((1 / 2 : ℝ) * (M : ℝ)) := by positivity
  have hFn : ‖newtonField z ((3 : ℝ) ^ M) b x' - newtonField z ((3 : ℝ) ^ M) b x‖ ≤
      A * ‖(toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d))‖ ^ (1 / 2 : ℝ) := by
    rw [hA, div_mul_eq_mul_div, le_div_iff₀ hpos]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hH'
  have hlt2 : ‖(toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d))‖ < η := lt_of_le_of_lt hnorm hlt
  rw [Real.dist_eq]
  calc |newtonField z ((3 : ℝ) ^ M) b x' k - newtonField z ((3 : ℝ) ^ M) b x k|
      = ‖(newtonField z ((3 : ℝ) ^ M) b x' - newtonField z ((3 : ℝ) ^ M) b x) k‖ := rfl
    _ ≤ ‖newtonField z ((3 : ℝ) ^ M) b x' - newtonField z ((3 : ℝ) ^ M) b x‖ := PiLp.norm_apply_le _ k
    _ ≤ A * ‖(toLp 2 (x' - x) : EuclideanSpace ℝ (Fin d))‖ ^ (1 / 2 : ℝ) := hFn
    _ < ε := hηε _ (norm_nonneg _) hlt2

/-- **Interior `C¹` regularity.** A weak solution `w` of `-Δw = b`, `b ∈ L^∞(Q)`, in a cube `Q` of side
`3^M`, with weak gradient `G`, agrees a.e. on every ball with `closedBall x₀ (r + 2δ) ⊆ Q` with a `C¹`
function whose gradient is `G` a.e. -/
theorem sgint_c1 [NeZero d] (hd : 2 ≤ d) {z : Vec d} {M : ℤ} {b : Vec d → ℝ}
    (hb : MemLp b ∞ (volume.restrict (openCube z ((3 : ℝ) ^ M))))
    {w : Vec d → ℝ} {G : Fin d → Vec d → ℝ}
    (hw : IntegrableOn w (openCube z ((3 : ℝ) ^ M)))
    (hG : ∀ k, IntegrableOn (G k) (openCube z ((3 : ℝ) ^ M)))
    (hGrad : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube z ((3 : ℝ) ^ M) → ∀ k,
      ∫ x in openCube z ((3 : ℝ) ^ M), w x * euclideanCoordDeriv k φ x =
        -∫ x in openCube z ((3 : ℝ) ^ M), G k x * φ x)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube z ((3 : ℝ) ^ M) →
      ∫ x in openCube z ((3 : ℝ) ^ M), ∑ k, G k x * euclideanCoordDeriv k φ x =
        ∫ x in openCube z ((3 : ℝ) ^ M), b x * φ x)
    {x₀ : Vec d} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hK : closedBall x₀ (r + 2 * δ) ⊆ openCube z ((3 : ℝ) ^ M)) :
    ∃ h : Vec d → ℝ, ContDiffOn ℝ 1 h (ball x₀ r) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball x₀ r → h x = w x) ∧
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball x₀ r → ∀ k, euclideanCoordDeriv k h x = G k x := by
  have hd0 : 0 < d := by omega
  have ha : 0 < (3 : ℝ) ^ M := zpow_pos (by norm_num) _
  set Q := openCube z ((3 : ℝ) ^ M) with hQ
  have hQo : IsOpen Q := isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have hQm : MeasurableSet Q := newton_cube_measurable z _
  have hfin : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simp [Measure.restrict_apply, hQ, Classical.volume_openCube_side z ha]⟩
  let F : Fin d → Vec d → ℝ := fun k x => newtonField z ((3 : ℝ) ^ M) b x k
  have hFi : ∀ k, IntegrableOn (F k) Q := fun k => by
    refine Integrable.mono' (integrable_const ((d + 1 : ℝ) * (3 : ℝ) ^ M *
      lpNorm b ∞ (volume.restrict Q))) ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable
      (newton_field_aestronglyMeasurable hb.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hQm] with x hx
    exact (PiLp.norm_apply_le _ k).trans (newton_field_norm_le hd0 ha hb (subset_closure hx))
  exact sgint_c1_of_field hQo hw hG hFi
    (fun k => (sgint_field_continuousOn hd hb k).mono subset_closure) hGrad
    (fun i _ hψ hc hQψ => sgh_harmonic hd0 ha hb hG hGrad hdiv i hψ hc hQψ) hr hδ hK

end IntermittentField
