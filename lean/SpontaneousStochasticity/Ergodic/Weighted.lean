module

public import SpontaneousStochasticity.Ergodic.Triadic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The weighted limit on the common triadic-cell event -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter Homogenization MeasureTheory
open scoped Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem cellWeightError {Q : TriadicCube d} {g : Vec d → E} {w : Vec d → ℝ}
    (hg : IntegrableOn g (cubeSet Q)) (hw : Continuous w)
    {ε : ℝ} (hclose : ∀ x ∈ cubeSet Q, |w x - w (triadicCubeShift Q)| ≤ ε) :
    ‖(∫ x in cubeSet Q, w x • g x) - w (triadicCubeShift Q) • (∫ x in cubeSet Q, g x)‖ ≤
      ε * ∫ x in cubeSet Q, ‖g x‖ := by
  let c := w (triadicCubeShift Q)
  have he : ∀ᵐ x ∂(volume.restrict (cubeSet Q)), |w x - c| ≤ ε :=
    (ae_restrict_iff' (measurableSet_cubeSet Q)).2 (Eventually.of_forall hclose)
  have hb : ∀ᵐ x ∂(volume.restrict (cubeSet Q)), ‖w x‖ ≤ ε + |c| := by
    filter_upwards [he] with x hx
    simpa only [Real.norm_eq_abs, sub_add_cancel] using
      (abs_add_le (w x - c) c).trans (add_le_add_left hx |c|)
  have hi : IntegrableOn (fun x => w x • g x) (cubeSet Q) :=
    hg.bdd_smul (ε + |c|) hw.aestronglyMeasurable hb
  have hci : IntegrableOn (fun x => c • g x) (cubeSet Q) := hg.smul c
  change ‖(∫ x in cubeSet Q, w x • g x) - c • (∫ x in cubeSet Q, g x)‖ ≤ _
  rw [← integral_smul, ← integral_sub hi hci, ← integral_const_mul]
  simp_rw [← sub_smul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul ε)
  filter_upwards [he] with x hx
  simpa only [norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem triadicWeightError
    {g : Vec d → E} {w : Vec d → ℝ} (n : ℕ)
    (hg : IntegrableOn g (openCube (0 : Vec d) 1)) (hw : Continuous w)
    {ε : ℝ}
    (hclose : ∀ Q ∈ descendantsAtDepth (originCube d 0) n, ∀ x ∈ cubeSet Q,
      |w x - w (triadicCubeShift Q)| ≤ ε) :
    ‖(∫ x in openCube (0 : Vec d) 1, w x • g x) -
        ∑ Q ∈ descendantsAtDepth (originCube d 0) n,
          w (triadicCubeShift Q) • (∫ x in openCubeSet Q, g x)‖ ≤
      ε * ∫ x in openCube (0 : Vec d) 1, ‖g x‖ := by
  classical
  let s := descendantsAtDepth (originCube d 0) n
  let Q₀ := originCube d 0
  have hunit := (triadic_openUnitCube_eq d)
  have hrestrict (Q : TriadicCube d) := volume_restrict_cubeSet_eq_volume_restrict_openCubeSet Q
  have hcover : cubeSet Q₀ = ⋃ Q ∈ s, cubeSet Q := cubeSet_eq_iUnion_descendantsAtDepth Q₀ n
  have hsub {Q} (hQ : Q ∈ s) : cubeSet Q ⊆ cubeSet Q₀ := by
    rw [hcover]
    exact Set.subset_iUnion₂_of_subset Q hQ (Set.Subset.refl _)
  have hg' : IntegrableOn g (cubeSet Q₀) := by
    rwa [IntegrableOn, hrestrict, hunit]
  have hgi (Q) (hQ : Q ∈ s) : IntegrableOn g (cubeSet Q) := hg'.mono_set (hsub hQ)
  have hwi (Q) (hQ : Q ∈ s) : IntegrableOn (fun x => w x • g x) (cubeSet Q) := by
    have he : ∀ᵐ x ∂(volume.restrict (cubeSet Q)),
        ‖w x‖ ≤ ε + |w (triadicCubeShift Q)| :=
      (ae_restrict_iff' (measurableSet_cubeSet Q)).2 (Eventually.of_forall fun x hx => by
        simpa only [Real.norm_eq_abs, sub_add_cancel] using
          (abs_add_le (w x - w (triadicCubeShift Q)) (w (triadicCubeShift Q))).trans
            (add_le_add_left (hclose Q hQ x hx) _))
    exact (hgi Q hQ).bdd_smul _ hw.aestronglyMeasurable he
  have hsum (f : Vec d → E) (hf : ∀ Q ∈ s, IntegrableOn f (cubeSet Q)) :
      ∫ x in openCube (0 : Vec d) 1, f x =
        ∑ Q ∈ s, ∫ x in cubeSet Q, f x := by
    rw [← hunit, ← hrestrict, hcover]
    exact integral_biUnion_finset s (fun Q _ => measurableSet_cubeSet Q)
      (pairwiseDisjoint_descendantsAtDepth Q₀ n) hf
  have hnorm : ∫ x in openCube (0 : Vec d) 1, ‖g x‖ =
      ∑ Q ∈ s, ∫ x in cubeSet Q, ‖g x‖ := by
    rw [← hunit, ← hrestrict, hcover]
    exact integral_biUnion_finset s (fun Q _ => measurableSet_cubeSet Q)
      (pairwiseDisjoint_descendantsAtDepth Q₀ n) (fun Q hQ => (hgi Q hQ).norm)
  rw [hsum _ hwi, hnorm, Finset.mul_sum]
  simp_rw [← hrestrict]
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q hQ =>
    cellWeightError (hgi Q hQ) hw (hclose Q hQ))

/-- The deterministic approximation step, on a realization with the cell
limits and the absolute-integral limit. The weight can be chosen after all
these limits have been imposed. -/
theorem tendsto_weighted_of_triadic_cell_limits [CompleteSpace E] {G : ℝ → Vec d → E} {c : E} {M : ℝ}
    (hG : ∀ᶠ R in (atTop : Filter ℝ), IntegrableOn (G R) (openCube (0 : Vec d) 1))
    (hM : Tendsto (fun R => ∫ x in openCube (0 : Vec d) 1, ‖G R x‖) atTop (𝓝 M))
    (hcell : ∀ Q : TriadicCube d, Tendsto (fun R => ∫ x in openCubeSet Q, G R x)
      atTop (𝓝 ((volume.real (openCubeSet Q)) • c)))
    {w : Vec d → ℝ} (hw : Continuous w) (hwu : UniformContinuous w) :
    Tendsto (fun R => ∫ x in openCube (0 : Vec d) 1, w x • G R x) atTop
      (𝓝 ((∫ x in openCube (0 : Vec d) 1, w x) • c)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := η / (3 * (|M| + ‖c‖ + 1))
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨n, hn⟩ := exists_triadic_mesh_approximation hwu hε
  let s := descendantsAtDepth (originCube d 0) n
  let Q₀ := originCube d 0
  let T (R : ℝ) := ∑ Q ∈ s, w (triadicCubeShift Q) • (∫ x in openCubeSet Q, G R x)
  let L : E := ∑ Q ∈ s, w (triadicCubeShift Q) • (volume.real (openCubeSet Q) • c)
  have hT : Tendsto T atTop (𝓝 L) :=
    tendsto_finsetSum s (fun Q _ => tendsto_const_nhds.smul (hcell Q))
  have hlim : ‖(∫ x in openCube (0 : Vec d) 1, w x) • c - L‖ ≤ ε * ‖c‖ := by
    have hunit : volume.real (openCube (0 : Vec d) 1) = 1 := by
      rw [← triadic_openUnitCube_eq, Measure.real, volume_openCubeSet_toReal,
        cubeVolume, cubeScaleFactor_originCube, zpow_zero, one_pow]
    have hc : IntegrableOn (fun _ : Vec d => c) (openCube (0 : Vec d) 1) := by
      rw [← triadic_openUnitCube_eq]
      exact integrableOn_const (volume_openCubeSet_lt_top Q₀).ne
    have hh := triadicWeightError n hc hw (fun Q hQ x hx => (hn Q hQ x hx).le)
    simpa only [integral_smul_const, setIntegral_const, L, hunit, one_smul, smul_eq_mul, one_mul] using hh
  have hMass := hM.eventually (gt_mem_nhds (show M < |M| + 1 by linarith [le_abs_self M]))
  filter_upwards [hG, hMass, (Metric.tendsto_nhds.mp hT) (η / 3) (by linarith)] with R hR hmass hterr
  have happrox := triadicWeightError n hR hw (fun Q hQ x hx => (hn Q hQ x hx).le)
  rw [dist_eq_norm] at hterr
  rw [dist_eq_norm]
  calc
    _ ≤ ‖(∫ x in openCube (0 : Vec d) 1, w x • G R x) - T R‖ +
        (‖T R - L‖ + ‖(∫ x in openCube (0 : Vec d) 1, w x) • c - L‖) := by
      have h := dist_triangle (∫ x in openCube (0 : Vec d) 1, w x • G R x) (T R)
        ((∫ x in openCube (0 : Vec d) 1, w x) • c)
      have h' := dist_triangle (T R) L ((∫ x in openCube (0 : Vec d) 1, w x) • c)
      rw [dist_comm L] at h'
      simp only [dist_eq_norm] at h h'
      exact h.trans (add_le_add_right h' _)
    _ < ε * (|M| + 1) + (η / 3 + ε * ‖c‖) :=
      add_lt_add (happrox.trans_lt (mul_lt_mul_of_pos_left hmass hε)) (add_lt_add_of_lt_of_le hterr hlim)
    _ < η := by
      have he : ε * (|M| + ‖c‖ + 1) = η / 3 := by
        dsimp only [ε]
        field_simp
      nlinarith only [he, hη]

end SpontaneousStochasticity.Ergodic
