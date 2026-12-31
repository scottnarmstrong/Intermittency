module

public import IntermittentField.Second.Green.Field
public import IntermittentField.Second.Green.Weyl
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The field `∇ũ + F` is componentwise weakly harmonic

`sections/10-second.tex:69`. Let `Q` be an open cube, `b ∈ L^∞(Q)`, `F` the Newtonian field of `b` (so
`div F = b` and `curl F = 0` weakly, by SS and `sgfield_curl`), and `w` with weak gradient `G` and `-Δw = b`
weakly in `Q`. Then `W = G + F` is weakly divergence free and curl free, hence each component satisfies
`∫_Q W_i Δψ = 0` for `ψ ∈ C^∞_c(Q)`.
-/

public section

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Newton Homogenization WithLp
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

/-- Weak gradient identity of `w` against smooth test functions supported in `Q`. -/
private theorem sgh_curl_G {w : Vec d → ℝ} {G : Fin d → Vec d → ℝ}
    (hGrad : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ openCube z a →
      ∀ k, ∫ x in openCube z a, w x * euclideanCoordDeriv k φ x = -∫ x in openCube z a, G k x * φ x)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hQ : tsupport φ ⊆ openCube z a) (i j : Fin d) :
    ∫ x in openCube z a, G i x * euclideanCoordDeriv j φ x =
      ∫ x in openCube z a, G j x * euclideanCoordDeriv i φ x := by
  have h1 := hGrad _ (contDiff_euclideanCoordDeriv hφ j) (hasCompactSupport_euclideanCoordDeriv hc j)
    ((tsupport_euclideanCoordDeriv_subset_tsupport j φ).trans hQ) i
  have h2 := hGrad _ (contDiff_euclideanCoordDeriv hφ i) (hasCompactSupport_euclideanCoordDeriv hc i)
    ((tsupport_euclideanCoordDeriv_subset_tsupport i φ).trans hQ) j
  have h3 : euclideanCoordDeriv i (euclideanCoordDeriv j φ) = euclideanCoordDeriv j (euclideanCoordDeriv i φ) :=
    euclideanCoordSecondDeriv_comm_fun hφ j i
  rw [h3] at h1
  linarith

private theorem sgh_fderiv_ofLp (φ : Vec d → ℝ) (x : Vec d) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ x (ofLp v) = ∑ k, v k * euclideanCoordDeriv k φ x := by
  have : ofLp v = ∑ k, v k • basisVec k := by
    ext l; simp [basisVec, Pi.single_apply]
  rw [this, map_sum]
  simp [euclideanCoordDeriv]

/-- **`W = G + F` is componentwise weakly harmonic.** -/
theorem sgh_harmonic (hd : 0 < d) (ha : 0 < a) (hb : MemLp b ∞ (volume.restrict (openCube z a)))
    {w : Vec d → ℝ} {G : Fin d → Vec d → ℝ}
    (hG : ∀ k, IntegrableOn (G k) (openCube z a))
    (hGrad : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ openCube z a →
      ∀ k, ∫ x in openCube z a, w x * euclideanCoordDeriv k φ x = -∫ x in openCube z a, G k x * φ x)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ openCube z a →
      ∫ x in openCube z a, ∑ k, G k x * euclideanCoordDeriv k φ x = ∫ x in openCube z a, b x * φ x)
    (i : Fin d) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hQ : tsupport ψ ⊆ openCube z a) :
    ∫ x in openCube z a, (G i x + newtonField z a b x i) * euclideanCoordLaplacian ψ x = 0 := by
  let Q := openCube z a
  have hQm : MeasurableSet Q := newton_cube_measurable z a
  have hfin : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simp [Measure.restrict_apply, Q, Classical.volume_openCube_side z ha]⟩
  -- the field is bounded and measurable on `Q`
  have hFm : ∀ k, AEStronglyMeasurable (fun x => newtonField z a b x k) (volume.restrict Q) := fun k =>
    ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable
      (newton_field_aestronglyMeasurable hb.aestronglyMeasurable))
  have hFb : ∀ k, ∀ᵐ x ∂(volume.restrict Q), ‖newtonField z a b x k‖ ≤
      (d + 1 : ℝ) * a * lpNorm b ∞ (volume.restrict Q) := fun k => by
    filter_upwards [ae_restrict_mem hQm] with x hx
    exact (PiLp.norm_apply_le _ k).trans (newton_field_norm_le hd ha hb (subset_closure hx))
  have hFint : ∀ (k : Fin d) (g : Vec d → ℝ), Continuous g → HasCompactSupport g →
      IntegrableOn (fun x => newtonField z a b x k * g x) Q := fun k g hg hgc =>
    (hg.integrable_of_hasCompactSupport hgc).integrableOn.bdd_mul (hFm k) (hFb k)
  have hGint : ∀ (k : Fin d) (g : Vec d → ℝ), Continuous g → HasCompactSupport g →
      IntegrableOn (fun x => G k x * g x) Q := fun k g hg hgc => by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    exact (hG k).mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  -- weak curl of `W`
  have hcurl : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      ∀ j k : Fin d, ∫ x in Q, (G j x + newtonField z a b x j) * euclideanCoordDeriv k φ x =
        ∫ x in Q, (G k x + newtonField z a b x k) * euclideanCoordDeriv j φ x := by
    intro φ hφ hφc hφQ j k
    have h1 := sgh_curl_G hGrad hφ hφc hφQ j k
    have h2 := sgfield_curl hd ha hb (hφ.of_le (by simp)) hφc hφQ j k
    have hj := hasCompactSupport_euclideanCoordDeriv hφc j
    have hk := hasCompactSupport_euclideanCoordDeriv hφc k
    have cj := (contDiff_euclideanCoordDeriv hφ j).continuous
    have ck := (contDiff_euclideanCoordDeriv hφ k).continuous
    simp only [add_mul]
    rw [integral_add (hGint j _ ck hk) (hFint j _ ck hk), integral_add (hGint k _ cj hj) (hFint k _ cj hj), h1]
    have h3 : ∫ x in Q, (newtonField z a b x j * euclideanCoordDeriv k φ x -
        newtonField z a b x k * euclideanCoordDeriv j φ x) = 0 := h2
    rw [integral_sub (hFint j _ ck hk) (hFint k _ cj hj)] at h3
    linarith
  -- weak divergence of `W`
  have hdivW : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      ∫ x in Q, ∑ k, (G k x + newtonField z a b x k) * euclideanCoordDeriv k φ x = 0 := by
    intro φ hφ hφc hφQ
    have h1 := hdiv φ hφ hφc hφQ
    have h2 := newton_field_weak_divergence hd ha hb (hφ.of_le (by simp)) hφc hφQ
    simp only [sgh_fderiv_ofLp] at h2
    simp only [add_mul, Finset.sum_add_distrib]
    rw [integral_add, h1, h2]
    · ring
    · exact integrable_finsetSum _ fun k _ => hGint k _ (contDiff_euclideanCoordDeriv hφ k).continuous
        (hasCompactSupport_euclideanCoordDeriv hφc k)
    · exact integrable_finsetSum _ fun k _ => hFint k _ (contDiff_euclideanCoordDeriv hφ k).continuous
        (hasCompactSupport_euclideanCoordDeriv hφc k)
  -- the Laplacian
  have hWint : ∀ (k : Fin d) (g : Vec d → ℝ), Continuous g → HasCompactSupport g →
      IntegrableOn (fun x => (G k x + newtonField z a b x k) * g x) Q := fun k g hg hgc => by
    simp only [add_mul]
    exact (hGint k g hg hgc).add (hFint k g hg hgc)
  have hdd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv j ψ) := fun j => contDiff_euclideanCoordDeriv hψ j
  have hdc : ∀ j, HasCompactSupport (euclideanCoordDeriv j ψ) := fun j => hasCompactSupport_euclideanCoordDeriv hc j
  have hdq : ∀ j, tsupport (euclideanCoordDeriv j ψ) ⊆ Q := fun j =>
    (tsupport_euclideanCoordDeriv_subset_tsupport j ψ).trans hQ
  have h2c : ∀ j k, Continuous (euclideanCoordDeriv k (euclideanCoordDeriv j ψ)) := fun j k =>
    (contDiff_euclideanCoordDeriv (hdd j) k).continuous
  have h2s : ∀ j k, HasCompactSupport (euclideanCoordDeriv k (euclideanCoordDeriv j ψ)) := fun j k =>
    hasCompactSupport_euclideanCoordDeriv (hdc j) k
  have hlap : ∀ x, euclideanCoordLaplacian ψ x = ∑ j, euclideanCoordDeriv j (euclideanCoordDeriv j ψ) x := fun x => rfl
  calc ∫ x in Q, (G i x + newtonField z a b x i) * euclideanCoordLaplacian ψ x
      = ∑ j, ∫ x in Q, (G i x + newtonField z a b x i) * euclideanCoordDeriv j (euclideanCoordDeriv j ψ) x := by
        simp only [hlap, Finset.mul_sum]
        exact integral_finsetSum _ fun j _ => hWint i _ (h2c j j) (h2s j j)
    _ = ∑ j, ∫ x in Q, (G j x + newtonField z a b x j) * euclideanCoordDeriv i (euclideanCoordDeriv j ψ) x :=
        Finset.sum_congr rfl fun j _ => hcurl _ (hdd j) (hdc j) (hdq j) i j
    _ = ∑ j, ∫ x in Q, (G j x + newtonField z a b x j) * euclideanCoordDeriv j (euclideanCoordDeriv i ψ) x :=
        Finset.sum_congr rfl fun j _ => by
          rw [show euclideanCoordDeriv i (euclideanCoordDeriv j ψ) = euclideanCoordDeriv j (euclideanCoordDeriv i ψ) from
            euclideanCoordSecondDeriv_comm_fun hψ j i]
    _ = ∫ x in Q, ∑ j, (G j x + newtonField z a b x j) * euclideanCoordDeriv j (euclideanCoordDeriv i ψ) x :=
        (integral_finsetSum _ fun j _ => hWint j _ (h2c i j) (h2s i j)).symm
    _ = 0 := hdivW _ (hdd i) (hdc i) (hdq i)

end IntermittentField
