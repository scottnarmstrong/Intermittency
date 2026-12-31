module

public import MatrixChaos.Spectra.Flow
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import MatrixChaos.Lengths.GramSde.StildeLaw.Indep

/-! # Gaussian marginals and stationary independent increments determine the QR process law -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y Z : ℝ≥0 → Ω → Fin d → ℝ}
  {m : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}

/-- The one-time Gaussian laws, with their means and covariances, suffice for an adapted,
continuous process with stationary increments independent of the past. -/
theorem isDriftedBrownian_of_gaussianMarginals
    {𝓕 : Filtration ℝ≥0 mΩ} (hY : ∀ t, Measurable[𝓕 t] (Y t))
    (hind : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance) (𝓕 s) P)
    (hstat : ∀ s t : ℝ≥0, s ≤ t → IdentDistrib (fun ω => Y t ω - Y s ω) (Y (t - s)) P P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => Y t ω)
    (hG : ∀ t, HasGaussianLaw (Y t) P)
    (hm : ∀ t i, ∫ ω, Y t ω i ∂P = t * m i)
    (hS : ∀ t i j, cov[fun ω => Y t ω i, fun ω => Y t ω j; P] = t * S i j) :
    IsDriftedBrownian Y m S P := by
  have hLp (t : ℝ≥0) (i : Fin d) : MemLp (fun ω => Y t ω i) 2 P := ((hG t).eval i).memLp_two
  have h0 (i : Fin d) : ∀ᵐ ω ∂P, Y 0 ω i = 0 := by
    have hz : (∫ ω, Y 0 ω i * Y 0 ω i ∂P) = 0 := by
      have h := hS 0 i i
      simpa only [covariance_eq_sub (hLp 0 i) (hLp 0 i), hm, NNReal.coe_zero, zero_mul,
        sub_zero, Pi.mul_apply] using h
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (Y 0 ω i))
      ((hLp 0 i).integrable_mul (hLp 0 i))).mp hz] with ω hω
    exact (mul_eq_zero.mp hω).elim id id
  have hbot : ∀ᵐ ω ∂P, Y (⊥ : ℝ≥0) ω = 0 :=
    (ae_all_iff.mpr h0).mono fun _ h => funext h
  have hproc := (gram_hasIndepIncrements_of_past hY hind).isGaussianProcess hG hbot
  refine ⟨hproc.of_isGaussianProcess (fun p => ?_), hm, ?_, hcont⟩
  · exact ⟨{p.1}, (ContinuousLinearMap.proj p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({p.1} : Finset ℝ≥0) =>
        Fin d → ℝ) ⟨p.1, Finset.mem_singleton_self _⟩), fun _ => rfl⟩
  · have hc (s t : ℝ≥0) (i j : Fin d) (hst : s ≤ t) :
        cov[fun ω => Y s ω i, fun ω => Y t ω j; P] = s * S i j := by
      let U := fun ω => Y s ω i
      let V := fun ω => Y s ω j
      let W := fun ω => (Y t ω - Y s ω) j
      have hW : MemLp W 2 P := (hstat s t hst).symm.comp (measurable_pi_apply j) |>.memLp_snd
        (hLp (t - s) j)
      have hWm : Measurable[MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance] W :=
        (measurable_pi_apply j).comp (Measurable.of_comap_le le_rfl)
      have hUm : Measurable[𝓕 s] U := (measurable_pi_apply i).comp (hY s)
      have hi : IndepFun U W P := indep_of_indep_of_le_left
        (indep_of_indep_of_le_left (hind s t hst) hWm.comap_le).symm hUm.comap_le
      have he : (fun ω => Y t ω j) = V + W := by
        funext ω
        change Y t ω j = Y s ω j + (Y t ω j - Y s ω j)
        abel
      rw [he, covariance_add_right (hLp s i) (hLp s j) hW,
        hi.covariance_eq_zero (hLp s i) hW, add_zero]
      exact hS s i j
    intro s t i j
    have hcov : cov[fun ω => Y s ω i, fun ω => Y t ω j; P] = (min s t : ℝ≥0) * S i j := by
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst]
        exact hc s t i j hst
      · have hsym : S j i = S i j := by
          have he := (hS 1 j i).symm.trans
            ((covariance_comm (X := fun ω => Y 1 ω j) (Y := fun ω => Y 1 ω i)).trans (hS 1 i j))
          simpa only [NNReal.coe_one, one_mul] using he
        rw [min_eq_right hts, covariance_comm, hc t s j i hts, hsym]
    simpa only [covariance, hm] using hcov


omit [IsProbabilityMeasure P] in
/-- A process with the same trajectory law as a drifted Brownian motion is itself
a drifted Brownian motion if its paths are almost surely continuous. -/
theorem isDriftedBrownian_of_identDistrib_process
    (h : IdentDistrib (fun ω t => Y t ω) (fun ω t => Z t ω) P P)
    (hY : IsDriftedBrownian Y m S P) (hZ : ∀ᵐ ω ∂P, Continuous fun t => Z t ω) :
    IsDriftedBrownian Z m S P := by
  refine ⟨⟨fun I => ?_⟩, fun t i => ?_, fun s t i j => ?_, hZ⟩
  · let f (z : ℝ≥0 → Fin d → ℝ) (p : I) := z p.1.1 p.1.2
    have hf : Measurable f := Measurable.of_eval fun p =>
      (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
    have h' := h.comp hf
    exact ⟨h'.aemeasurable_snd, h'.map_eq ▸ (hY.1.hasGaussianLaw I).isGaussian_map⟩
  · exact (((h.comp (measurable_pi_apply t)).comp (measurable_pi_apply i)).integral_eq).symm.trans
      (hY.2.1 t i)
  · let f (z : ℝ≥0 → Fin d → ℝ) := (z s i - s * m i) * (z t j - t * m j)
    have hi : Measurable (fun z : ℝ≥0 → Fin d → ℝ => z s i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply s)
    have hj : Measurable (fun z : ℝ≥0 → Fin d → ℝ => z t j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply t)
    have hf : Measurable f := (hi.sub_const _).mul (hj.sub_const _)
    exact (h.comp hf).integral_eq.symm.trans (hY.2.2.1 s t i j)

end MatrixChaos
