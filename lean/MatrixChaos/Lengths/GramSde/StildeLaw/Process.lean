module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Lengths.GramSde.StildeLaw.Law
import MatrixChaos.Lengths.GramSde.Stilde.Riemann
import MatrixChaos.Lengths.GramSde.StildeLaw.Adapted
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Law.Distribution
import MatrixChaos.Common.Law.Independence

/-! # The integral process has the increments of the Brownian driver

For `S` a Brownian motion on `𝔭` with increments independent of the past `𝓕_s` and `O` orthogonal, adapted
and continuous, the process `M` of `gram_exists_process` has `M_t - M_s` independent of `𝓕_s` and
distributed as `S_t - S_s` (`sections/06-pf-brownian.tex:47`): the limit of the exact laws of the partition
sums (`gram_sum_identDistrib`, `gram_sum_indep`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 : ℝ}

omit [IsProbabilityMeasure P] in
theorem gram_memLp_increment (hS : IsSlBrownian P S σS2 0) (s t : ℝ≥0) (i j : Fin d) :
    MemLp (fun ω => (S t ω - S s ω) i j) 2 P :=
  (((hS.cov t).1 i j).1).sub (((hS.cov s).1 i j).1)

/-- **The law and independence of the integral process.** -/
theorem gram_exists_process_law (hd : 2 ≤ d) (hS : IsSlBrownian P S σS2 0)
    (hSa : ∀ t, Measurable[𝓕 t] (S t))
    (hind : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
    (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))
    (hOc : ∀ᵐ ω ∂P, Continuous fun t => O t ω) :
    ∃ M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (M t)) ∧ (∀ᵐ ω ∂P, M 0 ω = 0) ∧
      (∀ t, ∃ F, Measurable[𝓕 t] F ∧ (fun ω => M t ω - M 0 ω) =ᵐ[P] F) ∧
      ∀ s t, s ≤ t →
        TendstoInL2 P (fun n : ℕ => fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω)
          atTop (fun ω => M t ω - M s ω) ∧
        Indep (MeasurableSpace.comap (fun ω => M t ω - M s ω) inferInstance) (𝓕 s) P ∧
        IdentDistrib (fun ω => M t ω - M s ω) (fun ω => S t ω - S s ω) P P := by
  have hB : ∀ Λ : ℝ≥0, IsEulerDriver P Λ (1 ^ 2 * ⨆ (i) (j) (k) (l), |isoTensor d σS2 0 i j k l|) S
      (fun _ i j k l => 1 ^ 2 * isoTensor d σS2 0 i j k l) := fun Λ =>
    (funext fun t => funext fun ω => one_smul ℝ (S t ω) : (fun t ω => (1 : ℝ) • S t ω) = S) ▸
      hS.isEulerDriver 1 Λ
  obtain ⟨M, hM, hM0, hL⟩ := gram_exists_process hB hSa hind hOrth hOa hOc
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  refine ⟨M, hM, hM0, fun t => ?_, fun s t hst => ?_⟩
  · refine gram_ae_eq_measurable (𝓕.le t) (A := fun n ω => gramSum S O (gramUnif 0 t (2 ^ n)) (2 ^ n) ω)
      (fun n => ?_) ?_
    · have := gram_measurable_gramSum hSa hOa (gramUnif_mono (s := 0) (t := t) (2 ^ n)) (2 ^ n)
      rwa [gramUnif_last zero_le (by positivity)] at this
    · have := hL 0 t zero_le
      simp only [gramSum_eq_stochSum] at this
      exact this
  have hDm : Measurable fun ω => M t ω - M s ω := (hM t).sub (hM s)
  have hsum (n : ℕ) (ω : Ω) : stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω =
      gramSum S O (gramUnif s t (2 ^ n)) (2 ^ n) ω := gramSum_eq_stochSum S O s t (2 ^ n) ω
  have hlim := hL s t hst
  simp only [hsum] at hlim
  have hτ (n : ℕ) : Monotone (gramUnif s t (2 ^ n)) := gramUnif_mono _
  refine ⟨?_, hlim.indep_comap (𝓕.le s) (fun n => ?_) hDm, ?_⟩
  · simpa only [hsum] using hL s t hst
  · have := gram_sum_indep hd hS hSa hind hOrth hOa (hτ n) (2 ^ n)
    rwa [gramUnif_zero] at this
  · have hconst : TendstoInL2 P (fun _ : ℕ => fun ω => S t ω - S s ω) atTop
        (fun ω => S t ω - S s ω) :=
      ⟨gram_memLp_increment hS s t, fun i j => by simp⟩
    refine hlim.identDistrib hconst fun n => ?_
    have := gram_sum_identDistrib hd hS hSa hind hOrth hOa (hτ n) (2 ^ n)
    rwa [gramUnif_zero, gramUnif_last hst (by positivity)] at this

end MatrixChaos
