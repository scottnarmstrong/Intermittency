module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Common.DiscreteMart.BDG
import MatrixChaos.Common.Euler.MomentsQ.Limit

/-! Discrete BDG and Fatou for finite martingale approximations of a noise pairing. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Noise

/-- A limit in measure of finite martingale sums inherits a uniform BDG moment
estimate when the sums of the predictable bounds are bounded uniformly. -/
theorem exists_integral_abs_rpow_noiseLimit_le {p K : ℝ} (hp : 2 ≤ p) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : ℕ → ℕ) (𝓕 : ℕ → Filtration ℕ mΩ)
      (ξ v : ℕ → ℕ → Ω → ℝ) (J : Ω → ℝ), AEStronglyMeasurable J P →
      (∀ n j, StronglyMeasurable[𝓕 n (j + 1)] (ξ n j)) →
      (∀ n j, StronglyMeasurable[𝓕 n j] (v n j)) →
      (∀ n j, MemLp (ξ n j) (ENNReal.ofReal p) P) →
      (∀ n j, MemLp (v n j) (ENNReal.ofReal (p / 2)) P) →
      (∀ n j ω, 0 ≤ v n j ω) →
      (∀ n j, P[ξ n j | 𝓕 n j] =ᵐ[P] 0) →
      (∀ n j, P[fun ω => ξ n j ω ^ 2 | 𝓕 n j] ≤ᵐ[P] v n j) →
      (∀ n j, P[fun ω => |ξ n j ω| ^ p | 𝓕 n j] ≤ᵐ[P] fun ω => K * v n j ω ^ (p / 2)) →
      TendstoInMeasure P (fun n ω => ∑ j ∈ Finset.range (N n), ξ n j ω) atTop J →
      ∀ D : ℝ, (∀ n, (∑ j ∈ Finset.range (N n), (∫ ω, v n j ω ^ (p / 2) ∂P) ^ (2 / p)) ≤ D) →
      Integrable (fun ω => |J ω| ^ p) P ∧ (∫ ω, |J ω| ^ p ∂P) ≤ C * D ^ (p / 2) := by
  obtain ⟨C, hC, hBDG⟩ := integral_abs_sum_rpow_le_of_condMoments hp hK
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ P _ N 𝓕 ξ v J hJ hξm hvm hξLp hvLp hv0 hc h₂ hₚ hlim D hD
  let S (n : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (N n), ξ n j ω
  let f (n : ℕ) (ω : Ω) := |S n ω| ^ p
  have hp0 : 0 ≤ p := by linarith
  have hS (n : ℕ) : MemLp (S n) (ENNReal.ofReal p) P :=
    memLp_finsetSum _ (fun j _ => hξLp n j)
  have hf (n : ℕ) : Integrable (f n) P := by
    simpa only [f, Real.norm_eq_abs, ENNReal.toReal_ofReal hp0] using (hS n).integrable_norm_rpow'
  have hb (n : ℕ) : (∫ ω, f n ω ∂P) ≤ C * D ^ (p / 2) :=
    (hBDG P (𝓕 n) (ξ n) (v n) (hξm n) (hvm n) (hξLp n) (hvLp n)
      (hv0 n) (hc n) (h₂ n) (hₚ n) (N n)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg
          (integral_nonneg fun ω => Real.rpow_nonneg (hv0 n j ω) _) _) (hD n) (by linarith)) hC)
  obtain ⟨ν, _, hν⟩ := hlim.exists_seq_tendsto_ae
  let g (ω : Ω) := |J ω| ^ p
  have hcont : Continuous fun x : ℝ => |x| ^ p := (Real.continuous_rpow_const hp0).comp continuous_abs
  have hg : AEStronglyMeasurable g P := hcont.comp_aestronglyMeasurable hJ
  exact integrable_integral_le_of_ae_tendsto (fun n => hf (ν n))
    (fun n => .of_forall fun ω => Real.rpow_nonneg (abs_nonneg (S (ν n) ω)) _) hg
    (.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (J ω)) _)
    (hν.mono fun ω hω => (hcont.tendsto _).comp hω)
    (fun n => hb (ν n)) tendsto_const_nhds

end MatrixChaos.Noise
