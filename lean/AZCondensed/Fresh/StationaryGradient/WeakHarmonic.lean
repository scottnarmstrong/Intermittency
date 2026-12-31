module

public import Homogenization.Sobolev.WeakDerivatives
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl

/-! # Harmonicity of the difference of two weak gradients -/

public section

open MeasureTheory Homogenization Set
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector

namespace AZCondensed

variable {d : ℕ}

/-- Weak gradients have commuting distributional coordinate derivatives. -/
theorem stationary_weakGradient_curl_pairing {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : HasWeakGradientOn univ u G) (i k : Fin d)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, G x i * euclideanCoordDeriv k φ x) =
      ∫ x, G x k * euclideanCoordDeriv i φ x := by
  have h₁ := hu i (euclideanCoordDeriv k φ) (contDiff_euclideanCoordDeriv hφ k)
    (hasCompactSupport_euclideanCoordDeriv hφc k) (subset_univ _)
  have h₂ := hu k (euclideanCoordDeriv i φ) (contDiff_euclideanCoordDeriv hφ i)
    (hasCompactSupport_euclideanCoordDeriv hφc i) (subset_univ _)
  rw [Measure.restrict_univ] at h₁ h₂
  apply neg_injective
  rw [← h₁, ← h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    congrArg (u x * ·) (euclideanCoordSecondDeriv_comm hφ k i x))

/-- The components of the difference of two locally integrable weak gradients with the
same weak divergence are weakly harmonic. -/
theorem weakGradient_sub_isWeaklyHarmonic
    {u v : Vec d → ℝ} {G H : Vec d → Vec d}
    (hG : ∀ i, LocallyIntegrable (fun x ↦ G x i) volume)
    (hH : ∀ i, LocallyIntegrable (fun x ↦ H x i) volume)
    (hu : HasWeakGradientOn univ u G) (hv : HasWeakGradientOn univ v H)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, vecDot (euclideanGradient φ x) (G x)) =
        ∫ x, vecDot (euclideanGradient φ x) (H x)) (i : Fin d) :
    IsWeaklyHarmonicOn univ (fun x ↦ G x i - H x i) := by
  intro φ hφ hφc _
  rw [Measure.restrict_univ]
  let F := fun x ↦ G x - H x
  have hF (j : Fin d) : LocallyIntegrable (fun x ↦ F x j) volume :=
    (hG j).sub (hH j)
  have hint {g : Vec d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
      {K : Vec d → Vec d} (hK : ∀ j, LocallyIntegrable (fun x ↦ K x j) volume)
      (j : Fin d) : Integrable (fun x ↦ K x j * g x) volume :=
    (hK j).integrable_smul_right_of_hasCompactSupport hg hgc
  have hc k := contDiff_euclideanCoordDeriv hφ k
  have hcc k := hasCompactSupport_euclideanCoordDeriv hφc k
  have hc₂ k l : Continuous (euclideanCoordSecondDeriv k l φ) :=
    (contDiff_euclideanCoordDeriv (hc k) l).continuous
  have hcc₂ k l : HasCompactSupport (euclideanCoordSecondDeriv k l φ) :=
    hasCompactSupport_euclideanCoordDeriv (hcc k) l
  have hpair (k : Fin d) :
      (∫ x, F x i * euclideanCoordSecondDeriv k k φ x) =
        ∫ x, F x k * euclideanCoordSecondDeriv i k φ x := by
    have e₁ := stationary_weakGradient_curl_pairing hu i k (hc k) (hcc k)
    have e₂ := stationary_weakGradient_curl_pairing hv i k (hc k) (hcc k)
    have hsplit (a b c : Fin d) :
        (∫ x, F x a * euclideanCoordSecondDeriv b c φ x) =
          (∫ x, G x a * euclideanCoordSecondDeriv b c φ x) -
          ∫ x, H x a * euclideanCoordSecondDeriv b c φ x := by
      simp only [F, Pi.sub_apply, sub_mul]
      exact integral_sub (hint (hc₂ b c) (hcc₂ b c) hG a)
        (hint (hc₂ b c) (hcc₂ b c) hH a)
    rw [hsplit, hsplit]
    change (∫ x, G x i * euclideanCoordSecondDeriv k k φ x) =
      ∫ x, G x k * euclideanCoordSecondDeriv k i φ x at e₁
    change (∫ x, H x i * euclideanCoordSecondDeriv k k φ x) =
      ∫ x, H x k * euclideanCoordSecondDeriv k i φ x at e₂
    rw [e₁, e₂, euclideanCoordSecondDeriv_comm_fun hφ k i]
  have hsum (K : Vec d → Vec d)
      (hK : ∀ j, LocallyIntegrable (fun x ↦ K x j) volume) :
      (∫ x, vecDot (euclideanGradient (euclideanCoordDeriv i φ) x) (K x)) =
        ∑ k : Fin d, ∫ x, K x k * euclideanCoordSecondDeriv i k φ x := by
    have heq : ∀ x, vecDot (euclideanGradient (euclideanCoordDeriv i φ) x) (K x) =
        ∑ k : Fin d, K x k * euclideanCoordSecondDeriv i k φ x := by
      intro x
      simp only [vecDot, euclideanGradient, euclideanCoordSecondDeriv, euclideanCoordDeriv, mul_comm]
    simp only [heq]
    exact integral_finsetSum _ fun k _ ↦ hint (hc₂ i k) (hcc₂ i k) hK k
  have hz := hdiv (euclideanCoordDeriv i φ) (hc i) (hcc i)
  rw [hsum G hG, hsum H hH] at hz
  change (∫ x, F x i * euclideanCoordLaplacian φ x) = 0
  simp only [euclideanCoordLaplacian, Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ ↦ hint (hc₂ k k) (hcc₂ k k) hF i)]
  simp_rw [hpair]
  have hs (k : Fin d) :
      (∫ x, F x k * euclideanCoordSecondDeriv i k φ x) =
        (∫ x, G x k * euclideanCoordSecondDeriv i k φ x) -
        ∫ x, H x k * euclideanCoordSecondDeriv i k φ x := by
    simp only [F, Pi.sub_apply, sub_mul]
    exact integral_sub (hint (hc₂ i k) (hcc₂ i k) hG k)
      (hint (hc₂ i k) (hcc₂ i k) hH k)
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, hz, sub_self]

/-- Every annular radial mollifier reproduces a continuous weakly harmonic function
on the entire space. -/
theorem weakHarmonic_mollify_eq {m : ℕ} {u : Vec (m + 1) → ℝ}
    (hu : Continuous u) (hh : IsWeaklyHarmonicOn univ u) {r : ℝ} (hr : 0 < r)
    (x : Vec (m + 1)) :
    mollify m r u x = u x := by
  by_contra hn
  let ε := |mollify m r u x - u x| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hu.continuousAt ε hε
  have h := abs_mollify_sub_le (m := m) (half_pos hδ) hu (y := x) (η := ε)
    (fun y hy ↦ by
      have hy' := (mem_euclideanClosedBall_iff_euclideanNorm_le (half_pos hδ).le).mp hy
      have hd : dist y x < δ := by
        rw [dist_eq_norm]
        exact lt_of_le_of_lt (le_trans (norm_le_euclideanNorm _) hy') (by linarith)
      exact le_of_lt (by simpa [Real.dist_eq] using hball hd))
  rw [← mollify_eq_mollify_of_isWeaklyHarmonicOn hu.locallyIntegrable hh hr (half_pos hδ)
    (subset_univ _)] at h
  dsimp [ε] at h hε
  linarith

end AZCondensed
