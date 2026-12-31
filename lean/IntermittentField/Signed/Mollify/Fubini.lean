module

public import IntermittentField.Signed.Mollify.Apply
import IntermittentField.Signed.Mollify.Conv
import IntermittentField.Signed.Mollify.Decay
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Group.Integral

/-!
# `T(S_ε h) = ∫ T(ρ_ε(x - ·)) h(x) dx`

`sections/07-inviscid.tex:219-225`: for a bounded functional `T` on `H^s` test functions in `O` and a continuous
compactly supported `h` whose `ε`-neighbourhood lies in `O`, the mollification `S_ε h` is a test function in `O` and
`T(S_ε h) = ∫ T(ρ_ε(x - ·)) h(x) dx`. The proof writes `T` as `Re ∫ conj Z · J^s` (`sgmol_riesz`), uses
`𝓕(ρ_ε * h) = 𝓕ρ_ε 𝓕h` and the self-adjointness `∫ 𝓕h · F = ∫ h · 𝓕F` of the Fourier transform; evenness of `ρ`
identifies `Re 𝓕F(x)` with `T(ρ_ε(x - ·))`.
-/

public section

namespace IntermittentField

open MeasureTheory Metric FourierTransform
open scoped Convolution Pointwise

variable {d : ℕ}

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `S_ε h` is a test function in `O` for continuous compactly supported `h` with `B(x, ε) ⊆ O` on `tsupport h`. -/
theorem sgmolS_mem {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ ball 0 1)
    {ε : ℝ} (hε : 0 < ε) {O : Set E} {h : E → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hhO : ∀ x ∈ tsupport h, ball x ε ⊆ O) : sgmolS ρ ε h ∈ SgmolTest O := by
  have hκc := sgmolRho_hasCompactSupport hsupp hε
  have hfun : sgmolS ρ ε h = sgmolRho ρ ε ⋆[mulℝ] h := funext (sgmolS_apply_eq_convolution ρ ε h)
  rw [hfun]
  refine ⟨hκc.contDiff_convolution_left mulℝ (sgmolRho_contDiff hρ ε)
    (hh.locallyIntegrable), hκc.convolution mulℝ hc, ?_⟩
  have hK : IsCompact (tsupport (sgmolRho ρ ε) + tsupport h) := hκc.isCompact.add hc.isCompact
  have hsub : tsupport (sgmolRho ρ ε ⋆[mulℝ] h) ⊆ tsupport (sgmolRho ρ ε) + tsupport h :=
    closure_minimal ((support_convolution_subset mulℝ).trans
      (Set.add_subset_add subset_closure subset_closure)) hK.isClosed
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := hsub hz
  apply hhO b hb
  have := tsupport_sgmolRho_subset hsupp hε ha
  rw [mem_ball_zero_iff] at this
  rw [mem_ball, dist_eq_norm]
  simpa using this

/-- **`T(S_ε h) = ∫ T(ρ_ε(x - ·)) h(x) dx`** (07:219-225), for `ρ` even. -/
theorem sgmol_apply_sgmolS {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (heven : ∀ x, ρ (-x) = ρ x)
    (hsupp : tsupport ρ ⊆ ball 0 1) {s : ℝ} {O : Set E} {T : (E → ℝ) → ℝ} (hT : SgmolBounded s O T)
    {ε : ℝ} (hε : 0 < ε) {h : E → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hhO : ∀ x ∈ tsupport h, ball x ε ⊆ O) :
    T (sgmolS ρ ε h) = ∫ x, T (fun y ↦ sgmolRho ρ ε (x - y)) * h x := by
  obtain ⟨Z, hZ, hrep⟩ := sgmol_riesz hT
  have hκ := sgmolRho_contDiff hρ ε
  have hκc := sgmolRho_hasCompactSupport hsupp hε
  have he := sgmolRho_even heven ε
  set F : E → ℂ := fun ξ ↦ starRingEnd ℂ (Z ξ) * sgmolJ s (sgmolRho ρ ε) ξ with hF
  have hhI : Integrable h := hh.integrable_of_hasCompactSupport hc
  have hκI : Integrable (sgmolRho ρ ε) := hκ.continuous.integrable_of_hasCompactSupport hκc
  have hF0 : Integrable F volume := by
    have hZc : MemLp (fun ξ ↦ starRingEnd ℂ (Z ξ)) 2 volume := hZ.star
    have := hZc.integrable_mul (sgmol_memLp_fourier hκ hκc 0 s)
    refine this.congr (.of_forall fun ξ ↦ ?_)
    simp [hF, sgmolJ]
  have hFc : Continuous (𝓕 F) :=
    (Real.contDiff_fourier (N := (⊤ : ℕ∞)) fun n _ ↦ sgmol_moments hκ hκc hZ s n).continuous
  -- the Fourier transform of `S_ε h`
  have hconv : ∀ ξ, 𝓕 (fun x ↦ ((sgmolS ρ ε h x : ℝ) : ℂ)) ξ =
      𝓕 (fun x ↦ (sgmolRho ρ ε x : ℂ)) ξ * 𝓕 (fun x ↦ (h x : ℂ)) ξ := by
    intro ξ
    have e : (fun x ↦ ((sgmolS ρ ε h x : ℝ) : ℂ)) =
        (fun x : E ↦ (sgmolRho ρ ε x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ (h x : ℂ)) := by
      funext x
      rw [sgmolS_apply_eq_convolution, convolution_def, convolution_def, ← integral_complex_ofReal]
      simp
    rw [e]
    exact Real.fourier_mul_convolution_eq hκI.ofReal hhI.ofReal ξ
  have hmem := sgmolS_mem hρ hsupp hε hh hc hhO
  rw [hrep _ hmem]
  have h1 : (∫ ξ, starRingEnd ℂ (Z ξ) * sgmolJ s (sgmolS ρ ε h) ξ) = ∫ ξ, 𝓕 (fun x ↦ (h x : ℂ)) ξ • F ξ := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [sgmolJ, hconv, hF, smul_eq_mul]
    ring
  have h2 : (∫ ξ, 𝓕 (fun x ↦ (h x : ℂ)) ξ • F ξ) = ∫ x, (h x : ℂ) • 𝓕 F x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner (f := fun x ↦ (h x : ℂ)) (g := F) hhI.ofReal hF0
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, innerₗ_apply_apply, real_inner_comm] using this
  have hint : Integrable (fun x ↦ (h x : ℂ) • 𝓕 F x) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_ofReal.comp hh).smul hFc
    · exact (hc.comp_left Complex.ofReal_zero).smul_right
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [h1, h2, ← hre]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  show (((h x : ℝ) : ℂ) • 𝓕 F x).re = T (fun y ↦ sgmolRho ρ ε (x - y)) * h x
  by_cases hx : h x = 0
  · simp [hx]
  · have hxs : x ∈ tsupport h := subset_tsupport _ hx
    rw [sgmol_apply_eq he hrep (sgmolRho_shift_mem hρ hsupp hε (hhO x hxs))]
    rw [smul_eq_mul, Complex.re_ofReal_mul, mul_comm]

end IntermittentField
