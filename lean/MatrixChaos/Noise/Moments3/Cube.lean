module

public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Noise.Moments3.Core
import MatrixChaos.Noise.Moments.Scale
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Separable.ContVersion.Noise
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! The `p`-th moment of a spatial pairing over a cube, after the split time `s`
(`sections/10-pf-noise.tex:44–49`, Step 3). -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Step 3 of the proof of Theorem 4.6 (the noise CLT): for `p ∈ (2, 3]` with
`a_E p / 2 < 2 d` and a bounded Borel set `A`, the `p`-th moment of
`⟨Φ 1_Q, E_{s+u} - E_s⟩`, `Q := {x : e^s (x - x₀) ∈ A}`, is at most
`C ‖Φ‖_∞^p ρ_{s+u}^p exp(½ (γ b p (p - 2) - p d) s)`, with `C` independent of `s, u, x₀, Φ`. -/
theorem integral_abs_funPairing_cube_rpow_le (hd : 2 ≤ d)
    (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀) (hk : SatisfiesK2 k₀ 1 φ) {β γ : ℝ}
    (hγ : β ^ 2 = γ) (hdγ : (d : ℝ) ≤ γ) (hE : IsJointVersion hX β E)
    {p : ℝ} (hp2 : 2 < p) (hp3 : p ≤ 3) (hsub : energyExponent d (1 / 2) β * (p / 2) < 2 * d)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s u : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d))
      {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}, Measurable Φ →
      ∀ {F : ℝ}, (∀ x, frobNorm (Φ x) ≤ F) →
      (∀ x, x ∉ (fun x => Real.exp (s : ℝ) • (x - x₀)) ⁻¹' A → Φ x = 0) →
      Integrable (fun ω => |funPairing Φ (fun x => E (s + u) ω x - E s ω x)| ^ p) P ∧
      ∫ ω, |funPairing Φ (fun x => E (s + u) ω x - E s ω x)| ^ p ∂P ≤
        C * F ^ p * noiseRho d γ (s + u) ^ p *
          Real.exp ((γ * tensorB d (1 / 2) * p * (p - 2) - p * d) * s / 2) := by
  have hk1 := SatisfiesK2.satisfiesK1 hd hk
  obtain ⟨Y, hYm, -, -, hYe⟩ := Separable.exists_jointMeasurable_noise_version hX hk1.1
  have hm (t : ℝ≥0) : Measurable (Function.uncurry (Y t)) :=
    hYm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have he (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x :=
    (hYe x).mono fun ω h => h t
  obtain ⟨C, hC, hcore⟩ := noise_cube_core hd hX hk hγ hdγ hE hm he hp2 hp3 hsub hA hAb
  refine ⟨C, hC, fun s u x₀ Φ hΦm F hΦ hΦ0 => ?_⟩
  have hF0 : 0 ≤ F := (frobNorm_nonneg _).trans (hΦ 0)
  have hρ (t : ℝ≥0) : 0 ≤ noiseRho d γ t := by
    unfold noiseRho
    split
    · exact Real.sqrt_nonneg _
    · exact Real.exp_nonneg _
  by_cases hst : s + u = 0
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hst
    have h0 (ω : Ω) : funPairing Φ (fun x => E (0 + 0) ω x - E 0 ω x) = 0 := by
      simp [funPairing, frob]
    have hp0 : p ≠ 0 := by linarith
    simp only [h0, abs_zero, Real.zero_rpow hp0, integral_zero]
    have := hρ (0 + 0)
    exact ⟨integrable_zero _ _ _, by positivity⟩
  obtain ⟨hI, hle⟩ := hcore s u x₀ hΦm hΦ hΦ0
  refine ⟨hI, hle.trans ?_⟩
  have ht : 0 < s + u := pos_iff_ne_zero.2 hst
  have hρt : 0 < noiseRho d γ (s + u) := by
    unfold noiseRho
    split
    · exact Real.sqrt_pos.2 (NNReal.coe_pos.2 ht)
    · exact Real.exp_pos _
  have hscale := noiseCube_scale_le (d := d) (γ := γ) (p := p) (by linarith) (s := s) (t := s + u) le_self_add ht
  rw [add_tsub_cancel_left] at hscale
  have hid : Real.exp ((2 * γ * chatAExp d p / p - 2 * d) * s) * noiseRho d γ u ^ 2 =
      (Real.exp ((2 * γ * chatAExp d p / p - 2 * d) * s) *
        (noiseRho d γ u / noiseRho d γ (s + u)) ^ 2) * noiseRho d γ (s + u) ^ 2 := by
    field_simp
  rw [hid, Real.mul_rpow (by positivity) (by positivity),
    show noiseRho d γ (s + u) ^ 2 = noiseRho d γ (s + u) ^ (2 : ℝ) from (Real.rpow_two _).symm,
    ← Real.rpow_mul hρt.le, show 2 * (p / 2) = p by ring]
  have : 0 ≤ C * F ^ p := mul_nonneg hC (Real.rpow_nonneg hF0 _)
  calc _ ≤ C * F ^ p * (Real.exp ((γ * tensorB d (1 / 2) * p * (p - 2) - p * d) * s / 2) *
        noiseRho d γ (s + u) ^ p) := by gcongr
    _ = _ := by ring

end MatrixChaos.Noise
