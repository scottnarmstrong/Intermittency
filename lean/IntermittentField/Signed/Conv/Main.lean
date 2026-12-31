module

public import IntermittentField.Signed.Conv.AeMeas
public import IntermittentField.Signed.Conv.Finite
public import IntermittentField.Frozen.signedGradient_rate
public import IntermittentField.Inviscid.Balance.Event.Defs
import MatrixChaos.Common.Sobolev.Basic.Dual

/-!
# Almost sure `H^{-s}` convergence of `𝟙_D J^ν_0` along `ν_n = σ₀ 2^{-n}`

`sections/07-inviscid.tex:170-172, 209-213`. For `s_j = γ/2 + 1/(j+1)` `signedGradient_rate` (`p = 1`) gives
`E ‖L^{ν_n} − L⁰‖_{H^{-s_j}} ≤ C (ν_n/σ₀)^c = C (2^{-c})^n`, summable; Borel–Cantelli (`sgconv_ae_tendsto_zero`) gives
a.s. convergence for every `j`, hence (`sobolevNegNorm_mono`) for every `s > γ/2`; finiteness of `‖L⁰‖_{H^{-s}}`
follows from the triangle inequality and `sgconv_norm_visc_ne_top`.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- **A.s. `H^{-s}` convergence** (07:170-172, 209-213): for `γ ≤ γ_A`, a rotation-invariant shell model and
any limit `σ₀` of `σ̄₀(ν)`, almost surely, for every `s > γ/2`, `‖𝟙_D J⁰_0‖_{H^{-s}} < ⊤` and
`‖𝟙_D J^{ν_n}_0 − 𝟙_D J⁰_0‖_{H^{-s}} → 0` along `ν_n = 2^{-n} σ₀` (`ivbalNu`). -/
theorem sgconv_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ σ₀ : {v : ℝ // 0 < v}, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ s : ℝ, γ / 2 < s →
        MatrixChaos.sobolevNegNorm s (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ)) ≠ ⊤ ∧
        Tendsto (fun n : ℕ ↦ MatrixChaos.sobolevNegNorm s (fun Φ ↦
          MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
            (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (ivbalNu σ₀ n).2 0 ω) (WithLp.ofLp x)) -
          signedGradientPairing ω (MatrixChaos.testMatrix Φ))) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, hrate⟩ := signedGradient_rate d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hrep⟩ := sgrep_ae_tendsto d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot σ₀ hσ ↦ ?_⟩
  have hr := hrep γ hγ (hle.trans (min_le_right _ _)) M hM hrot
  let sj : ℕ → ℝ := fun j ↦ γ / 2 + 1 / ((j : ℝ) + 1)
  have hsj : ∀ j, γ / 2 < sj j := fun j ↦ by
    simp only [sj]; have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  choose c C hc hbd using fun j ↦ hrate γ hγ (hle.trans (min_le_left _ _)) (sj j) (hsj j) 1 le_rfl
  let X : ℕ → ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun j n ω ↦ MatrixChaos.sobolevNegNorm (sj j) (fun Φ ↦
    MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (ivbalNu σ₀ n).2 0 ω) (WithLp.ofLp x)) -
    signedGradientPairing ω (MatrixChaos.testMatrix Φ))
  have hnu : ∀ n : ℕ, (ivbalNu σ₀ n).1 / σ₀.1 = (1 / 2) ^ n := fun n ↦ by
    have := σ₀.2.ne'
    simp only [ivbalNu]; rw [one_div, inv_pow]; field_simp
  have hzero : ∀ j, ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ X j n ω) atTop (𝓝 0) := fun j ↦ by
    have hr12 : ENNReal.ofReal ((1 / 2 : ℝ) ^ c j) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (hc j)
    refine sgconv_ae_tendsto_zero (fun n ↦ sgconv_aemeasurable_of_tendsto hr (sj j) (ivbalNu σ₀ n))
      (C := ENNReal.ofReal (C j)) ENNReal.ofReal_ne_top hr12 fun n ↦ ?_
    have h := hbd j M hM hrot σ₀.1 hσ (ivbalNu σ₀ n) (div_le_self σ₀.2.le (one_le_pow₀ (by norm_num)))
    simp only [ENNReal.rpow_one, div_one] at h
    refine h.trans (le_of_eq ?_)
    have e : ((1 / 2 : ℝ) ^ n) ^ c j = ((1 / 2 : ℝ) ^ c j) ^ n := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    rw [hnu, e, ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity), mul_comm]
  filter_upwards [ae_all_iff.2 hzero] with ω hω s hs
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
  have hle' : sj j ≤ s := by simp only [sj]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ MatrixChaos.sobolevNegNorm s (fun Φ ↦
      MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (ivbalNu σ₀ n).2 0 ω) (WithLp.ofLp x)) -
      signedGradientPairing ω (MatrixChaos.testMatrix Φ))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω j) (fun _ ↦ zero_le)
      fun n ↦ MatrixChaos.sobolevNegNorm_mono hle' _
  refine ⟨?_, hlim⟩
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hs0 : 0 ≤ s := by linarith [hγ]
  have e : (fun Φ ↦ signedGradientPairing ω (MatrixChaos.testMatrix Φ)) =
      (fun Φ ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (ivbalNu σ₀ n).2 0 ω) (WithLp.ofLp x))) +
      fun Φ ↦ -(MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
        (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (ivbalNu σ₀ n).2 0 ω) (WithLp.ofLp x)) -
        signedGradientPairing ω (MatrixChaos.testMatrix Φ)) := by
    funext Φ; simp
  rw [e]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨sgconv_norm_visc_ne_top hs0 (ivbalNu σ₀ n).2 ω, ?_⟩)
    (MatrixChaos.sobolevNegNorm_add_le s _ _)
  rw [sgconv_norm_neg]
  exact hn.ne

end IntermittentField
