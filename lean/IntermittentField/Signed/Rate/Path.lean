module

public import IntermittentField.Signed.Dual.Compare
public import IntermittentField.Signed.Rep.Sub
public import IntermittentField.Inviscid.Balance.Lp.Diff
import IntermittentField.Inviscid.Negative.Path.Cauchy
import IntermittentField.Inviscid.Negative.Path.Solution
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.PreA.Affine

/-!
# Step 2 of the proof of (e.A.signed), pathwise

`sections/07-inviscid.tex:164-172`. For `0 < μ, ν`, `s = s₁ + θ(1 - s₁)` and `ω` with `K_{a,ν}, K_{a,μ} < ∞`:
`‖𝟙_D J^ν_0 - 𝟙_D J^μ_0‖_{H^{-s}} ≤ K₀ (ρ_ν + ρ_μ)^{1-θ} Δ^θ`, where `ρ_ν = K_{a,ν}^{1/2} R_ν` (`ivbalRoot`) and
`Δ = ∑_k ‖u^ν_0[e_k] - u^μ_0[e_k]‖_{L^∞(D)}`. The entries of the difference field are bounded in SS's Bessel carrier
by `ivneg_cauchy` (through the representation `sgrep_sub`) and converted by `sgdual_le_of_hasSobolevNormLE`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `Δ = ∑_k ‖u^ν_0[e_k] - u^μ_0[e_k]‖_{L^∞(D)}`. -/
@[expose] noncomputable def sgrate_diff [NeZero d] (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    ℝ≥0∞ :=
  ∑ k, ivbalDiff ν μ ω (Pi.single k 1)

theorem sgrate_diff_ne_top [NeZero d] (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    sgrate_diff ν μ ω ≠ ⊤ :=
  (ENNReal.sum_ne_top).2 fun k _ ↦ ivbalDiff_ne_top ν μ ω (Pi.single k 1)

/-- **Step 2, pathwise** (07:164-172): `‖𝟙_D J^ν_0 - 𝟙_D J^μ_0‖_{H^{-s}} ≤ K₀ (ρ_ν + ρ_μ)^{1-θ} Δ^θ`. -/
theorem sgrate_path [NeZero d] {s₁ s a θ : ℝ} (hs₁ : 0 < s₁) (hs₁1 : s₁ < 1) (ha : a < 2 * s₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hs : s = s₁ + θ * (1 - s₁)) (hs0 : 0 ≤ s) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (M : ABKModel d) (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d),
      ivcoarse_K M a ν ω ≠ ⊤ → ivcoarse_K M a μ ω ≠ ⊤ →
      MatrixChaos.sobolevNegNorm s (fun Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x))) ≤
      ENNReal.ofReal (K₀ * (ivbalRoot M a ν ω + ivbalRoot M a μ ω) ^ (1 - θ) *
        (sgrate_diff ν μ ω).toReal ^ θ) := by
  obtain ⟨C, hC, h⟩ := ivneg_cauchy (d := d) hs₁ hs₁1 ha hθ0 hθ1 hs
  obtain ⟨K₁, hK₁, hK₁le⟩ := sgdual_le_of_hasSobolevNormLE d hs0
  refine ⟨K₁ * d * C ^ (1 - θ) * (2 * Real.pi) ^ θ, by positivity, fun M ν μ ω hKν hKμ ↦ ?_⟩
  choose U W hsol hfn hgrad hfU hgae using fun k : Fin d ↦ ivneg_affine_solution ν ω (Pi.single k 1)
  choose U' W' hsol' hfn' hgrad' hfU' hgae' using
    fun k : Fin d ↦ ivneg_affine_solution μ ω (Pi.single k 1)
  set ρ := ivbalRoot M a ν ω + ivbalRoot M a μ ω with hρ
  have hρ0 : 0 ≤ ρ := add_nonneg (ivbalRoot_nonneg M a ν ω) (ivbalRoot_nonneg M a μ ω)
  set T : ℝ := (C * ρ) ^ (1 - θ) * (2 * Real.pi * (sgrate_diff ν μ ω).toReal) ^ θ with hT
  have hT0 : 0 ≤ T := by positivity
  -- the entry bounds
  have hent (i k : Fin d) : HasSobolevNormLE (-s) (Set.indicator (cube (0 : Vec d) 0)
      fun x ↦ (W k - W' k).toH1Function.grad x i) T := by
    have hb := h M ν μ ω (Pi.single k 1) hKν hKμ (U k) (W k) (U' k) (W' k) (hsol k) (hgrad k) (hgae k)
      (hsol' k) (hgrad' k) (hgae' k) i
    refine ivreg_hasSobolevNormLE_le hb ?_
    have hL2 : ‖(W k - W' k).toH1Function.toScalarL2‖ ≤ (ivbalDiff ν μ ω (Pi.single k 1)).toReal := by
      refine ivbal_L2_le _ _ ?_ (ivbalDiff_ne_top ν μ ω _)
      filter_upwards [hfU k, hfU' k] with x h1 h2
      have hW : (W k - W' k).toH1Function.toFun x =
          (W k).toH1Function.toFun x - (W' k).toH1Function.toFun x := by
        change ((W k).toH1Function - (W' k).toH1Function).toFun x = _
        rw [H1Function.sub_toFun]
      rw [hW]
      change _ = ivlim_sol 0 (Pi.single k 1) ω ν x - ivlim_sol 0 (Pi.single k 1) ω μ x
      have h1' : ivlim_sol 0 (Pi.single k 1) ω ν x = (U k).toFun x := h1.symm
      have h2' : ivlim_sol 0 (Pi.single k 1) ω μ x = (U' k).toFun x := h2.symm
      rw [h1', h2', hfn k x, hfn' k x]; ring
    have hΔk : (ivbalDiff ν μ ω (Pi.single k 1)).toReal ≤ (sgrate_diff ν μ ω).toReal :=
      ENNReal.toReal_mono (sgrate_diff_ne_top ν μ ω)
        (Finset.single_le_sum (f := fun k ↦ ivbalDiff ν μ ω (Pi.single k 1)) (fun _ _ ↦ zero_le)
          (Finset.mem_univ k))
    have hv : vecNorm (Pi.single k 1 : Vec d) = 1 := by
      simp [vecNorm]
    rw [hv, mul_one]
    have hl : 0 ≤ ‖(W k - W' k).toH1Function.toScalarL2‖ := norm_nonneg _
    rw [hT]
    gcongr
    all_goals first | exact le_rfl | exact hL2.trans hΔk
  have hfun : (fun Φ ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x))) =
      fun Φ ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ) fun x ↦ Matrix.of fun i k ↦
        Set.indicator (cube (0 : Vec d) 0) (fun y ↦ (W k - W' k).toH1Function.grad y i)
          (WithLp.ofLp x) := by
    funext Φ
    exact sgrep_sub ν.2 μ.2 ω hgrad hgae hgrad' hgae' (MatrixChaos.testMatrix Φ)
      fun i k ↦ (Φ i k).continuous
  rw [hfun]
  refine (hK₁le _ (fun _ _ ↦ T) (fun i k ↦ ?_) (fun i k ↦ hent i k)).trans ?_
  · simpa using sgrep_integrable_indicator (Ψ := fun _ ↦ 1) continuous_const
      ((W k - W' k).toH1Function.gradMemL2 i)
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : ∑ _i : Fin d, ∑ _j : Fin d, T ^ 2 = ((d : ℝ) * T) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [e, Real.sqrt_sq (by positivity), hT, Real.mul_rpow hC hρ0,
      Real.mul_rpow (by positivity) (ENNReal.toReal_nonneg)]
    ring

end IntermittentField
