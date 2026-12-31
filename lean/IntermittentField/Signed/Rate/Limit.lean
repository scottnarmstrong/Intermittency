module

public import IntermittentField.Signed.Rate.Moment
public import IntermittentField.Signed.Dual.Calculus
public import IntermittentField.Frozen.Defs.signedGradientPairing
import IntermittentField.Inviscid.Balance.LpLim.Small
import IntermittentField.Inviscid.Negative.Path.Finite

/-!
# Step 2 of the proof of (e.A.signed): the limit `μ ↓ 0`

`sections/07-inviscid.tex:170-172`. Lower semicontinuity of the dual norm (`sgdual_le_liminf`) along
`μ_j = ν/(j+1) ↓ 0`, where `⟨Φ, 𝟙_D J^{μ_j}_0⟩ → ⟨𝟙_D J⁰_0, Φ⟩`, and Fatou's lemma (`lintegral_liminf_le`)
bound the `p`-th moment of `‖𝟙_D J^ν_0 - 𝟙_D J⁰_0‖_{H^{-s}}` by the uniform `p`-th moments of the pathwise
majorants `K₀ (ρ_ν + ρ_{μ_j})^{1-θ} Δ_j^θ`.
-/

public section

open MeasureTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem sgrate_measurable_root [NeZero d] (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) :
    Measurable (ivbalRoot M a ν) :=
  (Real.continuous_sqrt.measurable.comp (ivneg_measurable_K M a ν).ennreal_toReal).mul
    (ivpre_measurable_R M ν)

theorem sgrate_measurable_diff [NeZero d] (ν μ : {v : ℝ // 0 < v}) : Measurable (sgrate_diff (d := d) ν μ) :=
  Finset.measurable_sum _ fun k _ ↦ ivbal_measurable_diff ν μ (Pi.single k 1 : Vec d)

/-- **The limit `μ ↓ 0`** (07:170-172): the `p`-th moment of `‖𝟙_D J^ν_0 - 𝟙_D J⁰_0‖_{H^{-s}}` from the
pathwise bound of `sgrate_path` and the uniform moments of `ρ_ν + ρ_μ` and of `Δ`. -/
theorem sgrate_limit [NeZero d] (M : ABKModel d) {s θ a K₀ p : ℝ} (hK₀ : 0 ≤ K₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 ≤ p)
    (hpath : ∀ (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d),
      ivcoarse_K M a ν ω ≠ ⊤ → ivcoarse_K M a μ ω ≠ ⊤ →
      MatrixChaos.sobolevNegNorm s (fun Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x))) ≤
      ENNReal.ofReal (K₀ * (ivbalRoot M a ν ω + ivbalRoot M a μ ω) ^ (1 - θ) *
        (sgrate_diff ν μ ω).toReal ^ θ))
    (hKtop : ∀ μ : {v : ℝ // 0 < v}, ∀ᵐ ω ∂M.P.toMeasure, ivcoarse_K M a μ ω ≠ ⊤)
    (hrep : ∀ᵐ ω ∂M.P.toMeasure, ∀ Φ : Fin d → Fin d → TestFunction
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        Tendsto (fun μ : {v : ℝ // 0 < v} ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x)))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (signedGradientPairing ω (MatrixChaos.testMatrix Φ))))
    (ν : {v : ℝ // 0 < v}) {B D : ℝ≥0∞}
    (hB : ∀ μ : {v : ℝ // 0 < v}, μ.1 ≤ ν.1 → ∫⁻ ω, ENNReal.ofReal (ivbalRoot M a ν ω +
      ivbalRoot M a μ ω) ^ p ∂M.P.toMeasure ≤ B)
    (hD : ∀ μ : {v : ℝ // 0 < v}, μ.1 ≤ ν.1 → ∫⁻ ω, sgrate_diff ν μ ω ^ p ∂M.P.toMeasure ≤ D) :
    ∫⁻ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        signedGradientPairing ω (MatrixChaos.testMatrix Φ)) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal K₀ ^ p * (B ^ (1 - θ) * D ^ θ) := by
  have hp0 : 0 < p := by linarith
  let μs : ℕ → {v : ℝ // 0 < v} := fun j ↦ ⟨ν.1 / (j + 1), by have := ν.2; positivity⟩
  have hμle j : (μs j).1 ≤ ν.1 := div_le_self ν.2.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hμt : Tendsto μs atTop (comap Subtype.val (𝓝[>] 0)) := by
    rw [tendsto_comap_iff]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j ↦ (μs j).2⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ν.1
    rw [mul_zero] at this
    refine this.congr fun j ↦ ?_
    simp [μs, div_eq_mul_inv]
  let G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun j ω ↦ ENNReal.ofReal K₀ *
    ENNReal.ofReal (ivbalRoot M a ν ω + ivbalRoot M a (μs j) ω) ^ (1 - θ) *
      sgrate_diff ν (μs j) ω ^ θ
  have hGm j : Measurable fun ω ↦ G j ω ^ p :=
    ((measurable_const.mul ((ENNReal.measurable_ofReal.comp ((sgrate_measurable_root M a ν).add
      (sgrate_measurable_root M a (μs j)))).pow_const _)).mul
        ((sgrate_measurable_diff ν (μs j)).pow_const _)).pow_const p
  have hG j ω : ENNReal.ofReal (K₀ * (ivbalRoot M a ν ω + ivbalRoot M a (μs j) ω) ^ (1 - θ) *
        (sgrate_diff ν (μs j) ω).toReal ^ θ) = G j ω := by
    have h0 := add_nonneg (ivbalRoot_nonneg M a ν ω) (ivbalRoot_nonneg M a (μs j) ω)
    simp only [G]
    rw [ENNReal.ofReal_mul (mul_nonneg hK₀ (Real.rpow_nonneg h0 _)),
      ENNReal.ofReal_mul hK₀, ENNReal.ofReal_rpow_of_nonneg h0 (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ0.le,
      ENNReal.ofReal_toReal (sgrate_diff_ne_top ν (μs j) ω)]
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ivcoarse_K M a ν ω ≠ ⊤ ∧ (∀ j, ivcoarse_K M a (μs j) ω ≠ ⊤) ∧
      ∀ Φ : Fin d → Fin d → TestFunction
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
        Tendsto (fun μ : {v : ℝ // 0 < v} ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix μ.2 0 ω) (WithLp.ofLp x)))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (signedGradientPairing ω (MatrixChaos.testMatrix Φ))) := by
    filter_upwards [hKtop ν, ae_all_iff.2 fun j ↦ hKtop (μs j), hrep] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, MatrixChaos.sobolevNegNorm s (fun Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        signedGradientPairing ω (MatrixChaos.testMatrix Φ)) ^ p ≤ liminf (fun j ↦ G j ω ^ p) atTop := by
    filter_upwards [hae] with ω ⟨hν, hμ, hΦ⟩
    have h1 := sgdual_le_liminf (s := s) (l := atTop) (L := fun j Φ ↦
      MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (μs j).2 0 ω) (WithLp.ofLp x)))
      (L₀ := fun Φ ↦ MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        signedGradientPairing ω (MatrixChaos.testMatrix Φ))
      fun Φ ↦ tendsto_const_nhds.sub ((hΦ Φ).comp hμt)
    have h2 : liminf (fun j ↦ MatrixChaos.sobolevNegNorm s (fun Φ ↦
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
        MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
          (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix (μs j).2 0 ω) (WithLp.ofLp x)))) atTop ≤
        liminf (fun j ↦ G j ω) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j ↦ (hpath ν (μs j) ω hν (hμ j)).trans_eq (hG j ω))
    have h3 := (ENNReal.monotone_rpow_of_nonneg hp0.le).map_liminf_of_continuousAt (F := atTop)
      (fun j ↦ G j ω) (ENNReal.continuous_rpow_const.continuousAt)
    exact (ENNReal.rpow_le_rpow (h1.trans h2) hp0.le).trans_eq h3
  calc _ ≤ ∫⁻ ω, liminf (fun j ↦ G j ω ^ p) atTop ∂M.P.toMeasure := lintegral_mono_ae hpt
    _ ≤ liminf (fun j ↦ ∫⁻ ω, G j ω ^ p ∂M.P.toMeasure) atTop := lintegral_liminf_le hGm
    _ ≤ _ := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ ?_)
      exact sgrate_majorant_moment (ENNReal.measurable_ofReal.comp ((sgrate_measurable_root M a ν).add
        (sgrate_measurable_root M a (μs j)))) (sgrate_measurable_diff ν (μs j)) hθ0 hθ1 hp0
        ENNReal.ofReal_ne_top (hB _ (hμle j)) (hD _ (hμle j))

end IntermittentField
