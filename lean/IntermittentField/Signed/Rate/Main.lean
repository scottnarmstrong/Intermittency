module

public import IntermittentField.Signed.Rate.Limit
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import IntermittentField.Signed.Rep.Ae
import IntermittentField.Frozen.inviscid_selection
import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
import IntermittentField.Inviscid.Negative.Path.Finite

/-!
# (e.A.signed) for `s < 1`

`sections/07-inviscid.tex:155-172` (Steps 1-2). With `s₁ = (s + γ/2)/2`, `a ∈ (γ, min{1, 2s₁})` and
`θ = (s - s₁)/(1 - s₁)`: the pathwise bound `sgrate_path`, the moments of `ρ_ν + ρ_μ` (`sgrate_root_moment`)
and of `Δ` (the clause (e.A.osc) of `inviscid_selection`, with `κ'`), Hölder in `ℙ` (`sgrate_majorant_moment`)
and the limit `μ ↓ 0` (`sgrate_limit`) give `‖𝟙_D J^ν_0 - 𝟙_D J⁰_0‖_{L^p(ℙ; H^{-s})} ≤ C η₀(ν)^c` with
`c = κ'θ/p`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

/-- `(A η^{κ})^{1/p}` as a power of `η`. -/
theorem sgrate_arith {A : ℝ≥0∞} (hA : A ≠ ⊤) {E κ θ p : ℝ} (hE : 0 ≤ E) (hp : 0 < p) (hθ : 0 ≤ θ) :
    (A * ENNReal.ofReal (E ^ κ) ^ θ) ^ (1 / p) =
      ENNReal.ofReal (A.toReal ^ (1 / p) * E ^ (κ * θ / p)) := by
  have hp1 : 0 ≤ 1 / p := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp1, ENNReal.ofReal_toReal hA,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hE _) (by positivity),
    ← Real.rpow_mul hE]
  congr 3
  ring

/-- **(e.A.signed) for `s < 1`** (`01-statements.tex:182-185`; 07:155-172), with `γA ≤ 1/2`: the constant is
`c = κ'θ/p`. -/
theorem sgrate_lt_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ γA ≤ 1 / 2 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ s : ℝ, γ / 2 < s → s < 1 → ∀ p : ℝ, 1 ≤ p → ∃ c C : ℝ, 0 < c ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
      ∀ ν : {v : ℝ // 0 < v}, ν.1 ≤ s₀ →
        (∫⁻ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦
            MatrixChaos.funPairing (MatrixChaos.testMatrix Φ)
              (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix ν.2 0 ω) (WithLp.ofLp x)) -
            signedGradientPairing ω (MatrixChaos.testMatrix Φ)) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (ν.1 / s₀) ^ c) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hsel⟩ := inviscid_selection d hd cstar hcstar
  obtain ⟨γ₂, h₂, hKae⟩ := ivneg_K_ae_ne_top d hd cstar hcstar.1
  obtain ⟨γ₃, h₃, hmom⟩ := sgrate_root_moment d hd cstar hcstar.1
  obtain ⟨γ₄, h₄, hrep⟩ := sgrep_ae_tendsto d hd cstar hcstar
  obtain ⟨γ₅, h₅, hsig⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ (min γ₃ (min γ₄ (min γ₅ (1 / 2))))),
    lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ (lt_min h₅ (by norm_num))))), ?_, fun γ hγ hle s hs hs1 p hp ↦ ?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans le_rfl))))
  have hle1 : γ ≤ γ₁ := hle.trans (min_le_left _ _)
  have hle2 : γ ≤ γ₂ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : γ ≤ γ₃ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 : γ ≤ γ₄ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hle5 : γ ≤ γ₅ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle6 : γ ≤ 1 / 2 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hp0 : 0 < p := by linarith
  -- the exponents
  set s₁ : ℝ := (s + γ / 2) / 2 with hs₁def
  set a : ℝ := (γ + min 1 (s + γ / 2)) / 2 with hadef
  set θ : ℝ := (s - s₁) / (1 - s₁) with hθdef
  have hs₁0 : 0 < s₁ := by rw [hs₁def]; linarith
  have hs₁1 : s₁ < 1 := by rw [hs₁def]; linarith
  have hmin : γ < min 1 (s + γ / 2) := lt_min (by linarith) (by linarith)
  have hγa : γ < a := by rw [hadef]; linarith
  have ha : a < 2 * s₁ := by
    have := min_le_right 1 (s + γ / 2)
    rw [hadef, hs₁def]; linarith
  have hθ0 : 0 < θ := div_pos (by rw [hs₁def]; linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by rw [hs₁def]; linarith)
  have hseq : s = s₁ + θ * (1 - s₁) := by
    rw [hθdef, div_mul_cancel₀ _ (by linarith : (1 - s₁) ≠ 0)]; ring
  obtain ⟨K₀, hK₀, hpath⟩ := sgrate_path (d := d) hs₁0 hs₁1 ha hθ0 hθ1 hseq (by linarith)
  obtain ⟨B, hBtop, hB⟩ := hmom γ hγ hle3 a hγa p hp
  obtain ⟨α, κ₀, κ', Cs, -, -, ⟨hκ'0, -⟩, hselγ⟩ := hsel γ hγ hle1
  set Cs' : ℝ := max Cs 0 with hCs'
  have hCs'0 : 0 ≤ Cs' := le_max_right _ _
  have h2p : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ p ≠ ⊤ := fun x hx ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le hx
  have hA : ENNReal.ofReal K₀ ^ p * (B ^ (1 - θ) * ((d : ℝ≥0∞) ^ p * ENNReal.ofReal (Cs' ^ p)) ^ θ) ≠ ⊤ :=
    ENNReal.mul_ne_top (h2p _ ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hBtop) (ENNReal.rpow_ne_top_of_nonneg hθ0.le
        (ENNReal.mul_ne_top (h2p _ (ENNReal.natCast_ne_top d)) ENNReal.ofReal_ne_top)))
  refine ⟨κ' * θ / p, (ENNReal.ofReal K₀ ^ p * (B ^ (1 - θ) * ((d : ℝ≥0∞) ^ p *
    ENNReal.ofReal (Cs' ^ p)) ^ θ)).toReal ^ (1 / p), by positivity, fun M hM hrot s₀ hs₀ ν hνs ↦ ?_⟩
  have hν0 : 0 < ν.1 := ν.2
  have hs₀0 : 0 < s₀ := hν0.trans_le hνs
  set E : ℝ := ν.1 / s₀ with hE
  have hE0 : 0 ≤ E := div_nonneg hν0.le hs₀0.le
  -- the family `s₀ m`
  have hS : ∀ m : ℤ, ∃ s' : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 s') :=
    fun m ↦ ((hsig γ hγ hle5 M hM hrot m).exists).imp fun _ h ↦ h.2
  choose S hS using hS
  have hS₀ : ∀ m : ℤ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0))
      (𝓝 (Function.update S 0 s₀ m)) := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simpa using hs₀
    · simpa [Function.update_of_ne hm] using hS m
  obtain ⟨-, hclause, -⟩ := hselγ M hM hrot _ hS₀
  have hΔk (μ : {v : ℝ // 0 < v}) (hμν : μ.1 ≤ ν.1) (k : Fin d) :
      ∫⁻ ω, ivbalDiff ν μ ω (Pi.single k 1) ^ p ∂M.P.toMeasure ≤ ENNReal.ofReal (Cs' ^ p * E ^ κ') := by
    have h1 := hclause 0 (Pi.single k 1) ν (by simpa using hνs) p hp
    simp only [Function.update_self] at h1
    have h1' := ENNReal.rpow_le_rpow h1 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h1'
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ hp0.le).trans (h1'.trans ?_)
    · exact le_iSup_of_le ν (le_iSup_of_le μ (le_iSup_of_le ⟨le_rfl, hμν⟩ le_rfl))
    · have hv : Book.Ch02.vecNorm (Pi.single k 1 : Vec d) = 1 := by simp [Book.Ch02.vecNorm]
      rw [hv, zpow_zero, mul_one, mul_one]
      calc ENNReal.ofReal (Cs * E ^ (κ' / p)) ^ p ≤ ENNReal.ofReal (Cs' * E ^ (κ' / p)) ^ p :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)) hp0.le
        _ = ENNReal.ofReal (Cs' ^ p * E ^ κ') := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
              Real.mul_rpow hCs'0 (Real.rpow_nonneg hE0 _), ← Real.rpow_mul hE0, div_mul_cancel₀ _ hp0.ne']
  have hlim := sgrate_limit M hK₀ hθ0 hθ1 hp (hpath M) (fun μ ↦ hKae γ hγ hle2 a hγa M hM hrot μ)
    (hrep γ hγ hle4 M hM hrot) ν (B := B) (D := (d : ℝ≥0∞) ^ p * ENNReal.ofReal (Cs' ^ p * E ^ κ'))
    (fun μ _ ↦ hB M hM hrot ν μ)
    (fun μ hμ ↦ sgrate_diff_moment M.P.toMeasure ν μ hp (hΔk μ hμ))
  have e : ENNReal.ofReal K₀ ^ p * (B ^ (1 - θ) * ((d : ℝ≥0∞) ^ p * ENNReal.ofReal (Cs' ^ p * E ^ κ')) ^ θ) =
      ENNReal.ofReal K₀ ^ p * (B ^ (1 - θ) * ((d : ℝ≥0∞) ^ p * ENNReal.ofReal (Cs' ^ p)) ^ θ) *
        ENNReal.ofReal (E ^ κ') ^ θ := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hCs'0 _), ← mul_assoc ((d : ℝ≥0∞) ^ p),
      ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
    ring
  exact (ENNReal.rpow_le_rpow (hlim.trans_eq e) (by positivity)).trans_eq
    (sgrate_arith hA hE0 hp0 hθ0.le)

end IntermittentField
