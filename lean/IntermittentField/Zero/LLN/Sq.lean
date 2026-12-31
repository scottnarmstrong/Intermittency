module

public import IntermittentField.Zero.Transfer.Poly
import IntermittentField.Corollaries.LLN.Facts

/-! # `L²` closeness of `g (Z N)` and `g (Z₀ N)` (09:6)

If `Z N - Z₀ N → 0` in every `L^q` and `Z N` is bounded in every `L^r`, then
`g (Z N) - g (Z₀ N) → 0` in `L²` for every continuous `g` of polynomial growth. This is the `L¹`
core `zlim_lintegral_sub_tendsto_zero` applied to the pair arrays `(Z, Z)` and `(Z, Z₀)` and the
function `(a, b) ↦ (g a - g b)²`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace IntermittentField

/-- **`L²` closeness** (09:6): see the module docstring. -/
theorem zlln_lintegral_sq_sub_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (μ N)] (Z Z₀ : ∀ N, Ω N → E)
    (hZ : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N))
    (hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N))
    (hclose : ∀ q : ℝ, 1 ≤ q → Tendsto (fun N ↦ ∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ^ q ∂μ N) atTop (𝓝 0))
    (hmom : ∀ r : ℝ, 0 ≤ r → ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ᶠ N in atTop, ∫⁻ ω, ‖Z N ω‖ₑ ^ r ∂μ N ≤ M)
    {g : E → ℝ} (hg : Continuous g) (hgr : ∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) :
    Tendsto (fun N ↦ ∫⁻ ω, ‖g (Z N ω) - g (Z₀ N ω)‖ₑ ^ 2 ∂μ N) atTop (𝓝 0) := by
  obtain ⟨C, p, hC0, hp1, hb⟩ := zlim_exists_growth hg hgr
  set G : E × E → ℝ := fun x ↦ (g x.1 - g x.2) ^ 2 with hGdef
  have hGc : Continuous G := ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).pow 2
  have hGb : ∀ x : E × E, |G x| ≤ (8 * C ^ 2) * (1 + ‖x‖ ^ (2 * p)) := fun x ↦ by
    have hga : ∀ a, ‖a‖ ≤ ‖x‖ → |g a| ≤ C * (1 + ‖x‖ ^ p) := fun a ha ↦
      (hb a).trans (mul_le_mul_of_nonneg_left (by gcongr) hC0)
    have h1 := hga x.1 (norm_fst_le x)
    have h2 := hga x.2 (norm_snd_le x)
    have h3 : |g x.1 - g x.2| ≤ 2 * (C * (1 + ‖x‖ ^ p)) := by
      linarith [abs_sub (g x.1) (g x.2)]
    have h4 := Corollaries.LLN.one_add_rpow_sq_le (norm_nonneg x) p
    rw [abs_of_nonneg (sq_nonneg _), hGdef]
    calc (g x.1 - g x.2) ^ 2 = |g x.1 - g x.2| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * (C * (1 + ‖x‖ ^ p))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 4 * C ^ 2 * (1 + ‖x‖ ^ p) ^ 2 := by ring
      _ ≤ 4 * C ^ 2 * (2 * (1 + ‖x‖ ^ (2 * p))) := by gcongr
      _ = _ := by ring
  have hnorm1 : ∀ a b : E, ‖((a, a) : E × E) - (a, b)‖ = ‖a - b‖ := fun a b ↦ by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hnorm2 : ∀ a : E, ‖((a, a) : E × E)‖ = ‖a‖ := fun a ↦ by
    rw [Prod.norm_def, max_self]
  have hW : ∀ᶠ N in atTop, AEMeasurable (fun ω ↦ (Z N ω, Z N ω)) (μ N) := hZ.mono fun N h ↦ h.prodMk h
  have hW₀ : ∀ᶠ N in atTop, AEMeasurable (fun ω ↦ (Z N ω, Z₀ N ω)) (μ N) :=
    (hZ.and hZ₀).mono fun N h ↦ h.1.prodMk h.2
  have hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ N {ω | ε ≤ ‖((Z N ω, Z N ω) : E × E) -
      (Z N ω, Z₀ N ω)‖}) atTop (𝓝 0) := fun ε hε ↦ by
    simpa only [hnorm1] using zlim_prob_of_hclose μ Z Z₀ hZ hZ₀ hclose ε hε
  obtain ⟨M₁, hM₁, hM₁N⟩ := hmom 1 zero_le_one
  have htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ᶠ N in atTop,
      μ N {ω | R < ‖((Z N ω, Z N ω) : E × E)‖} ≤ ENNReal.ofReal ε := fun ε hε ↦ by
    simpa only [hnorm2] using zlim_tight_of_lintegral_le hZ hM₁
      (hM₁N.mono fun N h ↦ by simpa using h) ε hε
  obtain ⟨M₂, hM₂, hM₂N⟩ := hmom (4 * p) (by positivity)
  have hs1 : 1 ≤ 4 * p := by linarith
  have hq2 := ENNReal.tendsto_nhds_zero.1 (hclose (4 * p) hs1) 1 one_pos
  -- moments of the pair `(Z, Z₀)`
  have hmomW : ∀ᶠ N in atTop, ∫⁻ ω, ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ^ (4 * p) ∂μ N ≤
      2 ^ (4 * p - 1) * (M₂ + 1) := by
    filter_upwards [hZ, hZ₀, hM₂N, hq2] with N hZN hZ₀N h2 h3
    have hA : AEMeasurable (fun ω ↦ ‖Z N ω‖ₑ ^ (4 * p)) (μ N) := hZN.enorm.pow_const _
    have hB : AEMeasurable (fun ω ↦ ‖Z N ω - Z₀ N ω‖ₑ ^ (4 * p)) (μ N) :=
      (hZN.sub hZ₀N).enorm.pow_const _
    calc ∫⁻ ω, ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ^ (4 * p) ∂μ N
        ≤ ∫⁻ ω, 2 ^ (4 * p - 1) * (‖Z N ω‖ₑ ^ (4 * p) + ‖Z N ω - Z₀ N ω‖ₑ ^ (4 * p)) ∂μ N :=
          lintegral_mono fun ω ↦ by
            have h : ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ≤ ‖Z N ω‖ₑ + ‖Z N ω - Z₀ N ω‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
              refine ENNReal.ofReal_le_ofReal (max_le (by linarith [norm_nonneg (Z N ω - Z₀ N ω)]) ?_)
              simpa only [sub_sub_cancel] using norm_sub_le (Z N ω) (Z N ω - Z₀ N ω)
            exact (ENNReal.rpow_le_rpow h (by linarith)).trans
              (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1)
      _ = 2 ^ (4 * p - 1) * (∫⁻ ω, ‖Z N ω‖ₑ ^ (4 * p) ∂μ N +
            ∫⁻ ω, ‖Z N ω - Z₀ N ω‖ₑ ^ (4 * p) ∂μ N) := by
          have hAB : AEMeasurable (fun ω ↦ ‖Z N ω‖ₑ ^ (4 * p) + ‖Z N ω - Z₀ N ω‖ₑ ^ (4 * p)) (μ N) :=
            hA.add hB
          rw [lintegral_const_mul'' _ hAB, lintegral_add_left' hA]
      _ ≤ _ := by gcongr
  have hL2 : ∀ᶠ N in atTop, ∫⁻ ω, (‖G (Z N ω, Z N ω)‖ₑ + ‖G (Z N ω, Z₀ N ω)‖ₑ) ^ 2 ∂μ N ≤
      ENNReal.ofReal (4 * (8 * C ^ 2) ^ 2) * (2 + M₂ + 2 ^ (4 * p - 1) * (M₂ + 1)) := by
    filter_upwards [hZ, hZ₀, hM₂N, hmomW] with N hZN hZ₀N h2 h3
    have hu : AEMeasurable (fun ω ↦ ‖Z N ω‖ₑ ^ (4 * p)) (μ N) := hZN.enorm.pow_const _
    have hv : AEMeasurable (fun ω ↦ ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ^ (4 * p)) (μ N) :=
      (hZN.prodMk hZ₀N).enorm.pow_const _
    have hexp : 2 * (2 * p) = 4 * p := by ring
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (4 * (8 * C ^ 2) ^ 2) *
            (2 + ‖Z N ω‖ₑ ^ (4 * p) + ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ^ (4 * p)) ∂μ N :=
          lintegral_mono fun ω ↦ by
            have := zlim_enorm_add_sq_le (g := G) (C := 8 * C ^ 2) (p := 2 * p) (by linarith) hGb
              (Z N ω, Z N ω) (Z N ω, Z₀ N ω)
            rwa [hexp, ← ofReal_norm ((Z N ω, Z N ω) : E × E), hnorm2, ofReal_norm] at this
      _ = ENNReal.ofReal (4 * (8 * C ^ 2) ^ 2) * (2 + ∫⁻ ω, ‖Z N ω‖ₑ ^ (4 * p) ∂μ N +
            ∫⁻ ω, ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ^ (4 * p) ∂μ N) := by
          have hw : AEMeasurable (fun ω ↦ 2 + ‖Z N ω‖ₑ ^ (4 * p) +
              ‖((Z N ω, Z₀ N ω) : E × E)‖ₑ ^ (4 * p)) (μ N) := (aemeasurable_const.add hu).add hv
          rw [lintegral_const_mul'' _ hw, lintegral_add_right' _ hv, lintegral_add_right' _ hu,
            lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr
  have hD := zlim_lintegral_sub_tendsto_zero μ (fun N ω ↦ (Z N ω, Z N ω))
    (fun N ω ↦ (Z N ω, Z₀ N ω)) hW hW₀ hprob htight hGc
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top, hM₂⟩, ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
        (ENNReal.add_ne_top.2 ⟨hM₂, ENNReal.one_ne_top⟩)⟩)) hL2
  refine hD.congr fun N ↦ lintegral_congr fun ω ↦ ?_
  simp [hGdef, enorm_pow]

end IntermittentField
