module

public import IntermittentField.Inviscid.Measure.Interior.Limit
public import IntermittentField.Inviscid.Measure.Interior.Lp
public import IntermittentField.Inviscid.Balance.Lp.Ae
public import IntermittentField.Frozen.existsUnique_tendsto_sigmaBar
import IntermittentField.Inviscid.Balance.Rigid.Unif
import IntermittentField.Inviscid.Measure.Assembly.Main
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The interior convergence (Step 1 of Theorem 3.1(d), (e.inv.interior), 07:252-256)

For `χ ∈ C_c^∞(D)`: along the indices `i_k(ω)` of the energy measure, `∫ χ dMg^{ν_{i_k}} → ∫ χ dMg`
(this is the hypothesis, the output of `ivmeasA_measure`), and `ξ · (∫ χ dMg) ξ = σ₀⁻¹ 𝓘_ξ(χ)` on `Ω₂`
(`ivbal_limit_ae`); moreover `∫ χ dMg^ν → ∫ χ dMg` in `L^p(ℙ)` as `ν ↓ 0` for every `p > 0`
(`ivbal_limit`, through `ivmeasC_lp_scalar`, polarized entrywise).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- `(Σ x_i)^p ≤ card^p Σ x_i^p` for `p > 0`. -/
theorem ivmeasC_sum_rpow {ι : Type*} [Fintype ι] (x : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∑ i, x i) ^ p ≤ (Fintype.card ι : ℝ≥0∞) ^ p * ∑ i, x i ^ p := by
  set T := ∑ i, x i ^ p
  have h1 (i : ι) : x i ≤ T ^ (1 / p) := by
    calc x i = (x i ^ p) ^ (1 / p) := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ T ^ (1 / p) := ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun i ↦ x i ^ p)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)) (by positivity)
  calc (∑ i, x i) ^ p ≤ ((Fintype.card ι : ℝ≥0∞) * T ^ (1 / p)) ^ p := by
        refine ENNReal.rpow_le_rpow ?_ hp.le
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne',
          ENNReal.rpow_one]

/-- **Step 1 of Theorem 3.1(d), (e.inv.interior)**: let `Mg ω` be the weak limit of the matrices
`∫ g dMg^{ν_{i_k}}` along indices `i_k(ω) ≥ k` on a full-measure event `G` (the output of `ivmeasA_measure`).
Then, almost surely, `ξ · (∫ χ dMg ω) ξ = σ₀⁻¹ 𝓘_ξ(χ)` for every `ξ` and `χ ∈ C_c^∞(D)` (the pathwise limit
`ivbal_limit_ae`), and `∫ χ dMg^ν → ∫ χ dMg` in `L^p(ℙ)` as `ν ↓ 0` for every `p > 0` (`ivbal_limit`). -/
theorem ivmeasA_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (σ₀ : {v : ℝ // 0 < v}) (Mg : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (G : Set (ℤ → ShellField d)) (i : ℕ → (ℤ → ShellField d) → ℕ),
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1) → MeasurableSet G → M.P.toMeasure G = 1 →
        (∀ ω ∈ G, (∀ k, k ≤ i k ω) ∧ ∀ g : Vec d → ℝ, Continuous g → ∀ a b : Fin d,
          Tendsto (fun k ↦ ivmeasC_A M (ivbalNu σ₀ (i k ω)) ω g a b) atTop
            (𝓝 ((∫ᵛ x, g x ∂•Mg ω) a b))) →
        (∀ᵐ ω ∂M.P.toMeasure, ω ∈ G → ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
          tsupport χ ⊆ cube (0 : Vec d) 0 →
            (∀ a b, Tendsto (fun n ↦ ivmeasC_A M (ivbalNu σ₀ n) ω χ a b) atTop
              (𝓝 ((∫ᵛ x, χ x ∂•Mg ω) a b))) ∧
            ∀ ξ : Vec d, vecDot ξ (matVecMul (∫ᵛ x, χ x ∂•Mg ω) ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ) ∧
        ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ cube (0 : Vec d) 0 →
          ∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
            (matrixOperatorNorm (ivmeasC_A M ν ω χ - ∫ᵛ x, χ x ∂•Mg ω) ^ p) ∂M.P.toMeasure)
            (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hlimae⟩ := ivbal_limit_ae d hd cstar hcstar
  obtain ⟨γ₂, h₂, hσex⟩ := existsUnique_tendsto_sigmaBar d hd cstar hcstar
  obtain ⟨γ₃, h₃, hLp⟩ := ivmeasC_lp_scalar d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min h₁ h₂) h₃, fun γ hγ hle M hM hrot σ₀ Mg G i hσ hGm hG1 hconv ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l₁, l₂⟩, l₃⟩ := hle
  choose s₀ hs₀ using fun m ↦ (hσex γ hγ l₂ M hM hrot m).exists
  have hσ0 : σ₀.1 = s₀ 0 := (hσex γ hγ l₂ M hM hrot 0).unique ⟨σ₀.2, hσ⟩ (hs₀ 0)
  have hlim := hlimae γ hγ l₁ M hM hrot s₀ (fun m ↦ (hs₀ m).2) σ₀ hσ0
  have hσn : Tendsto (fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0)
      atTop (𝓝 σ₀.1) := hσ.comp (ivbal_nu_tendsto σ₀)
  have hGae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ G := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hGm).2 hG1
  have hQ : ∀ᵐ ω ∂M.P.toMeasure, ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ cube (0 : Vec d) 0 → ∀ ξ, Tendsto (fun n ↦ ∫ x, χ x ∂ivmeasB_q M (ivbalNu σ₀ n) ω ξ)
        atTop (𝓝 (σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ)) :=
    hlim.mono fun ω h χ hχ hc hs ξ ↦ ivmeasB_hint M σ₀ ω ξ hσn (h ξ χ hχ hc hs)
  have hid : ∀ ω ∈ G, ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
      (∀ ξ, Tendsto (fun n ↦ ∫ x, χ x ∂ivmeasB_q M (ivbalNu σ₀ n) ω ξ) atTop
        (𝓝 (σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ))) →
      (∀ a b, (∫ᵛ x, χ x ∂•Mg ω) a b = (σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω
        (Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1) χ - σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω
        (Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1) χ) / 4) ∧
      ∀ ξ, vecDot ξ (matVecMul (∫ᵛ x, χ x ∂•Mg ω) ξ) = σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ :=
    fun ω hω χ hχ hQω ↦ ivmeasC_limit hχ.continuous (i := fun k ↦ i k ω)
      (tendsto_atTop_mono (hconv ω hω).1 tendsto_id) (J := fun ξ ↦ σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ) hQω
      (fun a b ↦ (hconv ω hω).2 χ hχ.continuous a b)
  refine ⟨?_, fun χ hχ hc hs p hp ↦ ?_⟩
  · filter_upwards [hQ] with ω hω hωG χ hχ hc hs
    refine ⟨fun a b ↦ ?_, (hid ω hωG χ hχ (hω χ hχ hc hs)).2⟩
    rw [(hid ω hωG χ hχ (hω χ hχ hc hs)).1 a b]
    refine (((hω χ hχ hc hs _).sub (hω χ hχ hc hs _)).div_const 4).congr fun n ↦ ?_
    rw [ivmeasC_A_apply, ivmeasB_polar_sort M _ ω a b hχ.continuous]
  · set ξs : Fin d × Fin d × Bool → Vec d := fun t ↦ Pi.single (min t.1 t.2.1) 1 +
      (if t.2.2 then (1 : ℝ) else -1) • Pi.single (max t.1 t.2.1) 1 with hξs
    set Jf : Vec d → (ℤ → ShellField d) → ℝ := fun ξ ω ↦ σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω ξ χ with hJf
    set N : ℝ≥0∞ := (Fintype.card (Fin d × Fin d × Bool) : ℝ≥0∞) ^ p with hN
    have hNt : N ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top _)
    have hmeas : ∀ (ν : {v : ℝ // 0 < v}) ξ, AEMeasurable (fun ω ↦
        ENNReal.ofReal |(∫ x, χ x ∂ivmeasB_q M ν ω ξ) - Jf ξ ω| ^ p) M.P.toMeasure := by
      intro ν ξ
      have hJ : AEMeasurable (Jf ξ) M.P.toMeasure :=
        aemeasurable_of_tendsto_metrizable_ae atTop
          (fun n ↦ (ivmeasC_measurable_q M (ivbalNu σ₀ n) hχ.continuous ξ).aemeasurable)
          (hQ.mono fun ω h ↦ h χ hχ hc hs ξ)
      exact (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
        ((ivmeasC_measurable_q M ν hχ.continuous ξ).aemeasurable.sub hJ))).pow_const p
    have hbd : ∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal
        (matrixOperatorNorm (ivmeasC_A M ν ω χ - ∫ᵛ x, χ x ∂•Mg ω) ^ p) ∂M.P.toMeasure ≤
        N * ∑ t, ∫⁻ ω, ENNReal.ofReal |(∫ x, χ x ∂ivmeasB_q M ν ω (ξs t)) - Jf (ξs t) ω| ^ p
          ∂M.P.toMeasure := by
      intro ν
      rw [← lintegral_finsetSum' _ fun t _ ↦ hmeas ν (ξs t),
        ← lintegral_const_mul' _ _ hNt]
      refine lintegral_mono_ae ?_
      filter_upwards [hQ, hGae] with ω hω hωG
      obtain ⟨hB1, -⟩ := hid ω hωG χ hχ (hω χ hχ hc hs)
      set D : Fin d × Fin d × Bool → ℝ := fun t ↦ (∫ x, χ x ∂ivmeasB_q M ν ω (ξs t)) - Jf (ξs t) ω with hD
      have habs : ∀ a b, |(ivmeasC_A M ν ω χ - ∫ᵛ x, χ x ∂•Mg ω) a b| ≤ |D (a, b, true)| + |D (a, b, false)| := by
        intro a b
        rw [Matrix.sub_apply, ivmeasC_A_apply, ivmeasB_polar_sort M ν ω a b hχ.continuous, hB1 a b]
        have e1 : ξs (a, b, true) = Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1 := by simp [hξs]
        have e2 : ξs (a, b, false) = Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1 := by simp [hξs]
        simp only [hD, e1, e2, hJf]
        generalize (∫ x, χ x ∂ivmeasB_q M ν ω (Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1)) = q₁
        generalize (∫ x, χ x ∂ivmeasB_q M ν ω (Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1)) = q₂
        generalize σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω (Pi.single (min a b) 1 + (1 : ℝ) • Pi.single (max a b) 1) χ = j₁
        generalize σ₀.1⁻¹ * ivbalI M.gamma σ₀ ω (Pi.single (min a b) 1 + (-1 : ℝ) • Pi.single (max a b) 1) χ = j₂
        rw [show (q₁ - q₂) / 4 - (j₁ - j₂) / 4 = ((q₁ - j₁) - (q₂ - j₂)) / 4 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_sub (q₁ - j₁) (q₂ - j₂), abs_nonneg (q₁ - j₁), abs_nonneg (q₂ - j₂)]
      have hop : matrixOperatorNorm (ivmeasC_A M ν ω χ - ∫ᵛ x, χ x ∂•Mg ω) ≤ ∑ t, |D t| := by
        refine (matrixOperatorNorm_le_matrixFrobeniusNorm _).trans ((matrixFrobeniusNorm_le_sum_abs_entries _).trans ?_)
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine (Finset.sum_le_sum fun b _ ↦ habs a b).trans (le_of_eq ?_)
        simp only [Fintype.sum_bool]
      calc _ = ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω χ - ∫ᵛ x, χ x ∂•Mg ω)) ^ p :=
            (ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp.le).symm
        _ ≤ ENNReal.ofReal (∑ t, |D t|) ^ p := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hop) hp.le
        _ = (∑ t, ENNReal.ofReal |D t|) ^ p := by
            rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ abs_nonneg _]
        _ ≤ N * ∑ t, ENNReal.ofReal |D t| ^ p := ivmeasC_sum_rpow _ hp
    have hBd : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ N * ∑ t, ∫⁻ ω, ENNReal.ofReal
        |(∫ x, χ x ∂ivmeasB_q M ν ω (ξs t)) - Jf (ξs t) ω| ^ p ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun t _ ↦
        hLp γ hγ l₃ M hM hrot s₀ (fun m ↦ (hs₀ m).2) σ₀ hσ0 (ξs t) χ hχ hc hs p hp) (a := N) (Or.inr hNt)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBd
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hbd)

end IntermittentField
