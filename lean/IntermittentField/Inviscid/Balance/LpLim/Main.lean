module

public import IntermittentField.Inviscid.Balance.LpLim.Cauchy
public import IntermittentField.Inviscid.Balance.LpLim.Moment
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Inviscid.Balance.Rigid.Unif

/-!
# The first limit of the local energy balance in every `L^p(ℙ)` (Lemma 7.3, (e.inv.balance))

`sections/07-inviscid.tex:209` and `223-227`: "Moreover, `∫_D χ ν|∇u^ν_0[ξ]|² → 𝓘_ξ(χ)` in `L^p(ℙ)` as `ν ↓ 0`, for
every `ξ`, `χ` and `p < ∞`." `ivbal_limit`: the proof is the paper's: convergence in probability (`ivbal_cauchy`, the
Cauchy estimate (e.inv.error) against `ν_n` together with the almost sure limit `ivbal_limit_ae`) and the bound
`|E_ν| ≤ ‖χ‖_∞ σ̄_0(ν) R_ν² |ξ|²` in every `L^q(ℙ)` (`ivpre_R_moments`), through Fatou's lemma for
`𝓘_ξ(χ) = lim E_{ν_n}` and the Cauchy–Schwarz step `ivbal_lintegral_split`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The `q`-th moment of `c R_κ²` is at most `c^q K` if `E R_κ^{2q} ≤ K`. -/
theorem ivbal_g_moment (M : ABKModel d) (κ : {v : ℝ // 0 < v}) (c : ℝ) {q : ℝ} (hq : 0 ≤ q) {K : ℝ≥0∞}
    (hK : ∫⁻ ω, ENNReal.ofReal (ivpre_R M κ ω) ^ (2 * q) ∂M.P.toMeasure ≤ K) :
    ∫⁻ ω, (ENNReal.ofReal c * ENNReal.ofReal (ivpre_R M κ ω) ^ 2) ^ q ∂M.P.toMeasure ≤ ENNReal.ofReal c ^ q * K := by
  have : ∀ ω, (ENNReal.ofReal c * ENNReal.ofReal (ivpre_R M κ ω) ^ 2) ^ q =
      ENNReal.ofReal c ^ q * ENNReal.ofReal (ivpre_R M κ ω) ^ (2 * q) := fun ω ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num [mul_comm]
  simp_rw [this]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)]
  gcongr

/-- **The measurable majorant** `H = liminf_n (c R_ν² + c R_{ν_n}²)^q` of `|E_ν - I|^q`, where `E_{ν_n} → I` almost surely: its
integral is at most `2^q · 2 c^q K` (Fatou's lemma and `ivbal_rpow_add_le`). -/
theorem ivbal_majorant (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (ξ : Vec d) {χ : Vec d → ℝ} {B S : ℝ}
    (hB : ∀ x, |χ x| ≤ B) {q : ℝ} (hq : 0 < q) (ν : {v : ℝ // 0 < v})
    (hνS : sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 ≤ S)
    (hnS : ∀ᶠ n in atTop, sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0 ≤ S)
    {K : ℝ≥0∞} (hK : ∀ κ : {v : ℝ // 0 < v}, ∫⁻ ω, ENNReal.ofReal (ivpre_R M κ ω) ^ (2 * q) ∂M.P.toMeasure ≤ K)
    (I : (ℤ → ShellField d) → ℝ)
    (hI : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0,
      χ x * (ivbalNu σ₀ n).1 * vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) atTop (𝓝 (I ω))) :
    ∃ H : (ℤ → ShellField d) → ℝ≥0∞, Measurable H ∧ ∫⁻ ω, H ω ∂M.P.toMeasure ≤
      2 ^ q * (ENNReal.ofReal (B * S * vecNormSq ξ) ^ q * K + ENNReal.ofReal (B * S * vecNormSq ξ) ^ q * K) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ENNReal.ofReal |(∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
        I ω| ^ q ≤ H ω := by
  set c := B * S * vecNormSq ξ with hc
  set g : {v : ℝ // 0 < v} → (ℤ → ShellField d) → ℝ≥0∞ :=
    fun κ ω ↦ ENNReal.ofReal c * ENNReal.ofReal (ivpre_R M κ ω) ^ 2 with hg
  have hgm κ : Measurable (g κ) :=
    measurable_const.mul ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M κ)).pow_const 2)
  have hΨm n : Measurable fun ω ↦ (g ν ω + g (ivbalNu σ₀ n) ω) ^ q := ((hgm ν).add (hgm _)).pow_const q
  refine ⟨fun ω ↦ liminf (fun n ↦ (g ν ω + g (ivbalNu σ₀ n) ω) ^ q) atTop, Measurable.liminf hΨm, ?_, ?_⟩
  · refine (lintegral_liminf_le hΨm).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_))
    calc ∫⁻ ω, (g ν ω + g (ivbalNu σ₀ n) ω) ^ q ∂M.P.toMeasure
        ≤ ∫⁻ ω, 2 ^ q * ((g ν ω) ^ q + (g (ivbalNu σ₀ n) ω) ^ q) ∂M.P.toMeasure :=
          lintegral_mono fun ω ↦ ivbal_rpow_add_le _ _ hq
      _ = 2 ^ q * (∫⁻ ω, (g ν ω) ^ q ∂M.P.toMeasure + ∫⁻ ω, (g (ivbalNu σ₀ n) ω) ^ q ∂M.P.toMeasure) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)),
            lintegral_add_left ((hgm ν).pow_const q)]
      _ ≤ _ := by
          gcongr
          · exact ivbal_g_moment M ν c hq.le (hK ν)
          · exact ivbal_g_moment M _ c hq.le (hK _)
  · filter_upwards [hI] with ω hω
    have hB' (κ : {v : ℝ // 0 < v}) (hS : sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 ≤ S) :
        ENNReal.ofReal |∫ x in cube (0 : Vec d) 0, χ x * κ.1 * vecNormSq (ivbalGrad κ ω ξ x)| ≤ g κ ω :=
      ivbal_energy_ofReal M κ ω ξ hB hS
    set Eν : ℝ := ∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x) with hEν
    set φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |Eν - x| ^ q with hφ
    have hφc : Continuous φ :=
      (ENNReal.continuous_rpow_const (y := q)).comp (ENNReal.continuous_ofReal.comp
        (continuous_const.sub continuous_id).abs)
    have hcv : Tendsto (fun n ↦ φ (∫ x in cube (0 : Vec d) 0,
        χ x * (ivbalNu σ₀ n).1 * vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x))) atTop (𝓝 (φ (I ω))) :=
      (hφc.tendsto _).comp hω
    refine le_of_eq_of_le hcv.liminf_eq.symm ?_
    refine liminf_le_liminf (hnS.mono fun n hn ↦ ?_)
    refine ENNReal.rpow_le_rpow ?_ hq.le
    refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add (hB' ν hνS) (hB' _ hn)

/-- `√η · √T ≤ e/2` for `η = (e/2)²/(T+1)`. -/
theorem ivbal_sqrt_arith {e T : ℝ} (he : 0 < e) (hT : 0 ≤ T) :
    Real.sqrt ((e / 2) ^ 2 / (T + 1)) * Real.sqrt T ≤ e / 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  calc Real.sqrt ((e / 2) ^ 2 / (T + 1) * T) ≤ Real.sqrt ((e / 2) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (e / 2)]
    _ = e / 2 := Real.sqrt_sq (by positivity)

/-- **Lemma 7.3, `L^p` convergence of the local energy balance** (`sections/07-inviscid.tex:209`, `223-227`): for every
`ξ`, `χ ∈ C_c^∞(D)` and `p < ∞`, `‖∫_D χ ν|∇u^ν_0[ξ]|² - 𝓘_ξ(χ)‖_{L^p(ℙ)}^p → 0` as `ν ↓ 0`. -/
theorem ivbal_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 → ∀ (ξ : Vec d) (χ : Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ cube (0 : Vec d) 0 →
        ∀ p : ℝ, 0 < p →
          Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal
            |(∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
              ivbalI M.gamma σ₀ ω ξ χ| ^ p ∂M.P.toMeasure) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hC⟩ := ivbal_cauchy d hd cstar hcstar
  obtain ⟨γ₂, h₂, hLim⟩ := ivbal_limit_ae d hd cstar hcstar
  obtain ⟨γ₃, h₃, hMom⟩ := ivpre_R_moments d cstar hcstar.1
  refine ⟨min (min γ₁ γ₂) γ₃, lt_min (lt_min h₁ h₂) h₃,
    fun γ hγ hle M hM hrot s₀ hs σ₀ hσ ξ χ hχ hc hsup p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3⟩ := hle
  obtain ⟨B, hB'⟩ := hc.exists_bound_of_continuous hχ.continuous
  have hB : ∀ x, |χ x| ≤ B := fun x ↦ by simpa using hB' x
  obtain ⟨K, hKt, hK⟩ := hMom γ hγ l3 (2 * (2 * p))
  have hq : 0 < 2 * p := by positivity
  set S : ℝ := σ₀.1 + 1 with hS
  set Kt : ℝ≥0∞ := 2 ^ (2 * p) * (ENNReal.ofReal (B * S * vecNormSq ξ) ^ (2 * p) * K +
    ENNReal.ofReal (B * S * vecNormSq ξ) ^ (2 * p) * K) with hKt'
  have hKtt : Kt ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) <;>
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hKt.ne
  have hI := (hLim γ hγ l2 M hM hrot s₀ hs σ₀ hσ).mono fun ω h ↦ h ξ χ hχ hc hsup
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with rfl | het
  · exact Eventually.of_forall fun _ ↦ le_top
  set e₀ : ℝ := e.toReal with he₀
  have he0 : 0 < e₀ := ENNReal.toReal_pos he.ne' het
  have hee : e = ENNReal.ofReal e₀ := (ENNReal.ofReal_toReal het).symm
  set ε₁ : ℝ := (e₀ / 2) ^ (1 / p) with hε₁
  set η : ℝ := (e₀ / 2) ^ 2 / (Kt.toReal + 1) with hη
  have hε0 : 0 < ε₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη0 : 0 < η := by positivity
  have hsig : ∀ᶠ κ : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 ≤ S :=
    (hs 0).eventually (eventually_le_nhds (by rw [← hσ, hS]; linarith))
  have hnS := (ivbal_nu_tendsto σ₀).eventually hsig
  filter_upwards [hC γ hγ l1 M hM hrot s₀ hs σ₀ hσ ξ χ hχ hc hsup ε₁ η hε0 hη0, hsig] with ν hW hνS
  obtain ⟨W, hWm, hWP, hWae⟩ := hW
  obtain ⟨H, hHm, hHint, hHae⟩ := ivbal_majorant M σ₀ ξ hB hq ν hνS hnS (hK M hM hrot) _ hI
  refine (ivbal_lintegral_split (a := ENNReal.ofReal ε₁ ^ p) hHm hWm ?_).trans ?_
  · filter_upwards [hWae, hHae] with ω h1 h2
    refine ⟨fun hω ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h1 hω)) hp.le, fun _ ↦ ?_⟩
    calc _ = (ENNReal.ofReal |(∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
          ivbalI M.gamma σ₀ ω ξ χ| ^ (2 * p)) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; congr 1; ring
      _ ≤ _ := ENNReal.rpow_le_rpow h2 (by norm_num)
  · have h1 : ENNReal.ofReal ε₁ ^ p = ENNReal.ofReal (e₀ / 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hε0.le hp.le, hε₁, ← Real.rpow_mul (by positivity),
        one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    have h2 : (M.P.toMeasure W) ^ (1 / 2 : ℝ) * (∫⁻ ω, H ω ∂M.P.toMeasure) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (e₀ / 2) := by
      calc _ ≤ ENNReal.ofReal η ^ (1 / 2 : ℝ) * Kt ^ (1 / 2 : ℝ) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hWP (by norm_num)) (ENNReal.rpow_le_rpow hHint (by norm_num))
        _ = ENNReal.ofReal (Real.sqrt η * Real.sqrt Kt.toReal) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hη0.le (by norm_num), ← ENNReal.ofReal_toReal hKtt,
              ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
              ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (ivbal_sqrt_arith he0 ENNReal.toReal_nonneg)
    calc _ ≤ ENNReal.ofReal (e₀ / 2) + ENNReal.ofReal (e₀ / 2) := by rw [h1]; exact add_le_add le_rfl h2
      _ = e := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), hee]; congr 1; ring

end IntermittentField
