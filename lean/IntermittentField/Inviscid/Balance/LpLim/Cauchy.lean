module

public import IntermittentField.Inviscid.Balance.LpLim.Small
public import IntermittentField.Inviscid.Balance.Lp.Ae
import IntermittentField.Inviscid.Limit.Bounds
import IntermittentField.Inviscid.Balance.Event.Prob

/-!
# Cauchy in probability for `∫_D χ ν|∇u^ν|²` as `ν ↓ 0` (Lemma 7.3, last paragraph)

`sections/07-inviscid.tex:224-227`. `ivbal_cauchy`: for `ε, η > 0` and every small `ν` there is a measurable `W` with
`ℙ(W) ≤ η` and `|E_ν - 𝓘_ξ(χ)| ≤ ε` almost surely off `W`. Off the event `Q_n` (multiplier event, `K + R² ≤ A` at
`ν, ν_n`, `‖u^ν - u^{ν_n}‖_∞ ≤ δ`) one has `|E_ν - E_{ν_n}| ≤ ε` (`ivbal_diff_small`) once `ν_n ≤ ν ≤ ν₁`;
`ℙ(Q_nᶜ) ≤ η` by Markov's inequality for `Y = K + R²` (`ivbal_moment_Y`), the pair bound (e.A.pair) (`ivlim_pair_all`)
and `ivbalGood_prob`; `W = liminf_n Q_nᶜ`, and `E_{ν_n} → 𝓘_ξ(χ)` almost surely (`ivbal_limit_ae`) passes to the
frequent `n` with `ω ∈ Q_n`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- `ℙ(liminf_n S_n) ≤ c` if `ℙ(S_n) ≤ c` for large `n` (no measurability needed). -/
theorem ivbal_measure_liminf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : ℕ → Set Ω} {c : ℝ≥0∞}
    {n₀ : ℕ} (h : ∀ n, n₀ ≤ n → P (S n) ≤ c) : P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), S n) ≤ c := by
  have hm : Monotone fun N : ℕ ↦ ⋂ n, ⋂ (_ : N ≤ n), S n := fun N N' h ω hω ↦ by
    simp only [Set.mem_iInter] at hω ⊢; exact fun n hn ↦ hω n (h.trans hn)
  rw [hm.measure_iUnion]
  exact iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset (max N n₀) (le_max_left _ _))).trans
    (h _ (le_max_right _ _))

/-- Markov's inequality for a measurable `[0,∞]`-valued function. -/
theorem ivbal_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ≥0∞} (h0 : c ≠ 0) (htop : c ≠ ⊤) : P {ω | c < f ω} ≤ (∫⁻ ω, f ω ∂P) / c :=
  (measure_mono (fun ω (hω : c < f ω) ↦ (le_of_lt hω : c ≤ f ω))).trans
    (meas_ge_le_lintegral_div hf.aemeasurable h0 htop)

/-- **Cauchy in probability** (07:224-227): see the module docstring. -/
theorem ivbal_cauchy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 → ∀ (ξ : Vec d) (χ : Vec d → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ cube (0 : Vec d) 0 →
        ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)),
          ∃ W : Set (ℤ → ShellField d), MeasurableSet W ∧ M.P.toMeasure W ≤ ENNReal.ofReal η ∧
            ∀ᵐ ω ∂M.P.toMeasure, ω ∉ W →
              |(∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) -
                ivbalI M.gamma σ₀ ω ξ χ| ≤ ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hLim⟩ := ivbal_limit_ae d hd cstar hcstar
  obtain ⟨γ₂, h₂, hY⟩ := ivbal_moment_Y d hd cstar hcstar.1
  obtain ⟨γ₃, h₃, hPair⟩ := ivlim_pair_all d hd cstar hcstar.1
  refine ⟨min (min γ₁ γ₂) (min γ₃ (1 / 32)), lt_min (lt_min h₁ h₂) (lt_min h₃ (by norm_num)),
    fun γ hγ hle M hM hrot s₀ hs σ₀ hσ ξ χ hχ hc hsup ε η hε hη ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hle
  have hMγ : M.gamma = γ := hM.1
  have hγ' : 0 < M.gamma ∧ M.gamma ≤ 1 / 32 := ⟨hMγ ▸ hγ, hMγ ▸ l4⟩
  have hae := hLim γ hγ l1 M hM hrot s₀ hs σ₀ hσ
  obtain ⟨Cb, hCb, hCbd⟩ := hY γ hγ l2 (ivbalExp M) (by rw [ivbalExp, hMγ]; linarith)
  obtain ⟨κ₀, Cp, hκ, hP⟩ := hPair γ hγ l3
  have hCb' : Cb = ENNReal.ofReal Cb.toReal := (ENNReal.ofReal_toReal hCb).symm
  set A : ℝ := max 1 (4 * Cb.toReal / η) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  obtain ⟨L, hL⟩ := ivbalGood_prob M hM hcstar.1 hγ' hχ hc (ε := ENNReal.ofReal (η / 4)) (by positivity)
  set S : ℝ := σ₀.1 + 1 with hS
  obtain ⟨δ, ν₁, hδ, hν₁, hsmall⟩ := ivbal_diff_small M hγ' ξ hχ hc hsup L A S (by have := σ₀.2; positivity) hA1 hε
  -- the filter facts
  have hlim0 : Tendsto (fun κ : {v : ℝ // 0 < v} ↦ κ.1) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hsig : ∀ᶠ κ : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      sigmaBar { M with nu := κ.1, nu_pos := κ.2 } 0 ≤ S :=
    (hs 0).eventually (eventually_le_nhds (by rw [← hσ, hS]; linarith))
  have hev1 : ∀ᶠ κ : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)), κ.1 ≤ min ν₁ σ₀.1 :=
    hlim0.eventually (eventually_le_nhds (lt_min hν₁ σ₀.2))
  have hev3 : ∀ᶠ κ : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] (0 : ℝ)),
      Cp * vecNorm ξ * (κ.1 / σ₀.1) ^ κ₀ / δ ≤ η / 4 := by
    have h := ((hlim0.div_const σ₀.1).rpow_const (Or.inr hκ.1.le)).const_mul (Cp * vecNorm ξ) |>.div_const δ
    simp only [zero_div, Real.zero_rpow hκ.1.ne', mul_zero] at h
    exact h.eventually (eventually_le_nhds (by positivity))
  have hν : Tendsto (fun k ↦ (ivbalNu σ₀ k).1) atTop (𝓝 0) := by
    simp only [ivbalNu]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hν' : Tendsto (ivbalNu σ₀) atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hν, Eventually.of_forall fun k ↦ (ivbalNu σ₀ k).2⟩)
  filter_upwards [hev1, hev3, hsig] with ν hν1 hν3 hνS
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hν.eventually (eventually_le_nhds ν.2)).and (hν'.eventually hsig))
  set Q : ℕ → Set (ℤ → ShellField d) := fun n ↦ {ω | ivbalGood M χ L ω ∧ ivbalY M ν ω ≤ ENNReal.ofReal A ∧
    ivbalY M (ivbalNu σ₀ n) ω ≤ ENNReal.ofReal A ∧ ivbalDiff ν (ivbalNu σ₀ n) ω ξ ≤ ENNReal.ofReal δ} with hQ
  refine ⟨⋃ N, ⋂ n, ⋂ (_ : N ≤ n), (Q n)ᶜ, ?_, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    refine MeasurableSet.compl ?_
    exact ((measurableSet_ivbalGood M χ L).inter ((measurableSet_le (ivbal_measurable_Y M ν) measurable_const).inter
      ((measurableSet_le (ivbal_measurable_Y M _) measurable_const).inter
        (measurableSet_le (ivbal_measurable_diff ν _ ξ) measurable_const))))
  · refine ivbal_measure_liminf_le (n₀ := n₀) fun n hn ↦ ?_
    obtain ⟨hn1, hn2⟩ := hn₀ n hn
    have hA0 : 0 < A := by linarith
    have hcA : Cb.toReal / A ≤ η / 4 := by
      rw [div_le_iff₀ hA0]
      have : 4 * Cb.toReal / η ≤ A := le_max_right _ _
      rw [div_le_iff₀ hη] at this
      linarith
    have hMk (κ : {v : ℝ // 0 < v}) : M.P.toMeasure {ω | ENNReal.ofReal A < ivbalY M κ ω} ≤
        ENNReal.ofReal (η / 4) := by
      refine (ivbal_markov (ivbal_measurable_Y M κ) (by simpa using hA0) ENNReal.ofReal_ne_top).trans ?_
      refine (ENNReal.div_le_div_right (hCbd M hM hrot κ) _).trans ?_
      rw [hCb', ← ENNReal.ofReal_div_of_pos hA0]
      exact ENNReal.ofReal_le_ofReal hcA
    have hΔ : M.P.toMeasure {ω | ENNReal.ofReal δ < ivbalDiff ν (ivbalNu σ₀ n) ω ξ} ≤ ENNReal.ofReal (η / 4) := by
      refine (ivbal_markov (ivbal_measurable_diff ν _ ξ) (by simpa using hδ) ENNReal.ofReal_ne_top).trans ?_
      have hp := hP M hM hrot s₀ hs 0 ξ (ivbalNu σ₀ n) ν hn1 (by rw [← hσ]; exact hν1.trans (min_le_right _ _))
      refine (ENNReal.div_le_div_right hp _).trans ?_
      rw [← ENNReal.ofReal_div_of_pos hδ, ← hσ]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [zpow_zero] using hν3
    have hsub : (Q n)ᶜ ⊆ ({ω | ivbalGood M χ L ω}ᶜ ∪ {ω | ENNReal.ofReal A < ivbalY M ν ω}) ∪
        ({ω | ENNReal.ofReal A < ivbalY M (ivbalNu σ₀ n) ω} ∪
          {ω | ENNReal.ofReal δ < ivbalDiff ν (ivbalNu σ₀ n) ω ξ}) := by
      intro ω hω
      simp only [hQ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, Set.mem_union] at hω ⊢
      tauto
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
    have := add_le_add (add_le_add hL (hMk ν)) (add_le_add (hMk (ivbalNu σ₀ n)) hΔ)
    refine this.trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  · filter_upwards [hae] with ω hω hnW
    have hlim := hω ξ χ hχ hc hsup
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, not_exists, not_forall, not_not] at hnW
    have hfr : ∃ᶠ n in atTop, n₀ ≤ n ∧ ω ∈ Q n :=
      frequently_atTop.2 fun N ↦ by
        obtain ⟨n, hn, hnQ⟩ := hnW (max N n₀)
        exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hnQ⟩
    have hcl : IsClosed {x : ℝ | |(∫ x in cube (0 : Vec d) 0, χ x * ν.1 * vecNormSq (ivbalGrad ν ω ξ x)) - x| ≤ ε} :=
      isClosed_le (continuous_const.sub continuous_id).abs continuous_const
    refine (hcl.mem_of_frequently_of_tendsto (x := ivbalI M.gamma σ₀ ω ξ χ)
      (f := fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * (ivbalNu σ₀ n).1 * vecNormSq (ivbalGrad (ivbalNu σ₀ n) ω ξ x))
      (b := atTop) (hfr.mono fun n ⟨hn, hg, h1, h2, h3⟩ ↦ ?_) hlim :)
    obtain ⟨hn1, hn2⟩ := hn₀ n hn
    exact hsmall ω hg ν (ivbalNu σ₀ n) (hν1.trans (min_le_left _ _)) ((hn1.trans hν1).trans (min_le_left _ _))
      hνS hn2 h1 h2 h3

end IntermittentField
