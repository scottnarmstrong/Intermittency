module

public import IntermittentField.Genealogy.Config.Subseq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # The largest scales (Step 2 of Lemma 9.2, 06:66-70)

Abstract scale data `l N i j` (the pair scales `l_ij` of the `N`th model), the block length `h N`
and the heights `H N`. After passing to a subsequence, there are the largest scale `l_+`, the smallest
scale `l_-` of the scales within `O(h)` of `l_+`, and the common limit `λ_*` of the heights of the
scales in `[l_-, l_+]`. -/

public section

open Filter Topology

namespace IntermittentField

private theorem gnsplit_const_subseq {F : Type*} [Finite F] (f : ℕ → F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, ∀ N, f (φ N) = c := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  have : ∃ᶠ N in atTop, f N = c := Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hc)
  obtain ⟨φ, hφ, h⟩ := Filter.extraction_of_frequently_atTop this
  exact ⟨φ, hφ, c, h⟩

/-- A sequence converging in `[-∞, ∞]` is bounded above eventually, or tends to `+∞`. -/
private theorem gnsplit_dichotomy {a : ℕ → ℝ} {L : EReal}
    (ha : Tendsto (fun N ↦ (a N : EReal)) atTop (𝓝 L)) :
    (∃ C : ℝ, ∀ᶠ N in atTop, a N ≤ C) ∨ Tendsto a atTop atTop := by
  by_cases hL : L = ⊤
  · exact Or.inr (EReal.tendsto_coe_nhds_top_iff.1 (hL ▸ ha))
  · obtain ⟨x, hx, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 hL)
    refine Or.inl ⟨x, ?_⟩
    filter_upwards [ha (Iio_mem_nhds hx)] with N hN
    exact (EReal.coe_lt_coe_iff.1 hN).le


/-- Step 2 of Lemma 9.2 (06:66-70). For scale data `l N i j ≤ m N - 2`, block lengths `h N > 0` and heights
`H N` with `γ N * h N → 0`, the Lipschitz bound (e.gen.lip) and `H N (l N i j) → lam i j`, there is a
subsequence `φ` and, along it: the largest scale `lp = l_+` (attained at a fixed pair); the set `near` of
pairs `(i, j)` with `(l_+ - l_ij)/h` bounded; the smallest scale `lm = l_-` of those, with `(l_+ - l_-)/h`
bounded; every scale of the near pairs in `[l_-, l_+]`, every other one at most `l_- - B h` (any `B`,
eventually); `λ_* = lim H(l_+)`, `λ_ij ≥ λ_*` for all pairs and `λ_ij = λ_*` for near pairs; and
`(m - 2 - l_+)/h` tends to `∞` or is bounded. -/
theorem gnsplit_config {k : ℕ} [NeZero k] (l : ℕ → Fin k → Fin k → ℤ) (m : ℕ → ℤ)
    (hl : ∀ N i j, l N i j ≤ m N - 2) (h : ℕ → ℝ) (hpos : ∀ N, 0 < h N) (γ : ℕ → ℝ)
    (hγ : ∀ N, 0 ≤ γ N)
    (hγh : Tendsto (fun N ↦ γ N * h N) atTop (𝓝 0)) (H : ℕ → ℤ → ℝ)
    (hlip : ∀ N (a b : ℤ), a ≤ b → b ≤ m N - 2 →
      0 ≤ H N a - H N b ∧ H N a - H N b ≤ γ N * ((b : ℝ) - a) * Real.log 3)
    (lam : Fin k → Fin k → ℝ)
    (hlim : ∀ i j, Tendsto (fun N ↦ H N (l N i j)) atTop (𝓝 (lam i j))) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (lp lm : ℕ → ℤ) (near : Fin k → Fin k → Prop)
      (ip jp : Fin k) (lstar : ℝ),
      (∀ N, l (φ N) ip jp = lp N ∧ ∀ i j, l (φ N) i j ≤ lp N) ∧
      (∀ i j, near i j ↔ ∃ C : ℝ, ∀ᶠ N in atTop, ((lp N - l (φ N) i j : ℤ) : ℝ) ≤ C * h (φ N)) ∧
      (∀ N, lm N ≤ lp N) ∧ (∃ C : ℝ, ∀ᶠ N in atTop, ((lp N - lm N : ℤ) : ℝ) ≤ C * h (φ N)) ∧
      (∀ i j, near i j → ∀ N, lm N ≤ l (φ N) i j) ∧
      (∀ B : ℝ, ∀ᶠ N in atTop, ∀ i j, ¬ near i j →
        ((l (φ N) i j : ℤ) : ℝ) ≤ lm N - B * h (φ N)) ∧
      (∀ᶠ N in atTop, ∀ i j, near i j ↔ lm N ≤ l (φ N) i j) ∧
      Tendsto (fun N ↦ H (φ N) (lp N)) atTop (𝓝 lstar) ∧ (∀ i j, lstar ≤ lam i j) ∧
      (∀ i j, near i j → lam i j = lstar) ∧
      (Tendsto (fun N ↦ ((m (φ N) - 2 - lp N : ℤ) : ℝ) / h (φ N)) atTop atTop ∨
        ∃ C : ℝ, ∀ᶠ N in atTop, ((m (φ N) - 2 - lp N : ℤ) : ℝ) ≤ C * h (φ N)) := by
  classical
  have hmax : ∀ N, ∃ p : Fin k × Fin k, ∀ q : Fin k × Fin k, l N q.1 q.2 ≤ l N p.1 p.2 := fun N ↦ by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
      (fun q : Fin k × Fin k ↦ l N q.1 q.2) Finset.univ_nonempty
    exact ⟨p, fun q ↦ hp q (Finset.mem_univ _)⟩
  choose pm hpm using hmax
  obtain ⟨φ₁, hφ₁, p, hp⟩ := gnsplit_const_subseq pm
  set a : Option (Fin k × Fin k) → ℕ → ℝ := fun x N ↦ match x with
    | none => ((m (φ₁ N) - 2 - l (φ₁ N) p.1 p.2 : ℤ) : ℝ) / h (φ₁ N)
    | some q => ((l (φ₁ N) p.1 p.2 - l (φ₁ N) q.1 q.2 : ℤ) : ℝ) / h (φ₁ N) with ha
  obtain ⟨φ₂, hφ₂, hL⟩ := gnsplit_exists_subseq (fun x N ↦ (a x N : EReal))
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  have hdich : ∀ x, (∃ C : ℝ, ∀ᶠ N in atTop, a x (φ₂ N) ≤ C) ∨
      Tendsto (fun N ↦ a x (φ₂ N)) atTop atTop := fun x ↦
    gnsplit_dichotomy (hL x).choose_spec
  set lp : ℕ → ℤ := fun N ↦ l (φ₁ (φ₂ N)) p.1 p.2 with hlp
  have hmaxN : ∀ N (i j : Fin k), l (φ₁ (φ₂ N)) i j ≤ lp N := fun N i j ↦ by
    have := hpm (φ₁ (φ₂ N)) (i, j)
    rwa [hp (φ₂ N)] at this
  have hh0 : ∀ N, h (φ₁ (φ₂ N)) ≠ 0 := fun N ↦ (hpos _).ne'
  let near : Fin k → Fin k → Prop := fun i j ↦
    ∃ C : ℝ, ∀ᶠ N in atTop, ((lp N - l (φ₁ (φ₂ N)) i j : ℤ) : ℝ) ≤ C * h (φ₁ (φ₂ N))
  have hnear_p : near p.1 p.2 := ⟨0, Eventually.of_forall fun N ↦ by simp [lp]⟩
  have hfar : ∀ i j, ¬ near i j →
      Tendsto (fun N ↦ ((lp N - l (φ₁ (φ₂ N)) i j : ℤ) : ℝ) / h (φ₁ (φ₂ N))) atTop atTop := by
    intro i j hn
    rcases hdich (some (i, j)) with ⟨C, hC⟩ | ht
    · refine absurd ⟨C, ?_⟩ hn
      filter_upwards [hC] with N hN
      exact (div_le_iff₀ (hpos _)).1 hN
    · exact ht
  let S : Finset (Fin k × Fin k) := Finset.univ.filter fun q ↦ near q.1 q.2
  have hSne : S.Nonempty := ⟨p, by simpa [S] using hnear_p⟩
  let lm : ℕ → ℤ := fun N ↦ S.inf' hSne fun q ↦ l (φ₁ (φ₂ N)) q.1 q.2
  have hlm_le : ∀ i j, near i j → ∀ N, lm N ≤ l (φ₁ (φ₂ N)) i j := fun i j hn N ↦
    Finset.inf'_le (fun q : Fin k × Fin k ↦ l (φ₁ (φ₂ N)) q.1 q.2)
      (show (i, j) ∈ S by simpa [S] using hn)
  let Cf : Fin k × Fin k → ℝ := fun q ↦ if hq : near q.1 q.2 then hq.choose else 0
  have hCf : ∀ q : Fin k × Fin k, near q.1 q.2 → ∀ᶠ N in atTop,
      ((lp N - l (φ₁ (φ₂ N)) q.1 q.2 : ℤ) : ℝ) ≤ Cf q * h (φ₁ (φ₂ N)) := fun q hq ↦ by
    simpa [Cf, hq] using hq.choose_spec
  have hev : ∀ᶠ N in atTop, ∀ q : Fin k × Fin k, near q.1 q.2 →
      ((lp N - l (φ₁ (φ₂ N)) q.1 q.2 : ℤ) : ℝ) ≤ Cf q * h (φ₁ (φ₂ N)) :=
    Filter.eventually_all.2 fun q ↦ by
      by_cases hq : near q.1 q.2
      · filter_upwards [hCf q hq] with N hN _ using hN
      · exact Eventually.of_forall fun N hq' ↦ absurd hq' hq
  set C₀ : ℝ := ∑ q, |Cf q| with hC₀
  have hlm_bd : ∀ᶠ N in atTop, ((lp N - lm N : ℤ) : ℝ) ≤ C₀ * h (φ₁ (φ₂ N)) := by
    filter_upwards [hev] with N hN
    obtain ⟨q, hqS, hq⟩ := Finset.exists_mem_eq_inf' hSne
      (fun q : Fin k × Fin k ↦ l (φ₁ (φ₂ N)) q.1 q.2)
    have hqn : near q.1 q.2 := by simpa [S] using hqS
    have h1 : |Cf q| ≤ C₀ := Finset.single_le_sum (f := fun q ↦ |Cf q|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q)
    have h2 := hN q hqn
    have : lm N = l (φ₁ (φ₂ N)) q.1 q.2 := hq
    rw [this]
    exact h2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (hpos _).le)
  have hfarB : ∀ B : ℝ, ∀ᶠ N in atTop, ∀ i j, ¬ near i j →
      ((l (φ₁ (φ₂ N)) i j : ℤ) : ℝ) ≤ lm N - B * h (φ₁ (φ₂ N)) := by
    intro B
    have hall : ∀ᶠ N in atTop, ∀ q : Fin k × Fin k, ¬ near q.1 q.2 →
        B + C₀ ≤ ((lp N - l (φ₁ (φ₂ N)) q.1 q.2 : ℤ) : ℝ) / h (φ₁ (φ₂ N)) :=
      Filter.eventually_all.2 fun q ↦ by
        by_cases hq : near q.1 q.2
        · exact Eventually.of_forall fun N hq' ↦ absurd hq hq'
        · filter_upwards [(hfar q.1 q.2 hq).eventually_ge_atTop (B + C₀)] with N hN _ using hN
    filter_upwards [hall, hlm_bd] with N h1 h2 i j hij
    have h3 := (le_div_iff₀ (hpos (φ₁ (φ₂ N)))).1 (h1 (i, j) hij)
    push_cast at h2 h3
    nlinarith
  refine ⟨φ₁ ∘ φ₂, hφ, lp, lm, near, p.1, p.2, lam p.1 p.2, fun N ↦ ⟨rfl, hmaxN N⟩,
    fun i j ↦ Iff.rfl, fun N ↦ ?_, ⟨C₀, hlm_bd⟩, hlm_le, hfarB, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlm_le p.1 p.2 hnear_p N
  · filter_upwards [hfarB 1] with N hN i j
    refine ⟨fun hn ↦ hlm_le i j hn N, fun hle ↦ ?_⟩
    by_contra hn
    have := hN i j hn
    have := hpos (φ₁ (φ₂ N))
    have hle' : (lm N : ℝ) ≤ l (φ₁ (φ₂ N)) i j := by exact_mod_cast hle
    linarith
  · exact (hlim p.1 p.2).comp hφ.tendsto_atTop
  · intro i j
    refine le_of_tendsto_of_tendsto' ((hlim p.1 p.2).comp hφ.tendsto_atTop)
      ((hlim i j).comp hφ.tendsto_atTop) fun N ↦ ?_
    have := (hlip (φ₁ (φ₂ N)) (l (φ₁ (φ₂ N)) i j) (lp N) (hmaxN N i j) (hl _ p.1 p.2)).1
    simp only [Function.comp]
    linarith
  · intro i j ⟨C, hC⟩
    have hγh' : Tendsto (fun N ↦ γ (φ₁ (φ₂ N)) * h (φ₁ (φ₂ N))) atTop (𝓝 0) :=
      hγh.comp hφ.tendsto_atTop
    have hz : Tendsto (fun N ↦ H (φ₁ (φ₂ N)) (l (φ₁ (φ₂ N)) i j) - H (φ₁ (φ₂ N)) (lp N)) atTop
        (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N ↦
        (hlip _ _ _ (hmaxN N i j) (hl _ p.1 p.2)).1) ?_
        (by simpa using hγh'.mul_const (C * Real.log 3))
      filter_upwards [hC] with N hN
      have h4 := (hlip (φ₁ (φ₂ N)) _ _ (hmaxN N i j) (hl _ p.1 p.2)).2
      have h5 : γ (φ₁ (φ₂ N)) * ((lp N : ℝ) - l (φ₁ (φ₂ N)) i j) ≤
          γ (φ₁ (φ₂ N)) * (C * h (φ₁ (φ₂ N))) :=
        mul_le_mul_of_nonneg_left (by push_cast at hN; linarith) (hγ _)
      have h6 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      calc _ ≤ γ (φ₁ (φ₂ N)) * ((lp N : ℝ) - l (φ₁ (φ₂ N)) i j) * Real.log 3 := h4
        _ ≤ γ (φ₁ (φ₂ N)) * (C * h (φ₁ (φ₂ N))) * Real.log 3 :=
          mul_le_mul_of_nonneg_right h5 h6
        _ = _ := by ring
    have := hz.add ((hlim p.1 p.2).comp hφ.tendsto_atTop)
    rw [zero_add] at this
    refine tendsto_nhds_unique ((hlim i j).comp hφ.tendsto_atTop) (this.congr fun N ↦ ?_)
    simp [lp]
  · rcases hdich none with ⟨C, hC⟩ | ht
    · refine Or.inr ⟨C, ?_⟩
      filter_upwards [hC] with N hN
      exact (div_le_iff₀ (hpos _)).1 hN
    · exact Or.inl ht

end IntermittentField
