module

public import IntermittentField.Frozen.Defs.pairScale
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Heights.Profile

/-! # Pair scales at a maximal scale (Lemma 16.1, the height step)

`sections/13-tree.tex:15-18`. If `‖x - y‖` is comparable to `3^S`, where `S` is the largest of finitely many
scales `s_l` with `s_l - n → ∞`, `m - s_l → ∞`, then the pair scale of `x, y` (both with the scale `n`) is
within a bounded distance of `S`; the height `H_m` is nonincreasing and changes by at most `γ log 3` per
scale, so `H_m(l_{ij}) → min_l lim H_m(s_l)` (the sequence `γ → 0`). -/

public section

open Filter Topology Homogenization IntermittentField

namespace LagrangianIntermittency.Tree

/-- The height at the pair scale of two points at distance comparable to `3^S`, `S` the maximum of the
scales `s_l`, `l ∈ B`, converges to the minimum of the limits of `H_m(s_l)`. -/
theorem tendsto_height_pairScale {d : ℕ} {ι : Type*} (ν γ : ℕ → ℝ) {cstar : ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hc : 0 < cstar) (m n : ℕ → ℤ) (B : Finset ι) (hB : B.Nonempty)
    (s : ℕ → ι → ℤ) (S : ℕ → ℤ) (hS : ∀ N, ∀ l ∈ B, s N l ≤ S N) (hS' : ∀ N, ∃ l ∈ B, s N l = S N)
    (θ : ι → ℝ) (hsn : ∀ l ∈ B, Tendsto (fun N ↦ s N l - n N) atTop atTop)
    (hms : ∀ l ∈ B, Tendsto (fun N ↦ m N - s N l) atTop atTop)
    (hθ : ∀ l ∈ B, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (x y : ℕ → Vec d) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hxy : ∀ᶠ N in atTop, ρ₁ * (3 : ℝ) ^ S N ≤ ‖x N - y N‖ ∧ ‖x N - y N‖ ≤ ρ₂ * (3 : ℝ) ^ S N) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (pairScale (m N) (x N) (y N) (n N) (n N)))
      atTop (𝓝 (B.inf' hB θ)) := by
  obtain ⟨l₀, hl₀⟩ := hB
  have hSn : Tendsto (fun N ↦ S N - n N) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ by linarith [hS N l₀ hl₀]) (hsn l₀ hl₀)
  have hmS : Tendsto (fun N ↦ m N - S N) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    have : ∀ᶠ N in atTop, ∀ l ∈ B, k ≤ m N - s N l :=
      (eventually_all_finset B).2 fun l hl ↦ tendsto_atTop.1 (hms l hl) k
    filter_upwards [this] with N hN
    obtain ⟨l, hl, hlS⟩ := hS' N
    rw [← hlS]; exact hN l hl
  obtain ⟨a, ha1, -⟩ := exists_mem_Ico_zpow hρ₁ (by norm_num : (1 : ℝ) < 3)
  obtain ⟨b, -, hb2⟩ := exists_mem_Ioc_zpow (hρ₁.trans_le hρ) (by norm_num : (1 : ℝ) < 3)
  have hb2' : ρ₂ ≤ (3 : ℝ) ^ (b + 1) := hb2
  set K : ℤ := |a| + |b + 1| with hK
  -- the pair scale is within `K` of `S`
  have hell : ∀ᶠ N in atTop, pairScale (m N) (x N) (y N) (n N) (n N) ∈ Set.Icc (S N + a) (S N + (b + 1)) ∧
      S N + (b + 1) ≤ m N - 2 := by
    filter_upwards [hxy, tendsto_atTop.1 hSn (|a| + 1), tendsto_atTop.1 hmS (|b + 1| + 2)] with
      N hN h1 h2
    have h3 : (0 : ℝ) < 3 := by norm_num
    have hlow : (3 : ℝ) ^ (S N + a) ≤ ‖x N - y N‖ := by
      rw [zpow_add₀ h3.ne']; nlinarith [zpow_pos h3 (S N)]
    have hup : ‖x N - y N‖ ≤ (3 : ℝ) ^ (S N + (b + 1)) := by
      rw [zpow_add₀ h3.ne']; nlinarith [zpow_pos h3 (S N)]
    have hn3 : (3 : ℝ) ^ n N < (3 : ℝ) ^ (S N + a) :=
      zpow_lt_zpow_right₀ (by norm_num) (by linarith [neg_abs_le a])
    have hmax : max (max ((3 : ℝ) ^ n N) ((3 : ℝ) ^ n N)) ‖x N - y N‖ = ‖x N - y N‖ := by
      rw [max_self]; exact max_eq_right (by linarith)
    have hpos : (0 : ℝ) < ‖x N - y N‖ := lt_of_lt_of_le (zpow_pos h3 _) hlow
    have hlog1 : ((S N + a : ℤ) : ℝ) ≤ Real.logb 3 ‖x N - y N‖ := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_intCast]; exact hlow
    have hlog2 : Real.logb 3 ‖x N - y N‖ ≤ ((S N + (b + 1) : ℤ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_intCast]; exact hup
    have hc1 : S N + a ≤ ⌈Real.logb 3 ‖x N - y N‖⌉ := by exact_mod_cast hlog1.trans (Int.le_ceil _)
    have hc2 : ⌈Real.logb 3 ‖x N - y N‖⌉ ≤ S N + (b + 1) := Int.ceil_le.2 hlog2
    have hm2 : S N + (b + 1) ≤ m N - 2 := by linarith [neg_abs_le (b + 1), le_abs_self (b + 1)]
    refine ⟨?_, hm2⟩
    unfold pairScale
    rw [hmax, min_eq_right (hc2.trans hm2)]
    exact ⟨hc1, hc2⟩
  have hS2 : ∀ᶠ N in atTop, S N ≤ m N - 2 := by
    filter_upwards [tendsto_atTop.1 hmS 2] with N hN using by linarith
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hdiff : ∀ᶠ N in atTop, ‖height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (x N) (y N) (n N) (n N)) - height (ν N) (γ N) cstar (m N) (S N)‖ ≤
        γ N * K * Real.log 3 := by
    filter_upwards [hell, hS2] with N hN hSm
    set ℓ := pairScale (m N) (x N) (y N) (n N) (n N) with hℓ
    have hℓm : ℓ ≤ m N - 2 := by linarith [hN.1.2, hN.2]
    have hKℓ : ((|ℓ - S N| : ℤ) : ℝ) ≤ K := by
      have : |ℓ - S N| ≤ K := by
        rw [abs_le]; constructor <;> linarith [hN.1.1, hN.1.2, neg_abs_le a, le_abs_self (b + 1),
          neg_abs_le (b + 1), le_abs_self a, abs_nonneg a, abs_nonneg (b + 1)]
      exact_mod_cast this
    rw [Real.norm_eq_abs]
    have hg := hγ N
    have hγL : 0 ≤ γ N * Real.log 3 := by positivity
    rcases le_total ℓ (S N) with h | h
    · obtain ⟨h1, h2⟩ := height_sub_mem (ν := ν N) hg hc h hSm
      have : ((S N : ℝ) - ℓ) = ((|ℓ - S N| : ℤ) : ℝ) := by
        rw [abs_of_nonpos (by omega)]; push_cast; ring
      rw [abs_of_nonneg h1]
      rw [this] at h2
      nlinarith [mul_nonneg hγL (sub_nonneg.2 hKℓ)]
    · obtain ⟨h1, h2⟩ := height_sub_mem (ν := ν N) hg hc h hℓm
      have : ((ℓ : ℝ) - S N) = ((|ℓ - S N| : ℤ) : ℝ) := by
        rw [abs_of_nonneg (by omega)]; push_cast; ring
      rw [abs_of_nonpos (by linarith)]
      rw [this] at h2
      nlinarith [mul_nonneg hγL (sub_nonneg.2 hKℓ)]
  have h0 : Tendsto (fun N ↦ γ N * K * Real.log 3) atTop (𝓝 0) := by
    simpa using (hγ0.mul_const (K : ℝ)).mul_const (Real.log 3)
  have hd0 : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (x N) (y N) (n N) (n N)) - height (ν N) (γ N) cstar (m N) (S N)) atTop (𝓝 0) :=
    squeeze_zero_norm' hdiff h0
  have hinf : Tendsto (fun N ↦ B.inf' ⟨l₀, hl₀⟩ (fun l ↦ height (ν N) (γ N) cstar (m N) (s N l)))
      atTop (𝓝 (B.inf' ⟨l₀, hl₀⟩ θ)) :=
    Filter.Tendsto.finset_inf'_nhds_apply ⟨l₀, hl₀⟩ hθ
  have hHS : ∀ᶠ N in atTop, B.inf' ⟨l₀, hl₀⟩ (fun l ↦ height (ν N) (γ N) cstar (m N) (s N l)) =
      height (ν N) (γ N) cstar (m N) (S N) := by
    filter_upwards [hS2] with N hSm
    obtain ⟨l, hl, hlS⟩ := hS' N
    refine le_antisymm ((Finset.inf'_le _ hl).trans_eq (by rw [hlS])) (Finset.le_inf' _ _ fun l' hl' ↦ ?_)
    have := (height_sub_mem (ν := ν N) (hγ N) hc (hS N l' hl') hSm).1
    linarith
  have := (hinf.congr' hHS).add hd0
  simpa using this.congr (fun N ↦ by ring)

end LagrangianIntermittency.Tree
