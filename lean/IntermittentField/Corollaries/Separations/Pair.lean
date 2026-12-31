module

public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.pairScale
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Genealogy.Split.Step4.Main.Helpers
import IntermittentField.Heights.Profile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The pair scales of the points `x_j = x₁ + r_j` (Corollary 3.11)

`r_j = √2 ∑_{l<j} 3^{s_l} G_l` (`e.st.points`). For `G` such that, for `i < j`, the sum of the `G_l`
over the indices `l ∈ [i, j)` at which `θ_l` is smallest is nonzero, the height at the pair scale of
`x_i, x_j` tends to `min_{i ≤ l < j} θ_l` (`06-genealogy.tex:148`): if the heights at two scales have
different limits, the scales drift apart (`e.gen.lip`); heights at scales at a bounded distance have
the same limit; and the pair scale of two points at distance `≈ 3^q` is within a bounded distance of `q`.
-/

public section

open Filter Topology Homogenization AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

/-- The offsets `r_j = √2 ∑_{l<j} 3^{s_l} G_l` of the points `x_j = x₁ + r_j` (`e.st.points`). -/
@[expose] def crsepnOff (s : Fin (r - 1) → ℤ) (G : Fin (r - 1) → Vec d) (j : Fin r) : Vec d :=
  Real.sqrt 2 • ∑ l : Fin (r - 1), if (l : ℕ) < j then (3 : ℝ) ^ s l • G l else 0

private theorem crsepnOff_sub (s : Fin (r - 1) → ℤ) (G : Fin (r - 1) → Vec d) {i j : Fin r}
    (hij : i ≤ j) : crsepnOff s G j - crsepnOff s G i = Real.sqrt 2 • ∑ l : Fin (r - 1),
      if (i : ℕ) ≤ l ∧ (l : ℕ) < j then (3 : ℝ) ^ s l • G l else 0 := by
  unfold crsepnOff
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have : (i : ℕ) ≤ j := hij
  split_ifs <;> simp_all <;> omega

theorem crsepn_tendsto_zpow {u : ℕ → ℤ} (h : Tendsto u atTop atBot) :
    Tendsto (fun N ↦ (3 : ℝ) ^ u N) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_intCast] using
    (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp (tendsto_intCast_atBot_iff.2 h)

variable {ν γ : ℕ → ℝ} {cstar : ℝ} {m : ℕ → ℤ}

/-- If the heights at the scales `a N` and `b N` have limits `α > β`, then `b N − a N → ∞`. -/
private theorem crsepn_gap (hc : 0 < cstar) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    {a b : ℕ → ℤ} (ha : ∀ N, a N ≤ m N - 2) (hb : ∀ N, b N ≤ m N - 2) {α β : ℝ} (hαβ : β < α)
    (hA : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (a N)) atTop (𝓝 α))
    (hB : Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (b N)) atTop (𝓝 β)) :
    Tendsto (fun N ↦ a N - b N) atTop atBot := by
  refine tendsto_atBot.2 fun K ↦ ?_
  have hK : (0 : ℝ) < max (-(K : ℝ)) 1 := lt_max_of_lt_right one_pos
  have h1 : ∀ᶠ N in atTop, (α - β) / 2 < height (ν N) (γ N) cstar (m N) (a N) -
      height (ν N) (γ N) cstar (m N) (b N) :=
    (hA.sub hB).eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ N in atTop, γ N * Real.log 3 < (α - β) / 2 / max (-(K : ℝ)) 1 := by
    have : Tendsto (fun N ↦ γ N * Real.log 3) atTop (𝓝 0) := by simpa using hγ0.mul_const (Real.log 3)
    exact this.eventually (gt_mem_nhds (div_pos (by linarith) hK))
  filter_upwards [h1, h2] with N h1 h2
  by_contra hlt
  rw [not_le] at hlt
  have hab : a N ≤ b N := by
    by_contra h
    have := (height_sub_mem (ν := ν N) (hγ N) hc (l := b N) (l' := a N) (m := m N) (by omega)
      (ha N)).1
    linarith
  have h3 := (height_sub_mem (ν := ν N) (hγ N) hc (m := m N) hab (hb N)).2
  have h4 : ((b N : ℝ) - a N) ≤ max (-(K : ℝ)) 1 := by
    have : ((b N : ℝ) - a N) < -K := by exact_mod_cast (by omega : b N - a N < -K)
    exact this.le.trans (le_max_left _ _)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h5 : γ N * ((b N : ℝ) - a N) * Real.log 3 ≤ γ N * Real.log 3 * max (-(K : ℝ)) 1 := by
    have := (hγ N).le
    nlinarith [mul_nonneg this hlog.le]
  have h6 := (lt_div_iff₀ hK).1 h2
  linarith

/-- Heights at scales within a bounded distance of each other have the same limit. -/
private theorem crsepn_height_sub (hc : 0 < cstar) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    {p q : ℕ → ℤ} (hp : ∀ N, p N ≤ m N - 2) (hq : ∀ N, q N ≤ m N - 2) (A : ℕ)
    (hA : ∀ᶠ N in atTop, |p N - q N| ≤ A) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (p N) -
      height (ν N) (γ N) cstar (m N) (q N)) atTop (𝓝 0) := by
  have hb : Tendsto (fun N ↦ γ N * A * Real.log 3) atTop (𝓝 0) := by
    simpa using (hγ0.mul_const (A : ℝ)).mul_const (Real.log 3)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hA] with N hN
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hN' : |((p N : ℝ) - q N)| ≤ A := by exact_mod_cast hN
  rw [Real.norm_eq_abs, abs_le]
  have hg := (hγ N).le
  rcases le_total (p N) (q N) with h | h
  · have := height_sub_mem (ν := ν N) (hγ N) hc (m := m N) h (hq N)
    have h' : ((q N : ℝ) - p N) ≤ A := by
      rw [abs_sub_comm] at hN'; exact (le_abs_self _).trans hN'
    constructor <;> nlinarith [mul_nonneg hg hlog.le, mul_le_mul_of_nonneg_left h' (mul_nonneg hg hlog.le)]
  · have := height_sub_mem (ν := ν N) (hγ N) hc (m := m N) h (hp N)
    have h' : ((p N : ℝ) - q N) ≤ A := (le_abs_self _).trans hN'
    constructor <;> nlinarith [mul_nonneg hg hlog.le, mul_le_mul_of_nonneg_left h' (mul_nonneg hg hlog.le)]

/-- **The height at the pair scale** (`06-genealogy.tex:148`): for `i < j`, `l₀ ∈ [i, j)` a minimiser
of `θ` on `[i, j)` and `G` with `∑_{l ∈ [i,j), θ_l = θ_{l₀}} G_l ≠ 0`, the pair scale of the points
`x_i, x_j` has height tending to `θ_{l₀}`. -/
theorem crsepn_pair_height (hc : 0 < cstar) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    {n : ℕ → ℤ} {s : ℕ → Fin (r - 1) → ℤ} (hs : ∀ N l, n N < s N l ∧ s N l < m N - 2)
    {θ : Fin (r - 1) → ℝ}
    (hlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (hsθ : ∀ N l l', θ l = θ l' → s N l = s N l') (G : Fin (r - 1) → Vec d) {i j : Fin r}
    (hij : i < j) {l₀ : Fin (r - 1)}
    (hmin : ∀ l : Fin (r - 1), (i : ℕ) ≤ l → (l : ℕ) < j → θ l₀ ≤ θ l)
    (hG : (∑ l : Fin (r - 1), if (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = θ l₀ then G l else 0) ≠ 0) :
    Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N)
      (pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N))) atTop
      (𝓝 (θ l₀)) := by
  have hsm : ∀ N l, s N l ≤ m N - 2 := fun N l ↦ (hs N l).2.le
  have hzero : ∀ l : Fin (r - 1), (i : ℕ) ≤ l → (l : ℕ) < j →
      Tendsto (fun N ↦ (3 : ℝ) ^ (s N l - s N l₀)) atTop (𝓝 (if θ l = θ l₀ then 1 else 0)) := by
    intro l hl1 hl2
    by_cases h : θ l = θ l₀
    · simp [h, hsθ _ _ _ h]
    · have hlt : θ l₀ < θ l := lt_of_le_of_ne (hmin l hl1 hl2) (Ne.symm h)
      simp only [h, ↓reduceIte]
      exact crsepn_tendsto_zpow (crsepn_gap hc hγ hγ0 (fun N ↦ hsm N l) (fun N ↦ hsm N l₀) hlt
        (hlim l) (hlim l₀))
  have hV : Tendsto (fun N ↦ (3 : ℝ) ^ (-s N l₀) • (crsepnOff (s N) G j - crsepnOff (s N) G i))
      atTop (𝓝 (Real.sqrt 2 • ∑ l : Fin (r - 1), if (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = θ l₀
        then G l else 0)) := by
    have hrw : ∀ N, (3 : ℝ) ^ (-s N l₀) • (crsepnOff (s N) G j - crsepnOff (s N) G i) =
        Real.sqrt 2 • ∑ l : Fin (r - 1), if (i : ℕ) ≤ l ∧ (l : ℕ) < j then
          (3 : ℝ) ^ (s N l - s N l₀) • G l else 0 := fun N ↦ by
      rw [crsepnOff_sub _ _ hij.le, smul_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs
      · rw [smul_smul, ← zpow_add₀ (by norm_num)]; congr 2; ring
      · simp
    simp_rw [hrw]
    refine Tendsto.const_smul (tendsto_finsetSum _ fun l _ ↦ ?_) _
    by_cases h : (i : ℕ) ≤ l ∧ (l : ℕ) < j
    · have := (hzero l h.1 h.2).smul_const (G l)
      by_cases h' : θ l = θ l₀ <;> simpa [h, h'] using this
    · have h' : ¬ ((i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = θ l₀) := fun hh ↦ h ⟨hh.1, hh.2.1⟩
      simp only [h, h', ↓reduceIte]
      exact tendsto_const_nhds
  set W := Real.sqrt 2 • ∑ l : Fin (r - 1), if (i : ℕ) ≤ l ∧ (l : ℕ) < j ∧ θ l = θ l₀
    then G l else 0 with hW
  have hWpos : 0 < ‖W‖ := by
    refine norm_pos_iff.2 (smul_ne_zero (Real.sqrt_pos.2 (by norm_num)).ne' hG)
  have hx : Tendsto (fun N ↦ ‖crsepnOff (s N) G i - crsepnOff (s N) G j‖ / (3 : ℝ) ^ s N l₀)
      atTop (𝓝 ‖W‖) := by
    refine (hV.norm).congr fun N ↦ ?_
    rw [norm_smul, norm_sub_rev, Real.norm_eq_abs, abs_of_pos (by positivity), zpow_neg,
      inv_mul_eq_div]
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hWpos (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt ‖W‖ (by norm_num : (1 : ℝ) < 3)
  have hA : ∀ᶠ N in atTop, |pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N) -
      s N l₀| ≤ ((k₁ + k₂ : ℕ) : ℤ) := by
    filter_upwards [hx.eventually (Ioo_mem_nhds hk₁ hk₂)] with N hN
    have h3 : (0 : ℝ) < (3 : ℝ) ^ s N l₀ := by positivity
    have hlo : (3 : ℝ) ^ (s N l₀ - (k₁ + k₂ : ℕ)) <
        ‖crsepnOff (s N) G i - crsepnOff (s N) G j‖ :=
      calc _ ≤ (3 : ℝ) ^ (s N l₀ - k₁) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (1 / 3) ^ k₁ * (3 : ℝ) ^ s N l₀ := by
          rw [zpow_sub₀ (by norm_num), zpow_natCast, div_pow, one_pow]; ring
        _ < _ := (lt_div_iff₀ h3).1 hN.1
    have hhi : ‖crsepnOff (s N) G i - crsepnOff (s N) G j‖ ≤ (3 : ℝ) ^ (s N l₀ + (k₁ + k₂ : ℕ)) :=
      calc _ ≤ (3 : ℝ) ^ k₂ * (3 : ℝ) ^ s N l₀ := ((div_lt_iff₀ h3).1 hN.2).le
        _ = (3 : ℝ) ^ (s N l₀ + k₂) := by rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn := (hs N l₀).1
    have hm := (hs N l₀).2
    have hup := gnsplit_pairScale_le (m := m N) (na := n N) (nb := n N)
      (z := s N l₀ + (k₁ + k₂ : ℕ)) (by omega) (by omega) hhi
    have hlow : s N l₀ - (k₁ + k₂ : ℕ) ≤
        pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N) := by
      by_contra h
      have := gndesc_norm_le_pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N)
        (by omega)
      exact (hlo.trans_le this).not_ge (zpow_le_zpow_right₀ (by norm_num) (by omega))
    rw [abs_le]
    omega
  have hsub := crsepn_height_sub (ν := ν) hc hγ hγ0 (m := m)
    (p := fun N ↦ pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N))
    (q := fun N ↦ s N l₀) (fun N ↦ min_le_left _ _) (fun N ↦ hsm N l₀) _ hA
  simpa using hsub.add (hlim l₀)

end

end IntermittentField
