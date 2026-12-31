module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Tree.ChildBound
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Tree.Estimate

/-!
# Proposition 5.4(a), the tree estimate at the empty index

`sections/03-moments.tex:86-95`: for a window `w` at the root of its tree with top `l̄`,
`E[S^♭_w] ≤ C^p 𝖬_{b-1}`. This is Proposition 8.18 of AZ (`p_wt_tree`) at the root, for the
expansion of the constant one, in the form of AZ's `exists_wtChildren_child_bound_of_if_top` (a
general top).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace QuenchedIntermittency

/-- Integrate the AZ child estimate at the unit root expansion, with the supplied cutoff range. -/
theorem qiwinA_flat_le_robustMax_of_child_bound (d : ℕ) [NeZero d] {cstar κ Ctr Cδ cT : ℝ}
    (hCtr : 1 ≤ Ctr)
    {range : ℝ → ℝ → Set (ℝ × ℝ)} (hpRange : ∀ {c γ₀ γ p}, (γ, p) ∈ range c γ₀ → 0 < p)
    {cutoff : ℕ → ℤ → ℤ → Prop}
    (H :
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ range c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, cutoff h v.scale top →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p) :
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ range c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
    ∀ top : ℤ, cutoff h V.scale top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top V ω ∂M.P.toMeasure ≤
        ENNReal.ofReal ((9 * Ctr) ^ p) *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) := by
  -- the constants of the count and of the splitting, as in `weightedMomentsA_of_if`
  have hs₀ : (1 / 32768 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 32) := by norm_num [Set.mem_Ioc]
  have ha : 0 < (1 / 32768 : ℝ) * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  set E₀ := splitRareExponent d 1 32 with hE₀
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max ((E₀ + max 1 (20 * Real.log 3 / κ)) / ((1 / 32768) * Real.log 3))
      (4 * max (E₀ * κ / Real.log 3 + 20) (E₀ / Real.log 3 + 2)))
  have hN₁ : E₀ + max 1 (20 * Real.log 3 / κ) < N * (1 / 32768) * Real.log 3 := by
    simpa only [mul_assoc] using (div_lt_iff₀ ha).1 ((le_max_left ..).trans_lt hN)
  have hN₂ : max (E₀ * κ / Real.log 3 + 20) (E₀ / Real.log 3 + 2) < (N : ℝ) / 4 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    rw [mul_comm _ (4 : ℝ)]
    exact (le_max_right ..).trans_lt hN
  obtain ⟨Cfr, -, H⟩ := H hs₀ (CX := 1) le_rfl (δcnt := 1) ⟨one_pos, le_rfl⟩
    (ε₀ := 1 / 4) ⟨by norm_num, le_rfl⟩ 10 32 (2 * N) N (by norm_num) le_rfl (Estar := E₀) le_rfl
    hN₁ hN₂
  obtain ⟨c₀, hc₀, H⟩ := H Cfr le_rfl
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, fun {γ p} hr M hM hrot h hh n r hrh e' he' b V hV top htop ↦ ?_⟩
  have hp0 : 0 < p := hpRange hr
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 10) hV
  have hn : n + 2 ≤ V.scale := by
    rw [hV, residueScale]
    have : (0 : ℤ) ≤ (b : ℤ) * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hm : Measurable[outsideSigma M V] (fun _ : ℤ → ShellField d ↦ (1 : ℝ≥0∞)) :=
    measurable_const
  have key := H hr M hM hrot h hh n r hrh e' he' b V hV V.scale T hroot hT top htop _ Unit
    (Expansion.ofOutside hm) (by simp [Expansion.ofOutside])
  rw [Expansion.norm_ofOutside, eLpNorm_const (μ := completedLaw M) _
    (ENNReal.ofReal_pos.2 (by positivity)).ne' (NeZero.ne (completedLaw M))] at key
  simp only [ENNReal.one_rpow, one_mul, enorm_eq_self, measure_univ, mul_one] at key
  rw [wtChildren_lintegral_completedLaw M (wtChildren_measurable_flatObservable M Cδ e' top hn
    hp0.le)] at key
  refine key.trans_eq ?_
  rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp, ← mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hCtr)) hp0.le]

/-- **Proposition 5.4(a), before the comparison of scales**: the mean of the maximal observable
`S^♭_V = max_{l_V ≤ l' ≤ l̄} S*_V(a_{l'})` of a window `V` of scale `m_b = L₀ + r + b h` is at most
`C^p 𝖬_{b-1}` (the robust maximum of AZ `08:180-188`), in the range, with `C` depending only on `d`
and `c_*`. -/
theorem qiwinA_flat_le_robustMax (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cb, ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
    ∀ top : ℤ, V.scale ≤ top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top V ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) := by
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_bound_of_if_top p_wt_tree d hd hcstar hκ
  exact ⟨9 * Ctr, by linarith, cb, hcb, Cδ₀, hCδ₀, fun Cδ hCδ cT hcT ↦
    qiwinA_flat_le_robustMax_of_child_bound d hCtr (range := admissibleRange κ)
      (fun hr ↦ zero_lt_two.trans_le hr.2.2.1) (cutoff := fun _ l top ↦ l ≤ top)
      (H Cδ hCδ cT hcT)⟩

/-- The expected flat observable through one block, in the pressure range. -/
theorem qiwinA_flat_le_robustMax_one_block (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ ≥ (1 : ℝ),
    ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
    ∀ top : ℤ, top = V.scale + (h : ℤ) →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top V ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) := by
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ, hCδ, H⟩ :=
    exists_wtChildren_child_bound_of_one_le d hd hcstar hκ
  refine ⟨9 * Ctr, by linarith, cb, hcb, Cδ, hCδ, fun cT hcT ↦ ?_⟩
  apply qiwinA_flat_le_robustMax_of_child_bound d hCtr (range := pressureRange κ)
    (fun hr ↦ zero_lt_one.trans_le hr.2.2.1)
    (cutoff := fun (h : ℕ) l top ↦ top = l + (h : ℤ))
  intro s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H cT hcT hs hX hδ hε Nstar aStar D N hN hND hE hNs hN4
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H Ct hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR h hh n r hrh e he b v hv cv T hroot hT top htop
  subst top
  exact H hr M hM hR h hh n r hrh e he b v hv cv T hroot hT

end QuenchedIntermittency
