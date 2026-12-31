module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Ext.Tree.ChildBound
import QuenchedIntermittency.Ext.Window.Robust
import AnomalousScaling.Prelim.Pullback.Haar
import QuenchedIntermittency.Moments.Window.Max.Flat

/-! # Normalized maximal moments through one block

The one-block instance of Proposition 5.4(a), sections/03-moments.tex:86–95, at the orders of the AZ
pressure induction.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

private theorem qwindow_max_of_flat_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {cutoff : ℤ → ℤ → ℤ → Prop}
    (Hflat :
    ∃ C ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ ≥ (1 : ℝ),
    ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
    ∀ top : ℤ, cutoff (h : ℤ) V.scale top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top V ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1)) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e : Vec d), vecNorm e = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e p κ r (3 / 2) b →
    ∀ (w : Window d) (_hw : w.scale = residueScale n (blockLength κ M.gamma) r b)
      (hn : n + 2 ≤ w.scale) (top : ℤ), cutoff (blockLength κ M.gamma) w.scale top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e p top w ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * structureFn M e p w.scale n hn := by
  obtain ⟨C₁, hC₁, cb₁, hcb₁, Cδ, hCδ, HF⟩ :=
    Hflat
  obtain ⟨L, hL, cb₂, hcb₂, HR⟩ := qwindow_robust_max_of_growth d hd hcstar hκ
  let cT := min cb₁ cb₂
  have hcT : 0 < cT := lt_min hcb₁.1 hcb₂.1
  obtain ⟨c₁, hc₁, HF⟩ := HF cT ⟨hcT, min_le_left ..⟩
  obtain ⟨c₂, hc₂, HR⟩ := HR cT ⟨hcT, min_le_right ..⟩
  refine ⟨C₁ * L, one_le_mul_of_one_le_of_one_le hC₁ hL, Cδ, hCδ, min c₁ c₂,
    ⟨lt_min hc₁.1 hc₂.1, (min_le_left ..).trans hc₁.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γf, hγf, HF⟩ := HF c ⟨hc.1, hc.2.trans (min_le_left ..)⟩
  obtain ⟨γr, hγr, HR⟩ := HR c ⟨hc.1, hc.2.trans (min_le_right ..)⟩
  refine ⟨min γf γr, ⟨lt_min hγf.1 hγr.1, (min_le_left ..).trans hγf.2⟩, ?_⟩
  intro γ p hr M hM hR n e he r b hmono w hw hn top htop
  obtain rfl : M.gamma = γ := hM.1
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hf := HF ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩ M hM hR h hh n r r.isLt
    e he b w (by simpa only [hh] using hw) top (hh.symm ▸ htop)
  have hmono' : AlmostMonotone M n e e p κ r 2 b := by
    intro a a' ha ha'
    obtain ⟨hpos, hfin, hs, hs₀⟩ := hmono a a' ha ha'
    exact ⟨hpos, hfin, hs.trans (mul_le_mul' (by norm_num) le_rfl),
      hs₀.trans (mul_le_mul' (by norm_num) le_rfl)⟩
  have hrob := HR ⟨hr.1, hr.2.1.trans (min_le_right ..), hr.2.2⟩ M hM hR n e he r b hmono'
  have hp₀ : 0 < p := zero_lt_one.trans_le hr.2.2.1
  rw [← hw, structureFunction_eq_cellAvg_of_pos M hR hn he he hp₀] at hrob
  refine hf.trans ((mul_le_mul' le_rfl hrob).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (zero_le_one.trans hC₁) (zero_le_one.trans hL)]
  rfl


/-- Normalize the flat maximal moment up to one block above the window using
the same-residue almost monotonicity from the AZ pressure induction. -/
theorem qwindow_max_one_block_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e : Vec d), vecNorm e = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e p κ r (3 / 2) b →
    ∀ (w : Window d) (_hw : w.scale = residueScale n (blockLength κ M.gamma) r b)
      (hn : n + 2 ≤ w.scale) (top : ℤ), top ≤ w.scale + blockLength κ M.gamma →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e p top w ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * structureFn M e p w.scale n hn := by
  apply qwindow_max_of_flat_bound d hd hcstar hκ (cutoff := fun h l top ↦ top ≤ l + h)
  obtain ⟨C, hC, cb, hcb, Cδ, hCδ, H⟩ := qiwinA_flat_le_robustMax_one_block d hd hcstar hκ
  refine ⟨C, hC, cb, hcb, Cδ, hCδ, fun cT hcT ↦ ?_⟩
  obtain ⟨c₀, hc₀, H⟩ := H cT hcT
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR h hh n r hrh e he b w hw top htop
  refine (lintegral_mono fun ω ↦ ?_).trans
    (H hr M hM hR h hh n r hrh e he b w hw (w.scale + h) rfl)
  unfold flatObservable
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right htop)

/-- Proposition 5.4(a) at arbitrary top in the pressure range. The child estimate is the
pressure-range extension of AZ's integrated arbitrary-top child bound. -/
theorem qwindow_max_of_arbitrary_top_child_bound_and_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hChild :
    ∃ Ctr ≥ (1 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e : Vec d), vecNorm e = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e p κ r (3 / 2) b →
    ∀ (w : Window d) (_hw : w.scale = residueScale n (blockLength κ M.gamma) r b)
      (hn : n + 2 ≤ w.scale) (top : ℤ), w.scale ≤ top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e p top w ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * structureFn M e p w.scale n hn := by
  apply qwindow_max_of_flat_bound d hd hcstar hκ (cutoff := fun _ l top ↦ l ≤ top)
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ, hCδ, H⟩ := hChild
  exact ⟨9 * Ctr, by linarith, cb, hcb, Cδ, hCδ, fun cT hcT ↦
    qiwinA_flat_le_robustMax_of_child_bound d hCtr
      (range := pressureRange κ) (fun hr ↦ zero_lt_one.trans_le hr.2.2.1)
      (cutoff := fun _ l top ↦ l ≤ top) (H Cδ le_rfl cT hcT)⟩

/-- The maximal window bound at arbitrary top under same-residue growth. -/
theorem qwindow_max_of_growth (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    :
    ∃ C ≥ (1 : ℝ), ∃ Cδ ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e : Vec d), vecNorm e = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
      AlmostMonotone M n e e p κ r (3 / 2) b →
    ∀ (w : Window d) (_hw : w.scale = residueScale n (blockLength κ M.gamma) r b)
      (hn : n + 2 ≤ w.scale) (top : ℤ), w.scale ≤ top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e p top w ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * structureFn M e p w.scale n hn := by
  exact qwindow_max_of_arbitrary_top_child_bound_and_growth d hd hcstar hκ
    (exists_wtChildren_child_bound_of_if_top_of_one_le d hd hcstar hκ)

end QuenchedIntermittency
