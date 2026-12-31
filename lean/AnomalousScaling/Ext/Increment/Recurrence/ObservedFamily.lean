module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Ext.Increment.Recurrence.Observations
import AnomalousScaling.Ext.Increment.Recurrence.RobustMoment
import AnomalousScaling.Ext.Increment.Recurrence.RootMoments
import AnomalousScaling.Ext.Increment.Recurrence.TreeInputs
import AnomalousScaling.Ext.Increment.Tree.Children
import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# The increment vectors of a window are an observed family

AZ, Lemma 14.17(b) (`sections/14-increments.tex:219-250`): the weight `𝒟(l)^{-1} 𝖰'_V` has mean one,
its weighted moments are at most those of `S'*_V(a_l)`, and the latter are bounded for an expansion
at a root (`increment_root_moments`) and at the children.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- `E 𝖰'_V = 𝒟(l)`: the weight `𝒟(l)^{-1} 𝖰'_V` has mean one. -/
theorem lintegral_incrementVector_average (hd : 2 ≤ d) (M : ABKModel d)
    (hR : IsRotationInvariant M) {n l : ℤ} (hl : n + 2 ≤ l) (z : Fin d → ℤ)
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) {p : ℝ} (hp : 2 ≤ p)
    (hD : incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ < ⊤) :
    haveI := neZero_of_model M
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (l - 2)) fun y ↦
      vecNorm (incrementVector M.nu_pos n l hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p)
        ∂M.P.toMeasure = incrementCellStructure M n r hr ϑ e' he' p hp ⟨l, hl⟩ := by
  have := neZero_of_model M
  have : Finite (cellIndex d n (l - 2)) := (finite_cellIndex d n _).to_subtype
  obtain ⟨hint, hmean⟩ := increment_shifted_moments hd M hR hl z ϑ hp hD
  rw [← ofReal_integral_eq_lintegral_ofReal (Proof.recurrence_integrable_cellAvg hint)
    (ae_of_all _ fun ω ↦ div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
      (Nat.cast_nonneg _)), Proof.recurrence_integral_cellAvg hint, hmean, ENNReal.ofReal_toReal hD.ne]

/-- The weighted moments of `𝖰'_V` are at most `(d C_χ)^p` times those of `S'*_V(a_l)`. -/
theorem lintegral_mul_incrementVector_average_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) {n : ℤ}
    {V : Window d} {z : Fin d → ℤ} (hrot : V.rot = 1) (hz : V.centre = latticePt n z)
    (hl : n + 2 ≤ V.scale) (ϑ : cube (0 : Vec d) 0) {r : ℝ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 1 ≤ p) (Cδ : ℝ) (Y : (ℤ → ShellField d) → ℝ≥0∞) :
    ∫⁻ ω, Y ω ^ p * ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
      vecNorm (incrementVector M.nu_pos n V.scale hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p)
        ∂completedLaw M ≤
      ENNReal.ofReal (d * chiConstant d) ^ p *
        ∫⁻ ω, Y ω ^ p * obsMaximal (incrementObservable n ϑ r e' p) (sigmaBar M) Cδ V
          (coeffField M.nu V.scale ω) ∂completedLaw M := by
  rw [← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) ENNReal.ofReal_ne_top)]
  exact lintegral_mono fun ω ↦ (mul_le_mul_right (incrementVector_average_le_obsMaximal hd
    M.nu_pos hrot hz hl ϑ hr he' hp (sigmaBar M) Cδ ω) _).trans_eq (mul_left_comm _ _ _)

/-- **AZ Lemma 14.17 (b), the estimate at the children**: at a scale `m_b`, `b ≥ 1`, of a residue
where `𝒟` is almost monotone, `E[Y^p S'*_V(a_l)] ≤ (C M)^p 𝒟(m_b)` for every `Y` with an
expansion of norm at most `M` at each child of `V`. -/
theorem increment_children_moments :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ cb : ℝ, cb ∈ Set.Ioc 0 1 ∧ ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
  ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (res : ℕ), res < h →
  ∀ (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1),
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    let rs := rStar cT cstar γ h
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ →
  ∀ (b : ℕ) (hb : n + 2 ≤ residueScale n h res b), 1 ≤ b → 𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * 𝒟 ⟨_, hb⟩ →
    (∀ (a : ℕ) (ha : n + 2 ≤ residueScale n h res a), a ≤ b → 𝒟 ⟨_, ha⟩ ≤ 2 * 𝒟 ⟨_, hb⟩) →
  ∀ V : Window d, V.scale = residueScale n h res b →
  ∀ (csharp : ℤ), V.scale ≤ csharp → csharp ≤ V.scale + ((Nstar : ℤ) - 1) * h →
  ∀ (Mb : ℝ), 0 ≤ Mb →
  ∀ (T : Finset ℤ), IsMarkedScales h T → IsAdapted n h res (b - 1) T →
  ∀ Y : (ℤ → ShellField d) → ℝ≥0∞,
    (∀ z' ∈ cellIndex d 0 h, ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T (childWindow h V z')
        csharp s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar ∧ (E.index α).factors.length + 3 * N ≤ D) ∧
        E.norm CX (radiusProfile Ct p M.gamma rs) (ENNReal.ofReal (8 * p)) ≤
          ENNReal.ofReal Mb) →
    ∫⁻ ω, Y ω ^ p * obsMaximal (incrementObservable n ϑ r e' p) (sigmaBar M) Cδ V
        (coeffField M.nu V.scale ω) ∂completedLaw M ≤
      ENNReal.ofReal (C * Mb) ^ p * 𝒟 ⟨_, hb⟩ := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨Cb, hCb, Cr, hCr, cr, hcr, HM⟩ := exists_increment_robustMax_le d hd hcstar
  obtain ⟨ct, hct, Cδ₀, hCδ₀, HT⟩ := observable_children d hd cstar κ hcstar hκ
  refine ⟨min cr ct, ⟨lt_min hcr.1 hct.1, (min_le_left ..).trans hcr.2⟩, Cδ₀, hCδ₀, ?_⟩
  intro Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  obtain ⟨E₀, HT⟩ := HT hCb Cδ hCδ cT ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩ ε₀ δcnt CX hε₀ hδcnt
    hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨E₀, fun Estar N D hE hN hN₄ hD ↦ ?_⟩
  obtain ⟨Cfr, hCfr, HT⟩ := HT Estar N D hE hN hN₄ hD
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ ?_⟩
  obtain ⟨c₁, hc₁, HM⟩ := HM hκ cT ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  obtain ⟨C₂, c₂, hC₂, hc₂, HT⟩ := HT Ct hCt
  refine ⟨C₂ * Cr, min c₁ c₂, one_le_mul_of_one_le_of_one_le hC₂ hCr,
    ⟨lt_min hc₁.1 hc₂.1, (min_le_left ..).trans hc₁.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, HM⟩ := HM c ⟨hc.1, hc.2.trans (min_le_left ..)⟩
  obtain ⟨γ₂, hγ₂, HT⟩ := HT c ⟨hc.1, hc.2.trans (min_le_right ..)⟩
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ p hp M hM hrot h hh n res hres ϑ r hr e' he' 𝒟 rs hhalf b hb hb1 hDb hmono V hV cs hcs hcs'
    Mb hMb T hT hadapt Y hY
  have hp1 : 1 ≤ p := one_le_two.trans hp.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨hbase, hmax⟩ := HM ⟨hp.1, hp.2.1.trans (min_le_left ..), hp.2.2⟩ M hM hrot h hh n res hres
    ϑ hr he'
  refine (HT γ p ⟨hp.1, hp.2.1.trans (min_le_right ..), hp1, hp.2.2.2⟩ M hM hrot h hh n res hres _
    (isWindowObservable_increment hd ϑ hr he' hp1) hbase b hb1 V hV cs hcs hcs' Mb hMb T hT hadapt Y
    hY).trans ((mul_le_mul_right (hmax hhalf b hb hDb hmono ((b : ℤ) - 2) (by omega)) _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC₂) hMb), mul_right_comm]

end AnomalousScaling
