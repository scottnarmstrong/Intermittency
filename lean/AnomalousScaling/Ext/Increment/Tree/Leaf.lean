module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
import AnomalousScaling.Ext.Increment.Tree.LeafBound
import AnomalousScaling.Ext.Increment.Tree.LeafIntegration
import AnomalousScaling.Ext.Increment.Tree.Robust
import AnomalousScaling.Ext.Increment.Tree.Root
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Leaf.Sample
import AnomalousScaling.Weighted.Defs.Measurability
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Robust means of observables

AZ Lemma `l.inc.leaf` (`sections/14-increments.tex`): Lemma `l.wt.leaf` for an observable of
windows. The structure function is replaced by any bound of the mean of `S'°` at the windows
`(I, 0, l)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

private theorem measurable_leafAffine {d : ℕ} [NeZero d] {n : ℤ} {h : ℕ} {p : ℝ}
    {O : Window d → (Vec d → ℝ) → ℝ≥0∞} (hO : IsWindowObservable n h p O) (M : ABKModel d)
    {V : Window d} (hV : n + 2 ≤ V.scale) :
    Measurable fun ω ↦ obsAffine O V (coeffField M.nu V.scale ω) :=
  hO.measurable_obsAffine M.nu_pos hV
    (fun ω ↦ (continuous_coeffField M.nu V.scale ω).matrix_elem)
    (coeffField_add_swap M.nu V.scale)
    fun x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu V.scale)

/-- The mean of `S'°_V` depends only on the scale of the window. -/
private theorem lintegral_leafAffine {d : ℕ} [NeZero d] {n : ℤ} {h : ℕ} {p : ℝ}
    {O : Window d → (Vec d → ℝ) → ℝ≥0∞} (hO : IsWindowObservable n h p O) (M : ABKModel d)
    (hR : IsRotationInvariant M) {V : Window d} (hV : n + 2 ≤ V.scale) :
    ∫⁻ ω, obsAffine O V (coeffField M.nu V.scale ω) ∂M.P.toMeasure =
      ∫⁻ ω, obsAffine O (baseWindow d V.scale) (coeffField M.nu V.scale ω) ∂M.P.toMeasure := by
  have hm := measurable_leafAffine hO M (V := baseWindow d V.scale) hV
  simp only [hO.obsAffine_rigidPull hV, rigidPull_coeffField V.rot.2]
  change ∫⁻ ω, obsAffine O (baseWindow d V.scale) (coeffField M.nu (baseWindow d V.scale).scale
    (envPull V.rot V.centre ω)) ∂M.P.toMeasure = _
  rw [← lintegral_map hm (measurable_envPull _ _), map_envPull M hR V.rot.2]
  rfl

/-- **AZ Lemma `l.inc.leaf`**: Lemma `l.wt.leaf` with the observables `S'^rob`, `S'°` and `𝖬'`,
whose constant is `K = 3^{C_b} C_b`. -/
theorem observable_leaf :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {Cb : ℝ}, 1 ≤ Cb →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → ∀ cT ∈ Set.Ioc 0 cb,
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ 𝒟 : ℤ → ℝ≥0∞, (∀ l, n + 2 ≤ l →
    ∫⁻ ω, obsAffine O (baseWindow d l) (coeffField M.nu l ω) ∂M.P.toMeasure ≤ 𝒟 l) →
  ∀ a : ℤ, 1 ≤ a →
    obsRobustMean M O γ (thetaOne cT cstar γ h) (residueScale n h r a) ^ (1 / p) ≤
      ENNReal.ofReal (chiConstant d * Csl) * 𝒟 (residueScale n h r (a - 1)) ^ (1 / p) +
        2⁻¹ * obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p (a - 2) ^ (1 / p) := by
  intro d _ hd cstar hcstar
  obtain ⟨Csl, Cex, cb, γG, Hmin, ε₀, δcnt, CX, Cdr, hCsl, hCex, hcb, hγG, hHmin, hε₀, hδcnt, hCX,
    hCdr, hpoint⟩ := exists_observable_leaf_bound d hd hcstar.1
  obtain ⟨Ctr, hCtr, cbR, hcbR, Cδ₀, hCδ₀, hroot⟩ := exists_observable_root_majorant d hd hcstar
  refine ⟨Csl, hCsl, min cb cbR, ⟨lt_min hcb.1 hcbR.1, (min_le_left ..).trans hcb.2⟩, ?_⟩
  intro Cb hCb κ hκ
  obtain ⟨N, hNs, hN4⟩ := leaf_choose_threshold_power (κ := κ) (s₀ := 1 / 65536)
    (E := splitRareExponent d CX 32) (by norm_num)
  obtain ⟨CfrR, hCfrR, hroot⟩ := hroot hCb hκ (s₀ := 1 / 65536) (by norm_num) hCX hδcnt hε₀ 1 32
    (4096 * N + 8) N le_rfl (by omega) le_rfl hNs hN4
  obtain ⟨Cδ, hCδ, Ct, hCt, γI, hγI, hleaf⟩ := leaf_integrated_of_root d hd hcstar (Csl := Csl)
    (Hmin := Hmin) (CfrR := CfrR) hCex hcb hε₀ hδcnt hCX hCdr hCtr hCδ₀ hκ hNs hN4
  intro cT hcT
  have hcTG : cT ∈ Set.Ioc (0 : ℝ) cb := ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  have hcTR : cT ∈ Set.Ioc (0 : ℝ) cbR := ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩
  obtain ⟨c₀, hc₀, hroot⟩ := hroot hCδ hcTR hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γR, hγR, hroot⟩ := hroot c hc
  refine ⟨min γR (min γI γG), ⟨lt_min hγR.1 (lt_min hγI.1 hγG.1), (min_le_left ..).trans hγR.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh O hO hbase 𝒟 h𝒟 a ha
  have hγ := hr.1
  obtain ⟨hγr, hγi, hγg⟩ : γ ≤ γR ∧ γ ≤ γI ∧ γ ≤ γG := by
    simpa only [le_min_iff] using hr.2.1
  have hp : 1 ≤ p := hr.2.2.1
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = (b : ℤ) + 1 := ⟨(a - 1).toNat, by omega⟩
  obtain ⟨hhmin, hpow, hgeom, hΩ, H⟩ := hleaf cT hcTG ⟨hc.1, hc.2.trans hc₀.2⟩
    ⟨hγ, hγi, hr.2.2⟩ M hM hrot h hh n r b
  let w := baseWindow d (residueScale n h r ((b : ℤ) + 1))
  let v := childWindow h w
  let θ := thetaOne cT cstar γ h
  have hn : n + 2 ≤ w.scale - h := (hgeom 0).2.1
  have hn' : n + 2 ≤ w.scale := hn.trans (sub_le_self _ (Int.natCast_nonneg h))
  choose S hSm hS hSint using fun j ↦ hroot ⟨hγ, hγr, hr.2.2⟩ M hM hrot h hh n r hrh O hO hbase
    b (v j) (hgeom j).1 _ _ (hgeom j).2.2.1 (hgeom j).2.2.2
  have hAm (j : Fin d → ℤ) := measurable_leafAffine hO M (hgeom j).2.1
  have H := H (fun j ω ↦ obsAffine O (v j) (coeffField M.nu (v j).scale ω)) S
    (fun ω ↦ obsRobust O M.nu γ θ w ω) (𝒟 (residueScale n h r b))
    (obsRobustMax M O γ θ (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1))
    (fun j _ ↦ (hAm j).mono (pi_le_completedSigma M) le_rfl) (fun j _ ↦ hSm j)
    (fun j _ ↦ by
      rw [leaf_lintegral_completedLaw M (hAm j), ← (hgeom j).1,
        lintegral_leafAffine hO M hrot (hgeom j).2.1]
      exact h𝒟 _ (hgeom j).2.1)
    (fun j _ Y ι _ E hE ↦ hSint j Y ι E hE)
    (fun hfin ↦ by
      filter_upwards [hfin] with ω hω
      refine (hpoint hκ ⟨hγ, hγg⟩ M hM (hCδ₀.trans hCδ) hcTG hh hhmin hpow
        (hgeom 0).2.2.1.2.2.2 hp hO w hn ω hΩ
        fun j hj ↦ hω j ((Set.Finite.mem_toFinset _).2 hj)).trans ?_
      refine add_le_add le_rfl (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_right ?_ _) _)
        (one_div_nonneg.2 (zero_le_one.trans hp)))
      have := hS j ω
      rwa [← (hgeom j).1] at this)
  rw [leaf_lintegral_completedLaw M (hO.measurable_obsRobust M.nu_pos γ θ hn' fun x _ i j ↦
    (measurable_apply_entry x i j).comp (measurable_coeffField M.nu _))] at H
  rw [show (b : ℤ) + 1 - 1 = b by ring, show (b : ℤ) + 1 - 2 = b - 1 by ring]
  exact H

end AnomalousScaling.Weighted
