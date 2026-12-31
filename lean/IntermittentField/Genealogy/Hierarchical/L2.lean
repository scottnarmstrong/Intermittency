module

public import IntermittentField.Genealogy.Hierarchical.Contra
public import IntermittentField.Genealogy.Hierarchical.Tail
import IntermittentField.Genealogy.Split.Basic

/-! # The `L²` clause of Theorem 3.6(b) (`06:117`)

Comparison with the reference law (`gnhier_cmp`), the sets `𝓡_N` (`gnhier_regions`) and the contradiction
argument (`gnhier_core`): `∫ |Φ_N|² dπ_N → 0`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology AnomalousScaling Homogenization
  Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d V : ℕ}

theorem gnhier_J_le {m : ℤ} {n : Fin V → ℤ} {F : (Fin V → Fin d → ℤ) → ℝ≥0∞} {B : ℝ≥0∞}
    (hF : ∀ q, F q ≤ B) (r : Fin V → Fin d → ℝ) : gnhierJ m n F r ≤ B := by
  classical
  obtain ⟨h0, htop⟩ := gnhier_volume_cube_ne (d := d) (l := m - 2)
  have := cond_isProbabilityMeasure_of_finite h0 htop
  calc gnhierJ m n F r ≤ ∫⁻ _, B ∂volume[|cube (0 : Fin d → ℝ) (m - 2)] := lintegral_mono fun x ↦ by
        split_ifs
        · exact hF _
        · exact zero_le
    _ = B := by simp

theorem gnhier_l2 [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {R : ℝ} {Kb : ℕ} {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {S : ℕ → SamplingTree d V}
    (hroot : ∀ N, (S N).root = (S 0).root) (hpar : ∀ N, (S N).parent = (S 0).parent)
    (hbuf : ∀ N, (S N).buffer ≤ Kb)
    (hϱ : ∀ N v, molecularRatio (M N).nu (γ N) cstar ((S N).scale v + 2) ≤ R)
    {lam : Fin V → ℝ} (hlim : ∀ v, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (S N).outer
      ((S N).scale v)) atTop (𝓝 (lam v)))
    {π : ℕ → PMF (Fin V → Fin d → ℤ)} (hπ : ∀ N, (S N).IsSamplingLaw (π N))
    {lam₂ : Fin V → Fin V → ℝ} (hl2 : ∀ v w, lam₂ v w = lam ((S 0).meet v w))
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {T : MatrixChaos.RootedMetricTree V} (hTh : T.height = lam) (hTb : T.branchHeight = lam₂)
    {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Mat d}
    (hΞ : MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀))
    (g : (Fin V → Mat d × Mat d) →ᵇ ℝ) :
    Tendsto (fun N ↦ ∫ q, gnhierPhi (M N) (S N).outer (S N).scale g
      (∫ ω, g (gnhierY T lam Ξ ω) ∂P₁) q ^ 2 ∂(π N).toMeasure) atTop (𝓝 0) := by
  classical
  have hfun : (fun i ↦ lam₂ i i) = lam := funext fun i ↦ by rw [hl2, (S 0).gnhier_meet_self]
  obtain ⟨ε, δ, 𝓡, hε, hδ, hroot𝓡, h𝓡, href⟩ := gnhier_regions (by omega) hcstar.1 hγ hγ0 S hroot hpar hlim
  set gb : ℝ := ∫ ω, g (gnhierY T lam Ξ ω) ∂P₁ with hgb
  have hgb' : |gb| ≤ ‖g‖ := gnhier_abs_integral_bcf g _
  set B : ℝ := (2 * ‖g‖) ^ 2 with hB
  let F : ℕ → (Fin V → Fin d → ℤ) → ℝ≥0∞ := fun N q ↦ ENNReal.ofReal
    (gnhierPhi (M N) (S N).outer (S N).scale g gb q ^ 2)
  have hFB : ∀ N q, F N q ≤ ENNReal.ofReal B := fun N q ↦
    ENNReal.ofReal_le_ofReal (gnhier_phi_bound _ _ _ g gb hgb' q)
  set C : ℝ := (((2 * 3 ^ Kb) ^ d : ℝ)) ^ V with hC
  have hCpos : 0 < C := by positivity
  have hcmp : ∀ N, ∫⁻ q, F N q ∂(π N).toMeasure ≤ ENNReal.ofReal C *
      ∫⁻ ω, gnhierJ (S N).outer (S N).scale (F N) ((S N).off ω) ∂(S N).ref := fun N ↦ by
    rw [hC, ENNReal.ofReal_pow (by positivity)]
    exact (S N).gnhier_cmp (hπ N) (hbuf N) (F N)
  have hmain : ∀ ε₀ > 0, ∀ᶠ N in atTop, ∫⁻ q, F N q ∂(π N).toMeasure ≤
      ENNReal.ofReal (C * (2 * ε₀)) := fun ε₀ hε₀ ↦ by
    have hcore := gnhier_core hd hcstar hγ hγ0 hM hRot (m := fun N ↦ (S N).outer)
      (n := fun N ↦ (S N).scale) (fun N v ↦ (S N).scale_le v) hϱ hε
      (fun N r hr ↦ by simpa [hroot N] using hroot𝓡 N r hr) (o := (S 0).root)
      (fun N r hr v w ↦ by rw [hl2]; exact h𝓡 N r hr v w) hG₀ (hTh.trans hfun.symm) hTb hΞ g hε₀
    rw [hfun] at hcore
    filter_upwards [hcore, hδ.eventually (gt_mem_nhds (div_pos hε₀ (by positivity : 0 < B + 1)))]
      with N hN hδN
    refine (hcmp N).trans ?_
    rw [ENNReal.ofReal_mul hCpos.le]
    refine mul_le_mul' le_rfl ?_
    have hpt : ∀ ω, gnhierJ (S N).outer (S N).scale (F N) ((S N).off ω) ≤
        {ω | (S N).off ω ∉ 𝓡 N}.indicator (fun _ ↦ ENNReal.ofReal B) ω + ENNReal.ofReal ε₀ := fun ω ↦ by
      by_cases h : (S N).off ω ∈ 𝓡 N
      · exact (hN _ h).le.trans le_add_self
      · rw [Set.indicator_of_mem (show ω ∈ {ω | (S N).off ω ∉ 𝓡 N} from h)]
        exact (gnhier_J_le (hFB N) _).trans le_self_add
    calc ∫⁻ ω, gnhierJ (S N).outer (S N).scale (F N) ((S N).off ω) ∂(S N).ref ≤
        ∫⁻ ω, ({ω | (S N).off ω ∉ 𝓡 N}.indicator (fun _ ↦ ENNReal.ofReal B) ω +
          ENNReal.ofReal ε₀) ∂(S N).ref := lintegral_mono hpt
      _ = ∫⁻ ω, {ω | (S N).off ω ∉ 𝓡 N}.indicator (fun _ ↦ ENNReal.ofReal B) ω ∂(S N).ref +
          ENNReal.ofReal ε₀ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (δ N) + ENNReal.ofReal ε₀ :=
        add_le_add_left ((lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl (href N))) _
      _ ≤ ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ := by
        refine add_le_add_left ?_ _
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt 0 (δ N) with h | h
        · have := (lt_div_iff₀ (by positivity : (0 : ℝ) < B + 1)).1 hδN
          nlinarith
        · nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ B) (neg_nonneg.2 h.le)]
      _ = ENNReal.ofReal (2 * ε₀) := by
        rw [← ENNReal.ofReal_add hε₀.le hε₀.le]; ring_nf
  have hint : ∀ N, ∫ q, gnhierPhi (M N) (S N).outer (S N).scale g gb q ^ 2 ∂(π N).toMeasure =
      (∫⁻ q, F N q ∂(π N).toMeasure).toReal := fun N ↦
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q ↦ sq_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun N ↦ lt_of_lt_of_le ha
    (integral_nonneg fun _ ↦ sq_nonneg _), fun a ha ↦ ?_⟩
  filter_upwards [hmain (a / (4 * C)) (by positivity)] with N hN
  rw [hint N]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have : C * (2 * (a / (4 * C))) = a / 2 := by field_simp; ring
  linarith

end IntermittentField
