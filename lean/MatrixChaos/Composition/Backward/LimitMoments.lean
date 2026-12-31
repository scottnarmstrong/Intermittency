module

public import MatrixChaos.Composition.Backward.Join
import MatrixChaos.Composition.Backward.SplitMoments
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Jacobian.Difference
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The spatial and temporal moment bounds pass to the backward limits. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ}

private theorem backFlow_lintegral_sub_limit_le {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSub₂ F]
    {A B : ℕ → Ω → F} {a b : Ω → F} {q : ℕ} {C : ℝ≥0∞}
    (hA : TendstoInMeasure P A atTop a) (hB : TendstoInMeasure P B atTop b)
    (hmA : ∀ n, Measurable (A n)) (hmB : ∀ n, Measurable (B n))
    (hC : ∀ n, (∫⁻ ω, ‖A n ω - B n ω‖ₑ ^ q ∂P) ≤ C) :
    (∫⁻ ω, ‖a ω - b ω‖ₑ ^ q ∂P) ≤ C := by
  obtain ⟨i, hi, hia⟩ := hA.exists_seq_tendsto_ae
  obtain ⟨j, hj, hjb⟩ := (hB.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => ‖A (i (j n)) ω - B (i (j n)) ω‖ₑ ^ q) atTop
      (𝓝 (‖a ω - b ω‖ₑ ^ q)) := by
    filter_upwards [hia, hjb] with ω ha hb
    exact ((ENNReal.continuous_pow q).tendsto _).comp (((ha.comp hj.tendsto_atTop).sub hb).enorm)
  rw [lintegral_congr_ae (hlim.mono fun _ h => h.liminf_eq.symm)]
  exact (lintegral_liminf_le fun n => ((hmA _).sub (hmB _)).enorm.pow_const q).trans
    (liminf_le_of_frequently_le' ((Filter.Eventually.of_forall (fun n => hC (i (j n)))).frequently))

variable [IsProbabilityMeasure P]

/-- At fixed spatial points, the backward limits have moments of order `q/2`
in both time increments and moments of order `q` in space. -/
theorem backFlow_limit_moments (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (T : ℝ≥0) {q : ℕ} (hq : 2 ≤ q)
    {F : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ s t, s ≤ t → ∀ x,
      Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - F s t ω x) 2 P)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω =>
        fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J s t ω x) 2 P) atTop (𝓝 0)) :
    ∃ C K : ℝ≥0,
      (∀ s t, s ≤ t → t ≤ T → ∀ x y,
        (∫⁻ ω, ‖F s t ω x - F s t ω y‖ₑ ^ q ∂P) ≤ C * edist x y ^ q ∧
        (∫⁻ ω, ‖J s t ω x - J s t ω y‖ₑ ^ q ∂P) ≤ C * edist x y ^ q) ∧
      ∀ s r t, s ≤ r → r ≤ t → t ≤ T → ∀ x,
        (∫⁻ ω, ‖F s t ω x - F r t ω x‖ₑ ^ q ∂P) ≤ K * edist s r ^ ((q : ℝ) / 2) ∧
        (∫⁻ ω, ‖J s t ω x - J r t ω x‖ₑ ^ q ∂P) ≤ K * edist s r ^ ((q : ℝ) / 2) ∧
        (∫⁻ ω, ‖F s t ω x - F s r ω x‖ₑ ^ q ∂P) ≤ K * edist r t ^ ((q : ℝ) / 2) ∧
        (∫⁻ ω, ‖J s t ω x - J s r ω x‖ₑ ^ q ∂P) ≤ K * edist r t ^ ((q : ℝ) / 2) := by
  obtain ⟨C, _, hC⟩ := backFlow_euler_moments hd hQ hW hg T hq
  obtain ⟨K, hK⟩ := backFlow_join_moments hd hQ hW hg T hq
  have hN (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
  let A (s t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :=
    compEulerBack W g s t (2 ^ n) ω x
  let D (s t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) :=
    fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x
  have hm {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
      Measurable (A s t x n) ∧ Measurable (D s t x n) :=
    let h := backFlow_measurable_euler (g := g) hW hst (hN n) x
    ⟨h.1.mono (backFlow_compSigma_le hW s t) le_rfl, h.2.mono (backFlow_compSigma_le hW s t) le_rfl⟩
  have hpF s t (hst : s ≤ t) x : TendstoInMeasure P (A s t x) atTop (fun ω => F s t ω x) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0) (hconv s t hst x).1
  have hpJ s t (hst : s ≤ t) x : TendstoInMeasure P (D s t x) atTop (fun ω => J s t ω x) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0) (hconv s t hst x).2
  refine ⟨C, K, ?_, ?_⟩
  · intro s t hst ht x y
    exact ⟨backFlow_lintegral_sub_limit_le (hpF s t hst x) (hpF s t hst y)
        (fun n => (hm hst x n).1) (fun n => (hm hst y n).1) (fun n => (hC hst ht (hN n) x y).2.1),
      backFlow_lintegral_sub_limit_le (hpJ s t hst x) (hpJ s t hst y)
        (fun n => (hm hst x n).2) (fun n => (hm hst y n).2) (fun n => (hC hst ht (hN n) x y).2.2.2.1)⟩
  · intro s r t hsr hrt ht x
    obtain ⟨hF, hJ⟩ := hconv s t (hsr.trans hrt) x
    have hc := backFlow_tendsto_join hd hQ hW hg hsr hrt x le_rfl hF hJ
    let V := revNoise W t
    let b : ℝ≥0 → ℝ≥0 → ℝ := fun _ v => Real.sqrt (g (t - v))
    let π (n : ℕ) := gridOn (t - t) (t - r) (2 ^ n) ++ (gridOn (t - r) (t - s) (2 ^ n)).tail
    have hE (n : ℕ) := backFlow_euler_join_eq (W := W) (g := g) hsr hrt (le_refl t) (hN n)
    have hFm (n : ℕ) : Measurable (fun ω => (compEulerBack W g s r (2 ^ n) ω ∘
        compEulerBack W g r t (2 ^ n) ω) x) := by
      simp_rw [hE n]
      have h := hW.isFlowDriver_rev hd hQ t
      exact (measurable_flowEuler (V := V) (b := b) (π := π n) (fun u ω => (h.smooth u ω).continuous)
        (fun p _ y => (h.measurable p.2 y).sub (h.measurable p.1 y))).comp
        (measurable_id.prodMk measurable_const)
    have hJm (n : ℕ) : Measurable (fun ω => fderiv ℝ (compEulerBack W g s r (2 ^ n) ω ∘
        compEulerBack W g r t (2 ^ n) ω) x) := by
      simp_rw [hE n]
      exact ((hW.isFlowDriver_rev hd hQ t).measurable_fderiv_flowEuler (b := b) (π n)).comp
        (measurable_id.prodMk measurable_const)
    have hpFc := tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0) hc.1
    have hpJc := tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0) hc.2
    exact ⟨backFlow_lintegral_sub_limit_le hpFc (hpF r t hrt x)
        hFm (fun n => (hm hrt x n).1) (fun n => (hK hsr hrt ht (hN n) x).1),
      backFlow_lintegral_sub_limit_le hpJc (hpJ r t hrt x)
        hJm (fun n => (hm hrt x n).2) (fun n => (hK hsr hrt ht (hN n) x).2.1),
      backFlow_lintegral_sub_limit_le hpFc (hpF s r hsr x)
        hFm (fun n => (hm hsr x n).1) (fun n => (hK hsr hrt ht (hN n) x).2.2.1),
      backFlow_lintegral_sub_limit_le hpJc (hpJ s r hsr x)
        hJm (fun n => (hm hsr x n).2) (fun n => (hK hsr hrt ht (hN n) x).2.2.2)⟩

end MatrixChaos
