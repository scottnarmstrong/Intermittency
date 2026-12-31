module

public import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Common.RandDist.Pathwise
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-! A localized mean-square Sobolev Cauchy family has a random-distribution limit. -/

public section

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal

namespace MatrixChaos

open RandDist

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Test (d : ℕ) := TestFunction (⊤ : Opens (Space d)) ℝ ⊤
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Dist (d : ℕ) := Distribution (⊤ : Opens (Space d)) (Mat d) ⊤

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private noncomputable def localizedNorm (s : ℝ) (χ : Test d) (U V : Dist d) : ℝ≥0∞ :=
  sobolevNegNorm s (fun Φ => matPairing (testSmul χ Φ) U - matPairing (testSmul χ Φ) V)

private theorem aemeasurable_localizedNorm (s : ℝ) (χ : Test d) {U V : Ω → Dist d}
    (hU : IsRandomDistribution U) (hV : IsRandomDistribution V) :
    AEMeasurable (fun ω => localizedNorm s χ (U ω) (V ω)) P :=
  aemeasurable_sobolevNegNorm s (fun Φ => (hU (testSmul χ Φ)).sub (hV (testSmul χ Φ))) (.of_forall fun ω =>
    ((continuous_matPairing (U ω)).comp (continuous_testSmul χ)).sub
      ((continuous_matPairing (V ω)).comp (continuous_testSmul χ)))

private theorem exists_cofinal_geometric {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] (F : ℕ → ι → ι → ℝ≥0∞)
    (hF : ∀ k, Tendsto (fun p : ι × ι => F k p.1 p.2) (l ×ˢ l) (𝓝 0)) :
    ∃ a : ℕ → ι, Tendsto a atTop l ∧
      ∀ n k : ℕ, k ≤ n → F k (a n) (a (n + 1)) ≤ ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := by
  obtain ⟨S, hAnti, hS⟩ := l.exists_antitone_seq
  have hsmall (n k : ℕ) : ∃ W ∈ l, ∀ x ∈ W, ∀ y ∈ W,
      F k x y ≤ ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 := by
    have hbase : 0 < (2⁻¹ : ℝ≥0∞) := ENNReal.inv_pos.mpr (by norm_num)
    have hpos : 0 < ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hbase.ne'))
    obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.mp
      ((hF k).eventually (gt_mem_nhds hpos))
    exact ⟨A ∩ B, inter_mem hA hB, fun x hx y hy => (hAB hx.1 hy.2).le⟩
  choose W hW hw using hsmall
  have hchoose (n : ℕ) : ∃ x ∈ S n, ∀ m ∈ Finset.range (n + 1),
      ∀ k ∈ Finset.range (m + 1), x ∈ W m k := by
    have hSn : ∀ᶠ x in l, x ∈ S n := hS.mpr ⟨n, Subset.rfl⟩
    have hWn : ∀ᶠ x in l, ∀ m ∈ Finset.range (n + 1),
        ∀ k ∈ Finset.range (m + 1), x ∈ W m k :=
      (eventually_all_finset _).mpr (fun m _ =>
        (eventually_all_finset _).mpr (fun k _ => hW m k))
    exact (hSn.and hWn).exists
  choose a ha haW using hchoose
  refine ⟨a, ?_, fun n k hk => hw n k _ (haW n n (by simp) k (by simpa using hk))
    _ (haW (n + 1) n (by simp) k (by simpa using hk))⟩
  intro T hT
  obtain ⟨m, hm⟩ := hS.mp hT
  apply mem_atTop_sets.mpr
  use m
  intro n hn
  exact hm (hAnti hn (ha n))

private theorem lintegral_le_sqrt_lintegral_sq [IsProbabilityMeasure P] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) :
    (∫⁻ ω, f ω ∂P) ≤ (∫⁻ ω, f ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hf
    (g := fun _ => 1) measurable_const.aemeasurable
  simpa only [Pi.mul_apply, mul_one, ← Nat.cast_ofNat (R := ℝ) (n := 2),
    ENNReal.rpow_natCast, one_pow, lintegral_const, measure_univ, ENNReal.one_rpow] using hh

private theorem ae_summable_localizedNorm [IsProbabilityMeasure P] {s : ℝ}
    (U : ℕ → Ω → Dist d) (hU : ∀ n, IsRandomDistribution (U n))
    (h : ∀ n k : ℕ, k ≤ n →
      (∫⁻ ω, localizedNorm s (cutoff d k) (U n ω) (U (n + 1) ω) ^ 2 ∂P) ≤
        ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, (∑' n, localizedNorm s (cutoff d k) (U (n + k) ω) (U (n + k + 1) ω)) ≠ ⊤ := by
  refine ae_all_iff.mpr fun k => ?_
  let f (n : ℕ) (ω : Ω) := localizedNorm s (cutoff d k) (U (n + k) ω) (U (n + k + 1) ω)
  have hf (n : ℕ) : AEMeasurable (f n) P := aemeasurable_localizedNorm _ _ (hU _) (hU _)
  have hbound (n : ℕ) : (∫⁻ ω, f n ω ∂P) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    refine (lintegral_le_sqrt_lintegral_sq (hf n)).trans ?_
    have hb := ENNReal.rpow_le_rpow (h (n + k) k (by omega)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at hb
    exact hb.trans (pow_le_pow_right_of_le_one' (by norm_num) (by omega))
  apply (ae_lt_top' (AEMeasurable.tsum hf) ?_).mono fun _ hall => hall.ne
  rw [lintegral_tsum hf]
  exact ((ENNReal.tsum_le_tsum hbound).trans_lt
    (by rw [ENNReal.tsum_geometric_two]; norm_num)).ne

private theorem exists_measurable_pathwise_limit {s : ℝ} (U : ℕ → Ω → Dist d)
    (hU : ∀ n, IsRandomDistribution (U n))
    (h : ∀ᵐ ω ∂P, ∀ k : ℕ,
      (∑' n, localizedNorm s (cutoff d k) (U (n + k) ω) (U (n + k + 1) ω)) ≠ ⊤) :
    ∃ M : Ω → Dist d, IsRandomDistribution M ∧ ∀ᵐ ω ∂P,
      ∀ Φ, Tendsto (fun n => matPairing Φ (U n ω)) atTop (𝓝 (matPairing Φ (M ω))) := by
  classical
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hex (ω : Ω) (hω : ω ∉ N) : ∃ V : Dist d,
      ∀ Φ, Tendsto (fun n => matPairing Φ (U n ω)) atTop (𝓝 (matPairing Φ V)) :=
    exists_distribution_of_summable (s := s) (fun n => U n ω) (by
      by_contra hb
      exact hω (hNsub hb))
  choose V hV using hex
  let M (ω : Ω) : Dist d := if hω : ω ∉ N then V ω hω else 0
  refine ⟨M, fun Φ => ?_, ?_⟩
  · let G (n : ℕ) := N.piecewise (fun _ => (0 : ℝ)) (fun ω => matPairing Φ (U n ω))
    apply measurable_of_tendsto_metrizable (f := G)
    · exact fun n => measurable_const.piecewise hNm (hU n Φ)
    · apply tendsto_pi_nhds.mpr
      intro ω
      by_cases hω : ω ∈ N
      · simp [G, M, hω, matPairing]
      · simpa [G, M, hω] using hV ω hω Φ
  · filter_upwards [(ae_iff.mpr (by simpa using hN) : ∀ᵐ ω ∂P, ω ∉ N)] with ω hω
    simpa [M, hω] using hV ω hω

private theorem localizedNorm_sq_le_liminf (s : ℝ) (χ : Test d) (A B : Dist d) (V : ℕ → Dist d)
    (hV : ∀ Φ, Tendsto (fun n => matPairing Φ (V n)) atTop (𝓝 (matPairing Φ B))) :
    localizedNorm s χ A B ^ 2 ≤ liminf (fun n => localizedNorm s χ A (V n) ^ 2) atTop := by
  have hh : localizedNorm s χ A B ≤ liminf (fun n => localizedNorm s χ A (V n)) atTop := by
    apply iSup₂_le
    intro Φ hΦ
    have ht : Tendsto (fun n => ‖matPairing (testSmul χ Φ) A -
        matPairing (testSmul χ Φ) (V n)‖ₑ) atTop
        (𝓝 ‖matPairing (testSmul χ Φ) A - matPairing (testSmul χ Φ) B‖ₑ) :=
      (tendsto_const_nhds.sub (hV (testSmul χ Φ))).enorm
    rw [← ht.liminf_eq]
    exact liminf_le_liminf (.of_forall fun n => le_iSup_of_le Φ (le_iSup_of_le hΦ le_rfl))
  have hm : Monotone (fun z : ℝ≥0∞ => z ^ 2) := fun _ _ hab => pow_le_pow_left' hab 2
  exact (hm hh).trans_eq
    (hm.map_liminf_of_continuousAt (fun n => localizedNorm s χ A (V n))
      (ENNReal.continuous_pow 2).continuousAt)

private theorem tendsto_localizedNorm_of_ae_tendsto {ι : Type*} {l : Filter ι}
    {U : ι → Ω → Dist d} (hU : ∀ n, IsRandomDistribution (U n))
    {M : Ω → Dist d} {a : ℕ → ι} (ha : Tendsto a atTop l)
    (hM : ∀ᵐ ω ∂P, ∀ Φ, Tendsto (fun n => matPairing Φ (U (a n) ω)) atTop (𝓝 (matPairing Φ (M ω))))
    (χ : Test d) (s : ℝ)
    (hc : Tendsto (fun p : ι × ι => ∫⁻ ω, localizedNorm s χ (U p.1 ω) (U p.2 ω) ^ 2 ∂P)
      (l ×ˢ l) (𝓝 0)) :
    Tendsto (fun t => ∫⁻ ω, localizedNorm s χ (U t ω) (M ω) ^ 2 ∂P) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨X, hX, Y, hY, hXY⟩ := eventually_prod_iff.mp
    (hc.eventually (gt_mem_nhds hε))
  filter_upwards [hX] with t ht
  have hbound (n : ℕ) : AEMeasurable (fun ω => localizedNorm s χ (U t ω) (U (a n) ω) ^ 2) P :=
    (aemeasurable_localizedNorm s χ (hU t) (hU (a n))).pow_const _
  have hlim := (lintegral_mono_ae (hM.mono fun ω hω =>
    localizedNorm_sq_le_liminf s χ (U t ω) (M ω) (fun n => U (a n) ω) hω)).trans
    (lintegral_liminf_le' hbound)
  exact hlim.trans (liminf_le_of_frequently_le'
    ((ha.eventually hY).mono fun _ hn => (hXY ht hn).le).frequently)

variable [IsProbabilityMeasure P] in
/-- A family Cauchy in mean-square local Sobolev norm has a common random-distribution limit
for every cutoff and every order above the threshold. -/
theorem exists_randomDistribution_of_cauchy {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot]
    {u : ι → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hu : ∀ t, Measurable (Function.uncurry (u t)))
    (hloc : ∀ t (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => χ x * u t ω x i j) ∧
        MemLp (fun x => χ x * u t ω x i j) 2)
    (hcauchy : ∀ (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
      (s : ℝ), s₀ < s →
      Tendsto (fun p : ι × ι => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
        funPairing (testMatrix (testSmul χ Φ)) (u p.1 ω) -
          funPairing (testMatrix (testSmul χ Φ)) (u p.2 ω)) ^ 2 ∂P) (l ×ˢ l) (𝓝 0)) :
    ∃ M : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤,
      IsRandomDistribution M ∧
        ∀ (χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) (s : ℝ), s₀ < s →
          Tendsto (fun t => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
            funPairing (testMatrix (testSmul χ Φ)) (u t ω) -
              matPairing (testSmul χ Φ) (M ω)) ^ 2 ∂P) l (𝓝 0) := by
  have hrep (t : ι) := exists_randomDistribution_of_field (hu t)
    (fun n => (hloc t (cutoff d n)).mono fun _ hh i j => (hh i j).1)
  choose U hU hUeq using hrep
  have hc (χ : Test d) (s : ℝ) (hs : s₀ < s) :
      Tendsto (fun p : ι × ι => ∫⁻ ω, localizedNorm s χ (U p.1 ω) (U p.2 ω) ^ 2 ∂P)
        (l ×ˢ l) (𝓝 0) := by
    apply (hcauchy χ s hs).congr
    intro p
    apply lintegral_congr_ae
    filter_upwards [hUeq p.1, hUeq p.2] with ω h₁ h₂
    simp only [localizedNorm, h₁, h₂]
  let r := 2 * s₀ + 1
  obtain ⟨a, ha, hsmall⟩ := exists_cofinal_geometric
    (fun k t t' => ∫⁻ ω, localizedNorm r (cutoff d k) (U t ω) (U t' ω) ^ 2 ∂P)
    (fun k => hc (cutoff d k) r (by dsimp [r]; linarith only [hs₀]))
  obtain ⟨M, hM, hlim⟩ := exists_measurable_pathwise_limit (fun n => U (a n))
    (fun n => hU (a n)) (ae_summable_localizedNorm (fun n => U (a n)) (fun n => hU (a n)) hsmall)
  refine ⟨M, hM, fun χ s hs => ?_⟩
  apply (tendsto_localizedNorm_of_ae_tendsto hU ha hlim χ s (hc χ s hs)).congr
  intro t
  apply lintegral_congr_ae
  filter_upwards [hUeq t] with ω hω
  simp only [localizedNorm, hω]

end MatrixChaos
