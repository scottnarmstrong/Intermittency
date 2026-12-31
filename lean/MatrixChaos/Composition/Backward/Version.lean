module

public import MatrixChaos.Composition.Backward.Limit
public import MatrixChaos.Frozen.Defs.compSigma
import MatrixChaos.Composition.Backward.Adapted
import MatrixChaos.Composition.Backward.LimitMoments
import MatrixChaos.Composition.Backward.SplitMoments
import MatrixChaos.Common.KolmogorovC1.Version
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! A jointly continuous version of the backward flow and its first derivative. -/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : ℝ≥0 → ℝ}

private theorem backFlow_three_moments {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [MeasurableSub₂ F]
    {A B C D : Ω → F} (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    {q : ℕ} (hq : 1 ≤ q) {a b c : ℝ≥0∞}
    (h₁ : ∫⁻ ω, ‖A ω - B ω‖ₑ ^ q ∂P ≤ a) (h₂ : ∫⁻ ω, ‖B ω - C ω‖ₑ ^ q ∂P ≤ b)
    (h₃ : ∫⁻ ω, ‖C ω - D ω‖ₑ ^ q ∂P ≤ c) :
    ∫⁻ ω, ‖A ω - D ω‖ₑ ^ q ∂P ≤ ((2 : ℝ≥0∞) ^ (q - 1)) ^ (2 : ℕ) * (a + b + c) := by
  let k := (2 : ℝ≥0∞) ^ (q - 1)
  have hk : 1 ≤ k := one_le_pow₀ (by simp : (1 : ℝ≥0∞) ≤ 2)
  have h (U V X : Ω → F) (hm : Measurable (fun ω => U ω - V ω)) :
      (∫⁻ ω, ‖U ω - X ω‖ₑ ^ q ∂P) ≤
        k * ((∫⁻ ω, ‖U ω - V ω‖ₑ ^ q ∂P) + ∫⁻ ω, ‖V ω - X ω‖ₑ ^ q ∂P) := by
    simpa only [sub_add_sub_cancel] using backFlow_lintegral_add_pow_le (k := fun ω => V ω - X ω)
      hq (hm.enorm.pow_const q).aemeasurable
  calc
    _ ≤ k * ((∫⁻ ω, ‖A ω - C ω‖ₑ ^ q ∂P) + ∫⁻ ω, ‖C ω - D ω‖ₑ ^ q ∂P) :=
      h A C D (hA.sub hC)
    _ ≤ k * (k * (a + b) + c) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add ((h A B C (hA.sub hB)).trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) zero_le)) h₃)
        zero_le
    _ ≤ k ^ 2 * (a + b + c) := by
      rw [pow_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [mul_add k (a + b) c]
      exact add_le_add le_rfl (le_mul_of_one_le_left' hk)

private theorem backFlow_full_moment {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [MeasurableSub₂ F]
    {L : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → F} {q : ℕ} (hq : 1 ≤ q)
    {C : ℝ≥0} {T : ℝ≥0} (hm : ∀ s t x, Measurable fun ω => L s t ω x)
    (hspace : ∀ s t, s ≤ t → t ≤ T → ∀ x y,
      (∫⁻ ω, ‖L s t ω x - L s t ω y‖ₑ ^ q ∂P) ≤ C * edist x y ^ q)
    (hstart : ∀ s r t, s ≤ r → r ≤ t → t ≤ T → ∀ x,
      (∫⁻ ω, ‖L s t ω x - L r t ω x‖ₑ ^ q ∂P) ≤ C * edist s r ^ ((q : ℝ) / 2))
    (hend : ∀ s r t, s ≤ r → r ≤ t → t ≤ T → ∀ x,
      (∫⁻ ω, ‖L s t ω x - L s r ω x‖ₑ ^ q ∂P) ≤ C * edist r t ^ ((q : ℝ) / 2))
    {s t s' t' : ℝ≥0} (hst : s ≤ t) (hst' : s' ≤ t') (ht : t ≤ T) (ht' : t' ≤ T)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ ω, ‖L s t ω x - L s' t' ω x'‖ₑ ^ q ∂P) ≤
      (((2 : ℝ≥0∞) ^ (q - 1)) ^ (2 : ℕ) * C) *
        (edist s s' ^ ((q : ℝ) / 2) + edist t t' ^ ((q : ℝ) / 2) + edist x x' ^ q) := by
  have hrev (a b : F) : ‖b - a‖ₑ = ‖a - b‖ₑ := by
    simp only [← edist_eq_enorm_sub]
    exact edist_comm _ _
  wlog htt : t ≤ t' generalizing s t s' t' x x'
  · simpa only [hrev (L s t _ x) (L s' t' _ x'), edist_comm s' s, edist_comm t' t, edist_comm x' x] using
      this hst' hst ht' ht x' x (le_of_not_ge htt)
  have h₁ := hend s t t' hst htt ht' x
  have h₂ : (∫⁻ ω, ‖L s t' ω x - L s' t' ω x‖ₑ ^ q ∂P) ≤ C * edist s s' ^ ((q : ℝ) / 2) := by
    rcases le_total s s' with h | h
    · exact hstart s s' t' h hst' ht' x
    · simpa only [hrev (L s t' _ x) (L s' t' _ x), edist_comm s' s] using hstart s' s t' h (hst.trans htt) ht' x
  have h₃ := hspace s' t' hst' ht' x x'
  have h₁' : (∫⁻ ω, ‖L s t ω x - L s t' ω x‖ₑ ^ q ∂P) ≤ C * edist t t' ^ ((q : ℝ) / 2) := by
    simpa only [hrev (L s t _ x) (L s t' _ x)] using h₁
  refine (backFlow_three_moments (hm s t x) (hm s t' x) (hm s' t' x) hq h₁' h₂ h₃).trans_eq ?_
  rw [← mul_add, ← mul_add, mul_assoc, add_comm (edist t t' ^ ((q : ℝ) / 2))]

variable [IsProbabilityMeasure P]

/-- The backward Euler limits admit a version continuous jointly in both
times and the starting point, with a jointly continuous spatial derivative. -/
theorem exists_backward_C1_version (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) :
    ∃ (F : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (J : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      (∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 ω p.2.2)
        {p | p.1 ≤ p.2.1}) ∧
      (∀ ω, ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => J p.1 p.2.1 ω p.2.2)
        {p | p.1 ≤ p.2.1}) ∧
      (∀ ω s t, s ≤ t → ∀ x, HasFDerivAt (F s t ω) (J s t ω x) x) ∧
      ∀ s t, s ≤ t → ∀ x,
        (Measurable[compSigma P W s t] (fun ω => F s t ω x) ∧
          Measurable[compSigma P W s t] (fun ω => J s t ω x)) ∧
        ∀ q : ℕ, 2 ≤ q →
          (MemLp (fun ω => F s t ω x) q P ∧ MemLp (fun ω => J s t ω x) q P) ∧
          Tendsto (fun n : ℕ => eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω x - F s t ω x) q P)
            atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ =>
            eLpNorm (fun ω => fderiv ℝ (compEulerBack W g s t (2 ^ n) ω) x - J s t ω x) q P)
            atTop (𝓝 0) := by
  choose L K hLm hKm hlim using fun s t : ℝ≥0 =>
    backFlow_limit hd hQ hW hg (min_le_right s t)
  let A (n : ℕ) (s t : ℝ≥0) := compEulerBack W g (min s t) t (2 ^ n)
  let B (n : ℕ) (s t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := fderiv ℝ (A n s t ω) x
  have hN (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by decide) n
  have hdA n s t ω : ContDiff ℝ 1 (A n s t ω) :=
    backFlow_contDiff_euler hW (min_le_right s t) (hN n) ω
  have hm n s t x :=
    let h := backFlow_measurable_euler (g := g) hW (min_le_right s t) (hN n) x
    And.intro (h.1.mono (backFlow_compSigma_le hW (min s t) t) le_rfl)
      (h.2.mono (backFlow_compSigma_le hW (min s t) t) le_rfl)
  have hKm' s t x : Measurable (fun ω => K s t ω x) :=
    (hKm s t).comp (measurable_id.prodMk measurable_const)
  have hconv s t (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :=
    (hlim s t x 2 le_rfl).2 |> fun h => (min_eq_left hst) ▸ h
  let q := 2 * (d + 2) + 1
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hqr : (2 * ((d : ℝ) + 2)) < (q : ℝ) := by dsimp [q]; push_cast; linarith
  have hMom : ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ s t s' t' : ℝ≥0, s ≤ t → s' ≤ t' → t ≤ T → t' ≤ T →
      ∀ x x' : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ T → ‖x'‖ ≤ T →
      ∫⁻ ω, ‖L s t ω x - L s' t' ω x'‖ₑ ^ (q : ℝ) ∂P + ∫⁻ ω, ‖K s t ω x - K s' t' ω x'‖ₑ ^ (q : ℝ) ∂P ≤
        M * (edist s s' ^ ((q : ℝ) / 2) + edist t t' ^ ((q : ℝ) / 2) + edist x x' ^ (q : ℝ)) := by
    intro T
    obtain ⟨C, D, hS, hT⟩ := backFlow_limit_moments hd hQ hW hg T hq hconv
    let M := max C D
    let k := ((2 : ℝ≥0) ^ (q - 1)) ^ 2
    have hC : (C : ℝ≥0∞) ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.2 (le_max_left _ _)
    have hD : (D : ℝ≥0∞) ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.2 (le_max_right _ _)
    refine ⟨k * M + k * M, fun s t s' t' hst hst' ht ht' x x' _ _ => ?_⟩
    have hF := backFlow_full_moment (C := M) (by omega : 1 ≤ q) hLm
      (fun a b hab hb y z => (hS a b hab hb y z).1.trans (mul_le_mul_of_nonneg_right hC zero_le))
      (fun a b c hab hbc hc y => (hT a b c hab hbc hc y).1.trans (mul_le_mul_of_nonneg_right hD zero_le))
      (fun a b c hab hbc hc y => (hT a b c hab hbc hc y).2.2.1.trans (mul_le_mul_of_nonneg_right hD zero_le))
      hst hst' ht ht' x x'
    have hJ := backFlow_full_moment (C := M) (by omega : 1 ≤ q) hKm'
      (fun a b hab hb y z => (hS a b hab hb y z).2.trans (mul_le_mul_of_nonneg_right hC zero_le))
      (fun a b c hab hbc hc y => (hT a b c hab hbc hc y).2.1.trans (mul_le_mul_of_nonneg_right hD zero_le))
      (fun a b c hab hbc hc y => (hT a b c hab hbc hc y).2.2.2.trans (mul_le_mul_of_nonneg_right hD zero_le))
      hst hst' ht ht' x x'
    simpa only [k, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
      add_mul, ENNReal.rpow_natCast] using add_le_add hF hJ
  have hJb : ∀ T : ℝ≥0, ∃ M : ℝ≥0, ∀ n s t x, t ≤ T → ‖x‖ ≤ T →
      ∫⁻ ω, ‖B n s t ω x‖ₑ ^ (2 : ℕ) ∂P ≤ M := by
    intro T
    obtain ⟨C, _, hC⟩ := backFlow_euler_moments hd hQ hW hg T (q := 2) le_rfl
    exact ⟨C, fun n s t x ht _ => by
      simpa only [B, A] using (hC (min_le_right s t) ht (hN n) x x).2.2.2.2⟩
  obtain ⟨F, J, hFm, hJm, hFc, hJc, hFJ, hVer⟩ := exists_C1_version_of_approx (P := P)
    (F := A) (J := B) (Flim := L) (Jlim := K)
    (fun n s t ω x => ((hdA n s t ω).differentiable one_ne_zero x).hasFDerivAt)
    (fun n s t ω => (hdA n s t ω).continuous_fderiv one_ne_zero)
    hm (fun s t x _ => ⟨(hLm s t x).aemeasurable, (hKm' s t x).aemeasurable⟩)
    (fun s t x _ => by
      refine ⟨?_, ?_⟩
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim s t x 2 le_rfl).2.1
          (fun _ => zero_le) fun _ => (lintegral_enorm_le_eLpNorm_one).trans
            (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim s t x 2 le_rfl).2.2
          (fun _ => zero_le) fun _ => (lintegral_enorm_le_eLpNorm_one).trans
            (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
    hqr hMom hJb
  refine ⟨F, J, hFc, hJc, hFJ, fun s t hst x => ?_⟩
  obtain ⟨heF, heJ⟩ := hVer s t x hst
  have hc (p : ℕ) (hp : 2 ≤ p) := hlim s t x p hp
  have hF (p : ℕ) (hp : 2 ≤ p) :
      Tendsto (fun n => eLpNorm (fun ω => A n s t ω x - F s t ω x) p P) atTop (𝓝 0) :=
    (hc p hp).2.1.congr fun n =>
      eLpNorm_congr_ae (heF.mono fun ω hω => congrArg (fun y => A n s t ω x - y) hω.symm)
  have hJ (p : ℕ) (hp : 2 ≤ p) :
      Tendsto (fun n => eLpNorm (fun ω => B n s t ω x - J s t ω x) p P) atTop (𝓝 0) :=
    (hc p hp).2.2.congr fun n =>
      eLpNorm_congr_ae (heJ.mono fun ω hω => congrArg (fun y => B n s t ω x - y) hω.symm)
  have ha n := backFlow_measurable_euler (g := g) hW hst (hN n) x
  refine ⟨⟨backFlow_measurable_limit hW (fun n => (ha n).1) (hFm s t x) ?_,
    backFlow_measurable_limit hW (fun n => (ha n).2) (hJm s t x) ?_⟩, fun p hp => ?_⟩
  · exact tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0)
      (by simpa only [A, min_eq_left hst, Pi.sub_def, Nat.cast_ofNat] using hF 2 le_rfl)
  · exact tendstoInMeasure_of_tendsto_eLpNorm (by simp : (2 : ℝ≥0∞) ≠ 0)
      (by simpa only [A, B, min_eq_left hst, Pi.sub_def, Nat.cast_ofNat] using hJ 2 le_rfl)
  · exact ⟨⟨(hc p hp).1.1.ae_eq heF.symm, (hc p hp).1.2.ae_eq heJ.symm⟩,
      by simpa only [A, min_eq_left hst] using hF p hp, by simpa only [A, B, min_eq_left hst] using hJ p hp⟩

end MatrixChaos
