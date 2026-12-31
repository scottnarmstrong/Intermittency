module

public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.TwoLevel.WindowAB.TopExpansion
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.TwoLevel.WindowAB.Readout
import AnomalousScaling.TwoLevel.WindowAB.MomentRange
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The affine window estimates

AZ Lemma 9.5(a,b). The witnesses depend on the domain and cutoff. Their
expansions are built at each root of the specified scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

private theorem windowAB_range_mono {κ c γ δ p δ' : ℝ} (h : (γ, p) ∈ admissibleRange κ c δ)
    (hle : δ ≤ δ') : (γ, p) ∈ admissibleRange κ c δ' :=
  ⟨h.1, h.2.1.trans hle, h.2.2⟩

private theorem windowAB_weight_sum {c' l m : ℤ} (hcl : c' ≤ l) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∑ k ∈ Finset.Icc c' m, (if l ≤ k then ENNReal.ofReal (θ ^ (k - l)) else 0) ≤
      ENNReal.ofReal (1 - θ)⁻¹ := by
  let S := Finset.Icc l m
  have hfilter : (Finset.Icc c' m).filter (l ≤ ·) = S := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hcl.trans h.1, h.2⟩, h.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ zpow_nonneg hθ.le _]
  apply ENNReal.ofReal_le_ofReal
  let n (k : ℤ) := (k - l).toNat
  have hn (k : ℤ) (hk : k ∈ S) : (n k : ℤ) = k - l :=
    Int.toNat_of_nonneg (sub_nonneg.2 (Finset.mem_Icc.1 hk).1)
  have hinj : Set.InjOn n (S : Set ℤ) := by
    intro k hk j hj he
    have H := congrArg (fun z : ℕ ↦ (z : ℤ)) he
    rw [hn k hk, hn j hj] at H
    omega
  have hsum : ∑ k ∈ S, θ ^ (k - l) = ∑ n' ∈ S.image n, θ ^ n' := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [← zpow_natCast, hn k hk]
  rw [hsum, ← tsum_geometric_of_lt_one hθ.le hθ1]
  exact (summable_geometric_of_lt_one hθ.le hθ1).sum_le_tsum _ (fun n _ ↦ pow_nonneg hθ.le n)

private theorem windowAB_certify {d : ℕ} [NeZero d] (M : ABKModel d)
    {CX δcnt ε₀ : ℝ} {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ}
    {s₀ rs Ct p γ : ℝ} (hγ : M.gamma = γ) {D aStar D₀ : ℕ} (hD : 16 * D₀ ≤ D)
    {ι : Type} [Countable ι] {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hY : AEMeasurable Y M.P.toMeasure) (E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y)
    (hE : ∀ j, (E.index j).Admissible D₀ 0) {Q A : ℝ≥0∞}
    (hB : ∀ q ∈ Set.Icc 1 Q, E.norm CX (radiusProfile Ct p γ rs) q ≤ A) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar Y
      (fun q ↦ if q ∈ Set.Icc 1 Q then A else ⊤) := by
  refine ⟨hY, ?_⟩
  rw [hγ]
  refine ⟨ι, inferInstance, E, fun j ↦ ?_, fun j ↦ ?_, fun q ↦ ?_⟩
  · exact ⟨(hE j).1.trans (by omega), (hE j).2.1.trans (Nat.zero_le _), (hE j).2.2⟩
  · have H := E.admissible_power hE 15 j
    exact ⟨H.1.trans hD, H.2.1.trans (Nat.zero_le _), H.2.2⟩
  · by_cases hq : q ∈ Set.Icc 1 Q
    · simpa only [ite_eq_left hq] using hB q hq
    · simp only [ite_eq_right hq, le_top]

private theorem windowAB_majorant_measurable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Finset K)
    {ε : K → Ω → ℝ≥0∞} (hε : ∀ k ∈ I, Measurable (ε k))
    {χ : Ω → ℝ≥0∞} (hχ : AEMeasurable χ μ) (w : K → ℝ≥0∞)
    (C v α τ cap : ℝ≥0∞) :
    AEMeasurable (affineWindowMajorant I ε χ w C v α τ cap) μ := by
  unfold affineWindowMajorant
  have hS (w : K → ℝ≥0∞) : Measurable (fun ω ↦ ∑ k ∈ I, w k * ε k ω) :=
    Finset.measurable_sum I fun k hk ↦ measurable_const.mul (hε k hk)
  have hset : MeasurableSet {ω | τ < ∑ k ∈ I, α * ε k ω} :=
    measurableSet_lt measurable_const (hS fun _ ↦ α)
  have hc : AEMeasurable (fun ω ↦ cap * χ ω) μ := measurable_const.aemeasurable.mul hχ
  have hm := hc.indicator hset
  have hm' : AEMeasurable (fun ω ↦ if τ < ∑ k ∈ I, α * ε k ω then cap * χ ω else 0) μ := by
    convert hm using 1
    funext ω
    by_cases h : τ < ∑ k ∈ I, α * ε k ω
    · have h' : ω ∈ {ω | τ < ∑ k ∈ I, α * ε k ω} := h
      rw [ite_eq_left h, Set.indicator_of_mem h']
    · have h' : ω ∉ {ω | τ < ∑ k ∈ I, α * ε k ω} := h
      rw [ite_eq_right h, Set.indicator_of_notMem h']
  exact measurable_const.aemeasurable.mul (((measurable_const.aemeasurable.mul hχ).add
    ((measurable_const.aemeasurable.add hχ).mul (hS w).aemeasurable)).add hm')

private theorem windowAB_error_band {γ p c₀ : ℝ} {h Nstar d : ℕ}
    (hp : 0 ≤ p) (hh : (1 : ℝ) ≤ h) {Q R : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 2 * N * Q ≤ R)
    (hLog : 1 + 2 * d * ((Nstar : ℝ) + 2) ≤ R)
    (hRoom : R * (p + h) ≤ c₀ / (γ * (h : ℝ) ^ 2)) {m c' : ℤ}
    (hm : c' ≤ m) (hspan : m - c' ≤ (Nstar : ℤ) * h)
    {q : ℝ} (hq : 1 ≤ q) (hqu : q ≤ 2 * N * (Q * p)) :
    q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)) ∧
      let r := max q (1 + (d : ℝ) * ((m : ℝ) - (c' - 2 : ℤ)) * Real.log 3)
      r ≤ c₀ / (γ * (h : ℝ) ^ 2) ∧ max p r ≤ R * (p + h) := by
  have hlog : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      (Real.log_lt_sub_one_of_pos three_pos (by norm_num)).le
  have hspan' : (m : ℝ) - (c' : ℝ) ≤ (Nstar : ℝ) * (h : ℝ) := by exact_mod_cast hspan
  have hnon : 0 ≤ (m : ℝ) - (c' - 2 : ℤ) := by
    push_cast
    have H : (c' : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [H]
  have hlog' : 1 + (d : ℝ) * ((m : ℝ) - (c' - 2 : ℤ)) * Real.log 3 ≤ R * h := by
    calc
      _ ≤ 1 + (d : ℝ) * ((m : ℝ) - (c' - 2 : ℤ)) * 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg _) hnon))
      _ ≤ (1 + 2 * d * ((Nstar : ℝ) + 2)) * h := by
        push_cast
        have h1 : (m : ℝ) - (c' : ℝ) + 2 ≤ ((Nstar : ℝ) + 2) * h := by
          linarith only [hspan', hh]
        nlinarith only [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d by positivity), hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right hLog (by positivity)
  have hR1 : 1 ≤ R := by
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith only [hR, mul_le_mul hN0 hQ (by norm_num) (by linarith only [hN0])]
  have hRq : q ≤ R * (p + h) := by
    linarith only [hqu, mul_le_mul_of_nonneg_right hR hp,
      mul_nonneg (zero_le_one.trans hR1) (show (0 : ℝ) ≤ h by positivity)]
  have hRlog := hlog'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) (zero_le_one.trans hR1))
  have hr := max_le hRq hRlog
  exact ⟨⟨hq, hRq.trans hRoom⟩, hr.trans hRoom,
    max_le ((le_add_of_nonneg_right (Nat.cast_nonneg h)).trans
      (le_mul_of_one_le_left (by positivity) hR1)) hr⟩

private theorem windowAB_majorant_bound_real {Cc a w b : ℝ} (hC : 0 ≤ Cc)
    (ha : 0 ≤ a) (hw : 0 ≤ w) (hb : 0 ≤ b) :
    ENNReal.ofReal Cc * (2 * ENNReal.ofReal a + 2 * ENNReal.ofReal w * ENNReal.ofReal b) =
      ENNReal.ofReal (Cc * (2 * a + 2 * w * b)) := by
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hw),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) ha) (mul_nonneg (mul_nonneg (by norm_num) hw) hb),
    ← ENNReal.ofReal_mul hC]

private theorem windowAB_certify_majorants {d : ℕ} [NeZero d]
    {κ s₀ Estar B : ℝ} (hκ : 2 / 3 < κ) {N : ℕ}
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hN : 1 ≤ N) (hB : 1 ≤ B)
    {A L G Cc K C θ : ℝ} {Nstar : ℕ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hG : 0 ≤ G) (hCc : 0 ≤ Cc) (hK : 0 ≤ K) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hAC : A ≤ C) (hCn : Cc * (2 * A + 2 * L) ≤ C)
    (hCθ : Cc * (2 * A + 2 * (1 - θ)⁻¹ * L) ≤ C)
    (hCg : K * (Cc * (2 * A + 2 * ((Nstar : ℝ) + 1) * G) + A) ≤ C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ {γ p c : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ → c ≤ 1 →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ → (1 : ℝ) ≤ h →
      ∀ (M : ABKModel d), M.gamma = γ →
      ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ) (CX δcnt ε₀ rs Ct : ℝ) (D aStar : ℕ),
      4096 * N ≤ D →
      ∀ (c' m : ℤ), c' < m → m - c' ≤ (Nstar : ℤ) * h →
      ∀ (qcap : ℝ≥0∞), qcap ≠ ⊤ →
      let I := Finset.Icc c' m
      ∀ {J ιχ : Type} [Countable ιχ] {χ : (ℤ → ShellField d) → ℝ≥0∞},
      AEMeasurable χ M.P.toMeasure →
      ∀ (Eχ : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ιχ χ),
      (∀ j, (Eχ.index j).Admissible 96 0) →
      let rad := radiusProfile Ct p γ rs
      let a := ENNReal.ofReal (A * Real.sqrt (p * γ))
      let bl := ENNReal.ofReal (L * Real.sqrt (p * γ))
      let bg := ENNReal.ofReal (G * Real.sqrt ((p + h) * γ))
      a ≤ 1 → ENNReal.ofReal (γ ^ 10) ≤ a →
      (∀ q ∈ Set.Icc 1 (2 * qcap), Eχ.norm CX rad q ≤ a) →
      ∀ (ε : J → ℤ → (ℤ → ShellField d) → ℝ≥0∞) (εbar : ℤ → (ℤ → ShellField d) → ℝ≥0∞),
      (∀ j k, k ∈ I → Measurable (ε j k)) → (∀ k ∈ I, Measurable (εbar k)) →
      (∀ j k, k ∈ I → ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
        ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι (ε j k),
          (∀ i, (E.index i).Admissible 3 0) ∧ ∀ q ∈ Set.Icc 1 (2 * N * qcap), E.norm CX rad q ≤ bl) →
      (∀ k ∈ I, ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
        ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι (εbar k),
          (∀ i, (E.index i).Admissible 3 0) ∧ ∀ q ∈ Set.Icc 1 (2 * N * qcap), E.norm CX rad q ≤ bg) →
      ∀ (Ecap t α β : ℝ), 0 ≤ Ecap → Ecap ≤ Estar → 0 < t * α → 0 < t * β →
      (h : ℝ) ^ (-B) ≤ t * α → (h : ℝ) ^ (-B) ≤ t * β →
      ((I.card : ℝ≥0∞) * ENNReal.ofReal α) * bl ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) →
      ((I.card : ℝ≥0∞) * ENNReal.ofReal β) * bg ≤ ENNReal.ofReal (B * Real.sqrt (p * γ)) →
      let cap := ENNReal.ofReal (Real.exp (Ecap * h))
      let w := fun (l k : ℤ) ↦ if l ≤ k then ENNReal.ofReal (θ ^ (k - l)) else 0
      let Yn := fun j ↦ affineWindowMajorant I (ε j) χ (fun _ ↦ 1) (ENNReal.ofReal Cc) 1
        (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap
      let Yθ := fun j l ↦ affineWindowMajorant I (ε j) χ (w l) (ENNReal.ofReal Cc)
        (ENNReal.ofReal (θ ^ (m - l))) (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap
      let Ybar := affineWindowMajorant I εbar χ (fun _ ↦ 1) (ENNReal.ofReal Cc) 1
        (ENNReal.ofReal β) (ENNReal.ofReal (t * β)) cap
      let Yb := fun ω ↦ ENNReal.ofReal K * (Ybar ω + χ ω)
      let Bound := fun b q ↦ if q ∈ Set.Icc 1 qcap then ENNReal.ofReal b else ⊤
      IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar χ
        (Bound (C * Real.sqrt (p * γ))) ∧
      (∀ j, IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar (Yn j)
        (Bound (C * (1 + (m : ℝ) - c') * Real.sqrt (p * γ)))) ∧
      (∀ j l, l ∈ Set.Icc c' m →
        IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar (Yθ j l)
          (Bound (C * Real.sqrt (p * γ)))) ∧
      IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar Yb
        (Bound (C * h * Real.sqrt (γ * (p + h)))) := by
  obtain ⟨γ₀, hγ₀, hγ₀max, HS⟩ := exists_two_window_scale_majorant_expansion hκ hNs hN4 hN hB
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ p c hr hc h hh hh1 M hΓ V cV T CX δcnt ε₀ rs Ct D aStar hD c' m hcm hspan qcap hqtop I
    J ιχ hιχ χ hmχ Eχ hχd rad a bl bg haq hta hχn ε εbar hmε hmεbar Eband Gband
    Ecap t α β hcap0 hEs htα htβ hτα hτβ hα' hβ' cap w Yn Yθ Ybar Yb Bound
  have hγ : 0 < γ := hr.1
  have hp : (0 : ℝ) ≤ p := by have H := hr.2.2.1; linarith only [H]
  have hI : (I.card : ℝ) = 1 + (m : ℝ) - c' := by
    have H := Int.card_Icc_of_le c' m (by omega)
    exact_mod_cast (show (I.card : ℤ) = 1 + m - c' by dsimp only [I]; rw [H]; ring)
  have hI1 : (1 : ℝ) ≤ I.card := by
    rw [hI]
    have hmc : (c' : ℝ) ≤ m := by exact_mod_cast hcm.le
    linarith only [hmc]
  have hcardh : (I.card : ℝ) ≤ ((Nstar : ℝ) + 1) * h := by
    have H : (m : ℝ) - (c' : ℝ) ≤ (Nstar : ℝ) * h := by exact_mod_cast hspan
    linarith only [hI, H, hh1]
  let D₀ := 3 * N + 96
  have hD₀ : 16 * D₀ ≤ D := by dsimp only [D₀]; omega
  have hnormSmall (j : J) (v : ℝ≥0∞) (wt : ℤ → ℝ≥0∞) (hv : v ≤ 1) :=
    HS c γ p hc hr h hh (outsideSigma_le_completedSigma M V) Eχ I (ε j) CX rad qcap a bl
      hqtop haq hta hχd hχn (Eband j) Ecap (t * α) hcap0 hEs htα hτα
      (ENNReal.ofReal α) hα' (ENNReal.ofReal Cc) v wt hv
  refine ⟨windowAB_certify M hΓ (by omega : 16 * 96 ≤ D) hmχ Eχ hχd ?_, ?_, ?_, ?_⟩
  · intro q hq
    refine (hχn q ⟨hq.1, hq.2.trans (le_mul_of_one_le_left' (by norm_num))⟩).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAC (Real.sqrt_nonneg _))
  · intro j
    obtain ⟨ι, hι, F, hF, hFn⟩ := hnormSmall j 1 (fun _ ↦ 1) le_rfl
    refine windowAB_certify M hΓ hD₀ (windowAB_majorant_measurable I (hmε j) hmχ ..) F hF ?_
    intro q hq
    refine (hFn q hq).trans ?_
    dsimp only [a, bl]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
      windowAB_majorant_bound_real hCc (mul_nonneg hA (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
        (mul_nonneg hL (Real.sqrt_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    rw [← hI]
    have h := mul_le_mul_of_nonneg_right (show A ≤ (I.card : ℝ) * A from
      le_mul_of_one_le_left hA hI1) (Real.sqrt_nonneg (p * γ))
    nlinarith only [mul_le_mul_of_nonneg_left h hCc,
      mul_le_mul_of_nonneg_right hCn (show 0 ≤ (I.card : ℝ) * Real.sqrt (p * γ) by positivity)]
  · intro j l hl
    have hv : ENNReal.ofReal (θ ^ (m - l)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (zpow_le_one₀ hθ0 hθ1.le (sub_nonneg.2 hl.2))
    obtain ⟨ι, hι, F, hF, hFn⟩ := hnormSmall j (ENNReal.ofReal (θ ^ (m - l))) (w l) hv
    refine windowAB_certify M hΓ hD₀ (windowAB_majorant_measurable I (hmε j) hmχ ..) F hF ?_
    intro q hq
    refine (hFn q hq).trans ((mul_le_mul' le_rfl (add_le_add le_rfl
      (mul_le_mul' (mul_le_mul' le_rfl (windowAB_weight_sum hl.1 hθ0 hθ1)) le_rfl))).trans ?_)
    dsimp only [a, bl]
    rw [windowAB_majorant_bound_real hCc (mul_nonneg hA (Real.sqrt_nonneg _))
      (inv_nonneg.2 (sub_nonneg.2 hθ1.le)) (mul_nonneg hL (Real.sqrt_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_right hCθ (Real.sqrt_nonneg (p * γ))]
  · obtain ⟨ι, hι, F, hF, hFn⟩ := HS c γ p hc hr h hh (outsideSigma_le_completedSigma M V)
      Eχ I εbar CX rad qcap a bg hqtop haq hta hχd hχn Gband Ecap (t * β)
      hcap0 hEs htβ hτβ (ENNReal.ofReal β) hβ' (ENNReal.ofReal Cc) 1 (fun _ ↦ 1) le_rfl
    let F' := (F.add Eχ).mulOutside (Z := fun _ ↦ ENNReal.ofReal K) measurable_const
    have hF' : ∀ j, (F'.index j).Admissible D₀ 0 :=
      F.admissible_add Eχ hF (fun j ↦ ⟨(hχd j).1.trans (by omega), (hχd j).2⟩)
    have hmY : AEMeasurable Ybar M.P.toMeasure := windowAB_majorant_measurable I hmεbar hmχ ..
    refine windowAB_certify M hΓ hD₀ (measurable_const.aemeasurable.mul (hmY.add hmχ)) F' hF' ?_
    intro q hq
    have hqχ : q ∈ Set.Icc 1 (2 * qcap) :=
      ⟨hq.1, hq.2.trans (le_mul_of_one_le_left' (by norm_num))⟩
    have hF'n := (F.add Eχ).norm_mulOutside_const_le (outsideSigma_le_completedSigma M V)
      (ENNReal.ofReal K) CX rad q
    rw [F.norm_add Eχ] at hF'n
    refine hF'n.trans ((mul_le_mul' le_rfl (add_le_add (hFn q hq) (hχn q hqχ))).trans ?_)
    dsimp only [a, bg]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
      windowAB_majorant_bound_real hCc (mul_nonneg hA (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
        (mul_nonneg hG (Real.sqrt_nonneg _)),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK]
    apply ENNReal.ofReal_le_ofReal
    have hsq : Real.sqrt (p * γ) ≤ (h : ℝ) * Real.sqrt (γ * (p + h)) := by
      refine (Real.sqrt_le_sqrt ?_).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hh1)
      rw [mul_comm γ]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg h)) hγ.le
    have hcard' := mul_le_mul_of_nonneg_right hcardh (show 0 ≤ G * Real.sqrt (γ * (p + h)) by positivity)
    rw [mul_comm (p + h) γ]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ K * A by positivity),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ K * Cc * A by positivity),
      mul_le_mul_of_nonneg_left hcard' (show 0 ≤ K * Cc by positivity),
      mul_le_mul_of_nonneg_right hCg (show 0 ≤ (h : ℝ) * Real.sqrt (γ * (p + h)) by positivity)]

private theorem windowAB_scaled_sum_norms {n : ℕ} {h p γ α β A L G B : ℝ}
    (hh : 2 ≤ h) (hp : 2 ≤ p) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαSum : (n : ℝ) * α ≤ 1) (hβSum : (n : ℝ) * β ≤ (Real.sqrt h)⁻¹)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hG : 0 ≤ G) (hLB : L ≤ B) (hGB : G ≤ B) :
    ENNReal.ofReal (γ ^ 10) ≤ ENNReal.ofReal (A * Real.sqrt (p * γ)) ∧
    ((n : ℝ≥0∞) * ENNReal.ofReal α) * ENNReal.ofReal (L * Real.sqrt (p * γ)) ≤
      ENNReal.ofReal (B * Real.sqrt (p * γ)) ∧
    ((n : ℝ≥0∞) * ENNReal.ofReal β) * ENNReal.ofReal (G * Real.sqrt ((p + h) * γ)) ≤
      ENNReal.ofReal (B * Real.sqrt (p * γ)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    have hp1 : 1 ≤ p := by linarith only [hp]
    calc
      γ ^ 10 ≤ γ := by
        simpa only [pow_one] using pow_le_pow_of_le_one hγ.le hγ1 (show 1 ≤ 10 by decide)
      _ ≤ Real.sqrt γ := by
        have H := mul_le_of_le_one_right (Real.sqrt_nonneg γ) (Real.sqrt_le_one.2 hγ1)
        rwa [← sq, Real.sq_sqrt hγ.le] at H
      _ ≤ Real.sqrt (p * γ) := Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le hp1)
      _ ≤ _ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hA
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) hα)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_left (by positivity) hαSum).trans
      (mul_le_mul_of_nonneg_right hLB (Real.sqrt_nonneg _))
  · have hh0 : 0 < h := by linarith only [hh]
    have hbg : (Real.sqrt h)⁻¹ * Real.sqrt ((p + h) * γ) ≤ Real.sqrt (p * γ) := by
      rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hh0), ← Real.sqrt_mul (show 0 ≤ h from hh0.le)]
      apply Real.sqrt_le_sqrt
      have Hph : p + h ≤ h * p := by
        nlinarith only [hh, hp, mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hp)]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right Hph hγ.le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) hβ)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (Real.sqrt h)⁻¹ * (G * Real.sqrt ((p + h) * γ)) :=
        mul_le_mul_of_nonneg_right hβSum (mul_nonneg hG (Real.sqrt_nonneg _))
      _ = G * ((Real.sqrt h)⁻¹ * Real.sqrt ((p + h) * γ)) := mul_left_comm ..
      _ ≤ B * Real.sqrt (p * γ) := mul_le_mul hGB hbg (by positivity) (hG.trans hGB)

private theorem windowAB_band_order {N : ℕ} {Q p : ℝ} (hQ : 0 ≤ Q) (hp : 0 ≤ p)
    {q : ℝ≥0∞} (hq : q ∈ Set.Icc 1 (2 * N * ENNReal.ofReal (Q * p))) :
    q ≠ ⊤ ∧ 1 ≤ q.toReal ∧ q.toReal ≤ (2 * (N : ℝ) * Q) * p := by
  have he : (2 : ℝ≥0∞) * N * ENNReal.ofReal (Q * p) = ENNReal.ofReal ((2 * (N : ℝ) * Q) * p) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hq' := hq.2.trans_eq he
  have hqt := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq'
  exact ⟨hqt, by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hqt hq.1,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq').trans_eq (ENNReal.toReal_ofReal (by positivity))⟩

/-- Parts (a) and (b) of the affine window lemma. The parent and child are
instances of the same domain estimate. The order cap (Qp) represents
the fixed range of moments in the statement. -/
theorem exists_two_window_ab (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s s₀ cT Ct θ Q Estar : ℝ}
    (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hs₀s : s₀ ≤ s / 8) (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct)
    (hθ : (3 : ℝ) ^ (-(1 / 2) : ℝ) < θ) (hθ1 : θ < 1) (hQ : 1 ≤ Q)
    (hEs : (2 + (d : ℝ)) * Nstar ≤ Estar) {N : ℕ} (hN : 1 ≤ N)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ C c₀ : ℝ, 0 < C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (z : Vec d) (m c' : ℤ), c' < m → m - c' ≤ (Nstar : ℤ) * h →
            (∃ j : Fin d → ℤ, z = (3 : ℝ) ^ (c' - 2) • fun a ↦ (j a : ℝ)) →
            let Grid := cellIndex d (c' - 2) m
            let x := fun j : Grid ↦ z + (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j.1 a : ℝ))
            ∃ (χ : (ℤ → ShellField d) → ℝ≥0∞)
              (Ynat : Grid → (ℤ → ShellField d) → ℝ≥0∞)
              (Ytheta : Grid → ℤ → (ℤ → ShellField d) → ℝ≥0∞)
              (Ybox : (ℤ → ShellField d) → ℝ≥0∞),
              (∀ (ω : ℤ → ShellField d) (e : Vec d), vecNorm e = 1 →
                ∀ u : H1Function (cube z m),
                IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
                (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
                  fun y ↦ u.toFun y - vecDot e y) →
                let f := fun y ↦ u.toFun y - vecDot e y
                ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedL2On (cube z m) f) ≤ χ ω ∧
                (∀ (j : Grid) (l : ℤ), l ∈ Set.Icc c' m →
                  let U := cube (x j) l ∩ cube z m
                  ∀ (hU : IsBox U l) (hf : MemLp f 2 (volume.restrict U)),
                    ENNReal.ofReal (cubeOscillation U l f +
                      vecNorm (affineSlope U hU.affineDomain (hf.toLp f))) ≤ Ynat j ω ∧
                    ENNReal.ofReal (affineExcessScaled l U f) ≤ Ytheta j l ω) ∧
                (∀ (B : Set (Vec d)) (i : ℤ), IsBox B i → B ⊆ cube z m → c' - 1 ≤ i →
                  ENNReal.ofReal (cubeOscillation B i f) ≤ Ybox ω) ∧
                (∀ (U : Set (Vec d)) (j l : ℤ), IsBox U j → U ⊆ cube z m → c' - 1 ≤ l →
                  ENNReal.ofReal (averagedOscillation z m l f U) ≤ Ybox ω ∧
                  ENNReal.ofReal (averagedOscillation z m l u.toFun U) ≤ 1 + Ybox ω)) ∧
              ∀ (V : Window d), V.scale = c' → (V.rot : Mat d) = 1 →
                ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
                ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 4096 * N ≤ D →
                let Bound := fun b q ↦ if q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p))
                  then ENNReal.ofReal b else ⊤
                IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar χ
                  (Bound (C * Real.sqrt (p * γ))) ∧
                (∀ j, IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar (Ynat j)
                  (Bound (C * (1 + (m : ℝ) - c') * Real.sqrt (p * γ)))) ∧
                (∀ j l, l ∈ Set.Icc c' m →
                  IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar (Ytheta j l)
                    (Bound (C * Real.sqrt (p * γ)))) ∧
                IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D aStar Ybox
                  (Bound (C * h * Real.sqrt (γ * (p + h)))) := by
  classical
  obtain ⟨t, Cc, ht, hCc, HC⟩ := exists_two_window_majorant_readout d hd hs hs4 hθ hθ1
  obtain ⟨At, ct, hAt, hct, HT⟩ := exists_two_window_top d hd hcstar hκ Nstar hs₀ hcT hCt
    (Q := 2 * Q) (by linarith only [hQ])
  obtain ⟨Ae, ce, hAe, hce, HE⟩ := exists_two_window_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  obtain ⟨Ag, cg, hAg, hcg, HG⟩ := exists_two_window_grid_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  let c₀ := min ct (min ce cg)
  have hc₀ : c₀ ∈ Set.Ioc 0 1 :=
    ⟨lt_min hct.1 (lt_min hce.1 hcg.1), (min_le_left _ _).trans hct.2⟩
  let A := max 1 At
  have hA : 1 ≤ A := le_max_left _ _
  let P := 2 * (N : ℝ) * Q
  have hP : 1 ≤ P := by
    dsimp only [P]
    have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith only [mul_le_mul h hQ (by norm_num) (by linarith only [h])]
  let R := max P (1 + 2 * (d : ℝ) * ((Nstar : ℝ) + 2))
  have hR : 0 < R := (zero_lt_one.trans_le hP).trans_le (le_max_left _ _)
  let L := Ae * Real.sqrt P
  let G := Ag * Real.sqrt R
  let B := 3 + A + L + G
  have hL : 0 < L := by dsimp only [L]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hA, hL, hG]
  let K := (3 : ℝ) * Real.sqrt (12 ^ d)
  let Hθ := (1 - θ)⁻¹
  have hK : 0 < K := by dsimp only [K]; positivity
  have hHθ : 0 < Hθ := inv_pos.2 (sub_pos.2 hθ1)
  let Cν := Cc * (2 * A + 2 * L)
  let Cθ := Cc * (2 * A + 2 * Hθ * L)
  let Cg := K * (Cc * (2 * A + 2 * ((Nstar : ℝ) + 1) * G) + A)
  let C := A + Cν + Cθ + Cg
  have hCν : 0 < Cν := by dsimp only [Cν]; positivity
  have hCθ : 0 < Cθ := by dsimp only [Cθ]; positivity
  have hCg : 0 < Cg := by dsimp only [Cg]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨δ, hδ, _, HR⟩ := exists_two_window_moment_room hκ.1 (zero_lt_one.trans_le hA) hR hc₀.1
    (H := max 2 (((Nstar : ℝ) + 1) / t))
  have hCn : Cν ≤ C := by dsimp only [C]; linarith only [hA, hCθ, hCg]
  have hCθC : Cθ ≤ C := by dsimp only [C]; linarith only [hA, hCν, hCg]
  have hCgC : Cg ≤ C := by dsimp only [C]; linarith only [hA, hCν, hCθ]
  have hAC : A ≤ C := by dsimp only [C]; linarith only [hCν, hCθ, hCg]
  obtain ⟨γr, hγr, hγrmax, HS⟩ := windowAB_certify_majorants (d := d) hκ.1 hNs hN4 hN hB
    (zero_le_one.trans hA) hL.le hG.le hCc.le hK.le
    ((Real.rpow_pos_of_pos three_pos _).trans hθ) hθ1 hAC hCn hCθC hCgC
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γt, hγt, HT⟩ := HT c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γe, hγe, HE⟩ := HE c ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨γg, hγg, HG⟩ := HG c ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  let γ₀ := min γt (min γe (min γg (min δ γr)))
  refine ⟨γ₀, ⟨lt_min hγt.1 (lt_min hγe.1 (lt_min hγg.1 (lt_min hδ hγr))),
    (min_le_left _ _).trans hγt.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs z m c' hcm hspan hz Grid x
  have hrt := windowAB_range_mono hr (show γ₀ ≤ γt by dsimp only [γ₀]; exact min_le_left _ _)
  have hre := windowAB_range_mono hr (show γ₀ ≤ γe by dsimp only [γ₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hrg := windowAB_range_mono hr (show γ₀ ≤ γg from
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrd := windowAB_range_mono hr (show γ₀ ≤ δ from
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrr := windowAB_range_mono hr (show γ₀ ≤ γr from
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hγ : 0 < γ := hr.1
  have hγ1 : γ ≤ 1 := hrr.2.1.trans (hγrmax.trans (by norm_num))
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hc1 := hc.2.trans hc₀.2
  obtain ⟨hh1, hhLarge, haSmall, hRoom⟩ := HR hrd hc1
  have hh2 : (2 : ℝ) ≤ h := (le_max_left _ _).trans hhLarge
  obtain ⟨αpos, βpos, hα, hβ⟩ := two_window_threshold_weights (Nstar := Nstar) hh1 ht.1
    ((le_max_right _ _).trans hhLarge)
  let H := (Nstar : ℝ) * h
  let α := (H + 1)⁻¹
  let β := α * (Real.sqrt h)⁻¹
  let I := Finset.Icc c' m
  let ε (j : Grid) (k : ℤ) (ω : ℤ → ShellField d) := ENNReal.ofReal (cubeError M (s / 8) (x j) k m ω)
  let εbar (k : ℤ) (ω : ℤ → ShellField d) := ⨆ j : Grid, ε j k ω
  let Ecap := (2 + (d : ℝ)) * Nstar
  let cap := ENNReal.ofReal (Real.exp (Ecap * h))
  obtain ⟨χ, hχfin, hTop, Hχ⟩ := HT hrt M hM hrot z m c' hcm hspan hz
  let w (l k : ℤ) := if l ≤ k then ENNReal.ofReal (θ ^ (k - l)) else 0
  let Yn (j : Grid) := affineWindowMajorant I (ε j) χ (fun _ ↦ 1) (ENNReal.ofReal Cc) 1
    (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap
  let Yθ (j : Grid) (l : ℤ) := affineWindowMajorant I (ε j) χ (w l) (ENNReal.ofReal Cc)
    (ENNReal.ofReal (θ ^ (m - l))) (ENNReal.ofReal α) (ENNReal.ofReal (t * α)) cap
  let Ybar := affineWindowMajorant I εbar χ (fun _ ↦ 1) (ENNReal.ofReal Cc) 1
    (ENNReal.ofReal β) (ENNReal.ofReal (t * β)) cap
  let Yb := fun ω ↦ ENNReal.ofReal K * (Ybar ω + χ ω)
  have hθ0 : 0 < θ := (Real.rpow_pos_of_pos three_pos _).trans hθ
  have hspanR : (m : ℝ) - (c' : ℝ) ≤ H := by
    dsimp only [H]
    exact_mod_cast hspan
  refine ⟨χ, Yn, Yθ, Yb, ?_, ?_⟩
  · as_aux_lemma =>
    intro ω e he u hu hbc f
    have Htop := hTop ω e he u hu hbc
    have hf : MemLp f 2 (volume.restrict (cube z m)) := by
      let hD := (isBox_cube z m).isDomain
      have : IsFiniteMeasure (volumeMeasureOn (cube z m)) :=
        hD.isBoundedDomain.isFiniteMeasure_restrict_volume
      exact u.memL2.sub ((H1Function.affineOnIsSobolevRegularDomain hD.isSobolevRegularDomain e).memL2.ae_eq
        (.of_forall fun y ↦ H1Function.affineOnIsSobolevRegularDomain_apply _ _ y))
    have hx (j : Grid) : x j ∈ cube z m := two_window_grid_centre_mem_iff.2 j.2
    have hcap_eq : ENNReal.ofReal (Real.exp ((2 + (d : ℝ)) * H)) = cap := by
      dsimp only [cap, Ecap, H]
      rw [mul_assoc]
    have Hloc (j : Grid) (l : ℤ) (hl : l ∈ Set.Icc c' m) (hU : IsBox (cube (x j) l ∩ cube z m) l)
        (hf' : MemLp f 2 (volume.restrict (cube (x j) l ∩ cube z m))) :=
      HC M z (x j) m c' H (hx j) hcm hspanR χ ω (hχfin ω) e he u hu hbc Htop l hl hU hf' α αpos
    have Hlocal (j : Grid) (l : ℤ) (hl : l ∈ Set.Icc c' m) (hU : IsBox (cube (x j) l ∩ cube z m) l)
        (hf' : MemLp f 2 (volume.restrict (cube (x j) l ∩ cube z m))) :
        ENNReal.ofReal (cubeOscillation (cube (x j) l ∩ cube z m) l f +
          vecNorm (affineSlope (cube (x j) l ∩ cube z m) hU.affineDomain (hf'.toLp f))) ≤ Yn j ω ∧
        ENNReal.ofReal (affineExcessScaled l (cube (x j) l ∩ cube z m) f) ≤ Yθ j l ω := by
      simpa only [hcap_eq] using Hloc j l hl hU hf'
    refine ⟨Htop, (fun j l hl hU hf' ↦ Hlocal j l hl hU hf'), ?_⟩
    have hYn (j : Grid) : Yn j ω ≤ Ybar ω := by
      unfold Yn Ybar
      rw [affineWindowMajorant_rescale I (ε j) χ _ _ _ _ αpos,
        affineWindowMajorant_rescale I εbar χ _ _ _ _ βpos]
      exact affineWindowMajorant_mono_errors I χ _ _ _ _ _ _ ω
        (fun k _ ↦ le_iSup (fun j ↦ ε j k ω) j)
    have hgrid (j : Fin d → ℤ) (hj : z + (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j a : ℝ)) ∈ cube z m)
        (l : ℤ) (hl : l ∈ Set.Icc c' m) :
        ENNReal.ofReal (cubeOscillation
          (cube (z + (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j a : ℝ))) l ∩ cube z m) l f) ≤ Ybar ω := by
      let j' : Grid := ⟨j, two_window_grid_centre_mem_iff.1 hj⟩
      have hbox : IsBox (cube (x j') l ∩ cube z m) l := by
        simpa only [min_eq_left hl.2] using isBox_cube_inter (hx j') l
      have hf' := hf.mono_measure (Measure.restrict_mono
        (Set.inter_subset_right : cube (x j') l ∩ cube z m ⊆ cube z m) le_rfl)
      have hloc := (Hlocal j' l hl hbox hf').1
      exact ((ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (vecNorm_nonneg _))).trans hloc).trans (hYn j')
    have Hr := two_window_box_readout hcm hf Htop hgrid e he
    have heq : (fun y ↦ f y + vecDot e y) = u.toFun := funext fun _ ↦ sub_add_cancel _ _
    simpa only [heq] using Hr
  as_aux_lemma =>
    intro V hc' hRV cV T hroot CX δcnt ε₀ D aStar hD Bound
    obtain ⟨hχm, ιχ, hιχ, Eχ, hχd, -, hχn⟩ := Hχ V hc' hRV cV T hroot CX δcnt ε₀ 96 0 le_rfl
    let : Countable ιχ := hιχ
    -- All four witnesses are independent of this choice of root.
    have hγeq := hM.1
    subst γ
    let γ := M.gamma
    let rad := radiusProfile Ct p γ rs
    let qcap := ENNReal.ofReal (Q * p)
    let a := ENNReal.ofReal (A * Real.sqrt (p * γ))
    let bl := ENNReal.ofReal (L * Real.sqrt (p * γ))
    let bg := ENNReal.ofReal (G * Real.sqrt ((p + h) * γ))
    have haq : a ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal haSmall
    have hχn' (q : ℝ≥0∞) (hq : q ∈ Set.Icc 1 (2 * qcap)) : Eχ.norm CX rad q ≤ a := by
      have hq' : q ∈ Set.Icc 1 (ENNReal.ofReal ((2 * Q) * p)) := by
        rw [show (2 * Q) * p = 2 * (Q * p) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact hq
      have H := hχn q
      dsimp only at H
      rw [ite_eq_left hq'] at H
      exact H.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.sqrt_nonneg _)))
    have hI : (I.card : ℝ) = 1 + (m : ℝ) - c' := by
      have H := Int.card_Icc_of_le c' m (by omega)
      exact_mod_cast (show (I.card : ℤ) = 1 + m - c' by dsimp only [I]; rw [H]; ring)
    have hcard : (I.card : ℝ) ≤ H + 1 := by linarith only [hI, hspanR]
    have hB3 : 3 ≤ B := by dsimp only [B]; linarith only [hA, hL, hG]
    have hτ (u : ℝ) (hu : (h : ℝ) ^ (-3 : ℝ) ≤ t * u) : (h : ℝ) ^ (-B) ≤ t * u :=
      (Real.rpow_le_rpow_of_exponent_le hh1 (neg_le_neg hB3)).trans hu
    have hαSum : (I.card : ℝ) * α ≤ 1 := by
      dsimp only [α]
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hcard
    have hβSum : (I.card : ℝ) * β ≤ (Real.sqrt (h : ℝ))⁻¹ := by
      dsimp only [β]
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hαSum (by positivity)).trans_eq (one_mul _)
    obtain ⟨hta, hα', hβ'⟩ := windowAB_scaled_sum_norms hh2 hp hγ hγ1 αpos.le βpos.le hαSum hβSum
      hA hL.le hG.le (show L ≤ B by dsimp only [B]; linarith only [hA, hG])
      (show G ≤ B by dsimp only [B]; linarith only [hA, hL])
    let ErrorBand := Set.Icc (1 : ℝ≥0∞) (2 * N * qcap)
    have order (q : ℝ≥0∞) (hq : q ∈ ErrorBand) : q ≠ ⊤ ∧ 1 ≤ q.toReal ∧ q.toReal ≤ P * p :=
      windowAB_band_order (zero_le_one.trans hQ) hp0 hq
    have hn (i : ℤ) (hi : i ∈ I) : V.scale ≤ i ∧ i ≤ m := by
      rw [hc']
      exact Finset.mem_Icc.1 hi
    have hspanV : m ≤ V.scale + (Nstar : ℤ) * h := by omega
    have hRange (q : ℝ≥0∞) (hq : q ∈ ErrorBand) :
        q.toReal ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)) ∧
          let r := max q.toReal (1 + (d : ℝ) * ((m : ℝ) - (V.scale - 2 : ℤ)) * Real.log 3)
          r ≤ c₀ / (γ * (h : ℝ) ^ 2) ∧ max p r ≤ R * (p + h) := by
      obtain ⟨_, hq1, hqP⟩ := order q hq
      rw [hc']
      exact windowAB_error_band hp0 hh1 hN hQ (le_max_left _ _) (le_max_right _ _) hRoom
        hcm.le hspan hq1 (hqP.trans_eq (by dsimp only [P]; ring))
    have hcut (a' : ℝ) (ha' : c₀ ≤ a') : c₀ / (γ * (h : ℝ) ^ 2) ≤ a' / (γ * (h : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right ha' (by positivity)
    have Eband (j : Grid) (k : ℤ) (hk : k ∈ I) :
        ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι (ε j k),
            (∀ a, (E.index a).Admissible 3 0) ∧ ∀ q ∈ ErrorBand, E.norm CX rad q ≤ bl := by
      have hlat : ∃ j' : Fin d → ℤ, x j = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (j' a : ℝ) := by
        obtain ⟨j₀, hj₀⟩ := hz
        refine ⟨j₀ + j.1, ?_⟩
        ext a
        simp only [x, hc', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, mul_add]
        rw [show z a = (3 : ℝ) ^ (c' - 2) * (j₀ a : ℝ) from congrFun hj₀ a]
      have hkSpan : k ≤ V.scale + (Nstar : ℤ) * h + 10 := by
        have := (hn k hk).2
        omega
      obtain ⟨ι, hι, E, hEd, hEn⟩ := HE hre M hM hrot V hRV cV T hroot (x j) k m
        hlat (hn k hk).1 hkSpan (hn k hk).2
        (s / 8) ⟨hs₀s, by linarith only [hs4]⟩ CX δcnt ε₀
      refine ⟨ι, hι, E, fun j ↦ (hEd j).1, fun q hq ↦ ?_⟩
      obtain ⟨hqt, hq1, hqP⟩ := order q hq
      have h := hEn q.toReal ⟨hq1, (hRange q hq).1.2.trans (hcut _ ((min_le_right _ _).trans (min_le_left _ _)))⟩
      rw [ENNReal.ofReal_toReal hqt] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmp : max p q.toReal ≤ P * p := max_le (le_mul_of_one_le_left hp0 hP) hqP
      have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmp hγ.le)
      rw [mul_assoc, Real.sqrt_mul (zero_le_one.trans hP)] at hsqrt
      exact (mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans hAe)).trans_eq (by dsimp only [L]; ring)
    have Gband (k : ℤ) (hk : k ∈ I) :
        ∃ (ι : Type) (hι : Countable ι), let : Countable ι := hι
          ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι (εbar k),
            (∀ a, (E.index a).Admissible 3 0) ∧ ∀ q ∈ ErrorBand, E.norm CX rad q ≤ bg := by
      obtain ⟨E, hE, hEn⟩ := HG hrg M hM hrot V hRV cV T hroot z k m (hn k hk).1 (hn k hk).2
        hspanV (by rwa [hc']) (s / 8) ⟨hs₀s, by linarith only [hs4]⟩ CX δcnt ε₀
      let F : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs (Fin 4) (εbar k) :=
        ⟨E.coeff, E.measurable_coeff, E.index, by
          have hYeq : (fun ω ↦ ⨆ j : cellIndex d (V.scale - 2) m, ENNReal.ofReal
              (cubeError M (s / 8) (z + (3 : ℝ) ^ (V.scale - 2) • (fun a ↦ (j.1 a : ℝ))) k m ω)) =
              εbar k := by dsimp only [εbar, ε, x, Grid]; rw [hc']
          exact hYeq ▸ E.dominates⟩
      refine ⟨Fin 4, inferInstance, F, hE, fun q hq ↦ ?_⟩
      change E.norm CX rad q ≤ _
      obtain ⟨hqt, hq1, _⟩ := order q hq
      obtain ⟨_, hmax, hmax'⟩ := hRange q hq
      have h := hEn q.toReal hq1 (hmax.trans (hcut _ ((min_le_right _ _).trans (min_le_right _ _))))
      rw [ENNReal.ofReal_toReal hqt] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax' hγ.le)
      rw [mul_assoc R, Real.sqrt_mul hR.le] at hsqrt
      exact (mul_le_mul_of_nonneg_left hsqrt hAg.le).trans_eq (by dsimp only [G]; ring)
    have hmχ : AEMeasurable χ M.P.toMeasure := hχm
    have hmε (j : Grid) (k : ℤ) (hk : k ∈ I) : Measurable (ε j k) :=
      (two_window_cubeError_measurable M (by positivity : 0 < s / 8) (x j) k m (hn k hk).2).ennreal_ofReal
    have hmεbar (k : ℤ) (hk : k ∈ I) : Measurable (εbar k) :=
      Measurable.iSup fun j ↦ hmε j k hk
    have hκ0 : 0 < κ := by linarith only [hκ.1]
    have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))
    have hcap0 : 0 ≤ Ecap := by dsimp only [Ecap]; positivity
    have hΓ : M.gamma = γ := rfl
    exact HS hrr hc1 h hh hh1 M hΓ V cV T CX δcnt ε₀ rs Ct D aStar hD c' m hcm hspan qcap
      ENNReal.ofReal_ne_top hmχ Eχ hχd haq hta hχn' ε εbar hmε hmεbar Eband Gband Ecap t α β
      hcap0 hEs (mul_pos ht.1 αpos) (mul_pos ht.1 βpos) (hτ α hα) (hτ β hβ) hα' hβ'

end AnomalousScaling.TwoLevel
