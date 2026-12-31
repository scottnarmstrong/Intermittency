module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Weighted.Defs.ShellSums
public import ScalarMultifractal.One.Diff.Core.RungSum
public import ScalarMultifractal.One.Diff.Core.StepConstants
public import ScalarMultifractal.One.Diff.Limit.RampWeight
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Limit.RampRung
import ScalarMultifractal.One.Diff.Limit.RampRungs
import ScalarMultifractal.One.Diff.Limit.RampStep
import ScalarMultifractal.One.Diff.Limit.RampSum
import ScalarMultifractal.One.Diff.Moments.Annulus

/-! # One step of the ramp (Section 14.2, Step 7)

Source: `sections/14b-one.tex:541-554`. The moment of index `n + 1` is bounded by those of the indices `n - j`, with
the constants of the ladder at the rung `j`, and by the contribution of the event that all the rungs are bad. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open ScalarMultifractal.Levels.Parent ScalarMultifractal.One.Diff.Moments ScalarMultifractal.One.Diff.Core
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The moment of index `n` on `G_top`. -/
@[expose] noncomputable def rampMoment [NeZero d] (M : ABKModel d) (γ c₂ lam : ℝ) (G : BlockGrid) (d₁ n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
    ∫⁻ x, rampWeight (ENNReal.ofReal (Real.exp lam - 1)) G.buf G.top d₁ n x ∂viscousMeasure M ω none ∂completedLaw M

/-- The constants of the rung `j`. -/
@[expose] noncomputable def rampRate (C c γ c₂ lam : ℝ) (m N Q j : ℕ) : ℝ :=
  (if j = 0 then C * (3 : ℝ) ^ (γ * N) * Real.exp (-(m / 10)) * ladderSize c₂ m ^ 30 *
      Real.exp (c₂ * shellThreshold c₂ m ^ 2)
    else C * ladderSize c₂ m ^ 12 * Real.exp (-(c * m * j))) * Real.exp lam ^ j * (3 : ℝ) ^ (Q * (1 + j))

/-- The trace is carried by the unit cube. -/
theorem ae_mem_unit [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) :
    ∀ᵐ x ∂viscousMeasure M ω none, x ∈ cube 0 0 := by
  refine (measure_compl (measurableSet_cube _ _) (measure_ne_top _ _)).trans ?_
  rw [viscousMeasure_univ, tsub_self]

private theorem measurableSet_goodRung' [NeZero d] (M : ABKModel d) (γ : ℝ) (d₁ : ℕ) (x : Vec d) (Ke Kh : ℝ) (i : ℤ) :
    MeasurableSet[completedSigma M] (goodRung M γ d₁ x Ke Kh i) :=
  ladderSigma_le M d₁ x i _ (measurableSet_goodRung M γ x Ke Kh i)

private theorem measurableSet_bad [NeZero d] (M : ABKModel d) (γ : ℝ) (d₁ : ℕ) (x : Vec d) (Ke Kh : ℝ) (l : ℤ) (J : ℕ) :
    MeasurableSet[completedSigma M] {ω | ∀ m < J, ω ∉ goodRung M γ d₁ x Ke Kh (rung l d₁ m)} := by
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  simp only [Set.ofPred_forall]
  exact .iInter fun m ↦ .iInter fun _ ↦ (measurableSet_goodRung' M γ d₁ x Ke Kh _).compl

/-- The moments of the ramp for given bounds of the rungs. -/
private theorem rampMoment_succ_le [NeZero d] (M : ABKModel d) {γ c₂ lam Ke Kh : ℝ} {G : BlockGrid} {d₁ n J : ℕ}
    (hbig : d₁ + 9 ≤ G.M * G.H)
    (hrung : ∀ j ≤ J, rung (G.top n) d₁ j ≤ topScale d₁ (d₁ + 4) G.r) {κ' : ℕ → ℝ≥0∞} {κl : ℝ≥0∞}
    (hκ : ∀ j < J, ∀ z : Fin d → ℤ, ‖latticePt (d := d) (G.top n - 2) z‖ ≤ 1 / 4 →
      ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M ∩
          firstGood M γ d₁ (latticePt (G.top n - 2) z) (G.top n) Ke Kh j).indicator 1 ω *
          ∑ I ∈ cubeCells z (G.top n - 2) (G.top n - 2 - (G.M * G.H : ℕ)) (by lia),
            viscousMeasure M ω none I * rampMark G.buf G.top d₁ n I ∂completedLaw M ≤
        κ' j * ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M).indicator 1 ω *
          viscousMeasure M ω none (exreplAnnulus (latticePt (G.top n - 2) z) (rung (G.top n) d₁ j)) ∂completedLaw M)
    (hκl : ∀ z : Fin d → ℤ, ‖latticePt (d := d) (G.top n - 2) z‖ ≤ 1 / 4 →
      ∫⁻ ω, (topEvent γ c₂ d₁ (d₁ + 4) G.r G.M ∩ {ω | ∀ m < J,
          ω ∉ goodRung M γ d₁ (latticePt (G.top n - 2) z) Ke Kh (rung (G.top n) d₁ m)}).indicator 1 ω *
          viscousMeasure M ω none (cube 0 0) ∂completedLaw M ≤ κl) :
    rampMoment M γ c₂ lam G d₁ (n + 1) ≤ rampMoment M γ c₂ lam G d₁ n + ENNReal.ofReal (Real.exp lam - 1) *
      (∑ j ∈ Finset.range J, κ' j * (1 + ENNReal.ofReal (Real.exp lam - 1)) ^ j *
          ENNReal.ofReal ((3 : ℝ) ^ (d * (d₁ + 4) * (1 + j))) * rampMoment M γ c₂ lam G d₁ (n - j) +
        (finite_cellIndex d (G.top n - 2) 0).toFinset.card *
          ((1 + ENNReal.ofReal (Real.exp lam - 1)) ^ n * κl)) := by
  have htop3 := ((eq_topScale_iff (d₁ := d₁) (C₀ := d₁ + 4) (r := G.r) (by lia) _).1 rfl).2.1
  have hLr (j : ℕ) : G.top n - 2 ≤ rung (G.top n) d₁ j := by
    have : (0 : ℤ) ≤ (d₁ + 4) * j := by positivity
    rw [rung]; lia
  have hl (m : ℕ) : G.top (m + 1) = G.top m - (G.M * G.H : ℕ) := by
    rw [BlockGrid.top, BlockGrid.top]; push_cast; ring
  have hanti : Antitone G.top := antitone_nat_of_succ_le fun m ↦ by rw [hl]; lia
  have hL3 := (hLr 0).trans ((hrung 0 (Nat.zero_le _)).trans htop3)
  have hEm := ladderSigma_le M d₁ 0 _ _ (measurableSet_topEvent M γ c₂ (d₁ + 4) G.r G.M 0 (d₁ := d₁) le_rfl)
  have hnorm (z : Fin d → ℤ) (hz : rampSup (ENNReal.ofReal (Real.exp lam - 1)) G.buf G.top d₁ n (G.top n - 2) z ≠ 0) :
      ‖latticePt (d := d) (G.top n - 2) z‖ ≤ 1 / 4 :=
    norm_le_of_rampSup_ne_zero hz hL3 (by rw [hl]; have := G.top_le n; lia)
  have hmass (z : Fin d → ℤ) (hz : ‖latticePt (d := d) (G.top n - 2) z‖ ≤ 1 / 4) :
      cube (latticePt (d := d) (G.top n - 2) z) (G.top n - 2) ⊆ cube 0 0 :=
    (TwoLevel.chainA_cube_subset _ (by lia)).trans (cube_rung_subset hz hL3)
  refine lintegral_ramp_step_le (P := completedLaw M) (τ := fun ω ↦ viscousMeasure M ω none)
    (T := fun k ω ↦ ∫⁻ x, rampWeight (ENNReal.ofReal (Real.exp lam - 1)) G.buf G.top d₁ k x ∂viscousMeasure M ω none)
    (w := rampWeight (ENNReal.ofReal (Real.exp lam - 1)) G.buf G.top d₁) ENNReal.ofReal_ne_top
    (fun z _ ↦ rampSup_le_pow n _ z) (by finiteness)
    (V := fun z ω ↦ ∑ I ∈ cubeCells z (G.top n - 2) (G.top n - 2 - (G.M * G.H : ℕ)) (by lia),
      viscousMeasure M ω none I * rampMark G.buf G.top d₁ n I) (fun z _ hz ↦ ?_)
    (fun ω ↦ lintegral_rampWeight_succ_le (viscousMeasure_absolutelyContinuous M ω) (ae_mem_unit M ω)
      ENNReal.ofReal_ne_top hanti n (by lia) (G.M * G.H))
    (A := fun j z ↦ firstGood M γ d₁ (latticePt (G.top n - 2) z) (G.top n) Ke Kh j)
    (B := fun z ↦ {ω | ∀ m < J, ω ∉ goodRung M γ d₁ (latticePt (G.top n - 2) z) Ke Kh (rung (G.top n) d₁ m)})
    hEm (fun j _ z _ ↦ ?_) (fun z _ ↦ measurableSet_bad M γ d₁ _ Ke Kh _ J) (fun z _ ω _ ↦ ?_)
    (S := fun j z ↦ exreplAnnulus (latticePt (G.top n - 2) z) (rung (G.top n) d₁ j))
    (p := fun j ↦ (1 + ENNReal.ofReal (Real.exp lam - 1)) ^ j)
    (Q := fun j ↦ ENNReal.ofReal ((3 : ℝ) ^ (d * (d₁ + 4) * (1 + j)))) (κ := κ')
    (fun j _ ↦ by finiteness) (fun j _ ↦ ENNReal.ofReal_ne_top) (fun j hj z _ hz ↦ hκ j hj z (hnorm z hz))
    (fun z _ hz ↦ ?_) (fun j hj z _ ω ↦ ?_) (fun j _ ω ↦ sum_lintegral_rampWeight_le _ _ rfl)
  · refine Finset.measurable_fun_sum (m := completedSigma M) _ fun I hI ↦ ?_
    obtain ⟨y, rfl, hy⟩ := Cells.mem_cubeCells_iff_subset.1 hI
    exact (measurable_viscousMeasure M (measurableSet_cube _ _) (hy.trans (hmass z (hnorm z hz)))).mul_const _
  · exact @MeasurableSet.inter _ (completedSigma M) _ _ (measurableSet_goodRung' M γ d₁ _ Ke Kh _)
      (measurableSet_bad M γ d₁ _ Ke Kh _ j)
  · classical
    by_cases h : ∃ j, j < J ∧ ω ∈ goodRung M γ d₁ (latticePt (G.top n - 2) z) Ke Kh (rung (G.top n) d₁ j)
    · obtain ⟨h1, h2⟩ := Nat.find_spec h
      exact .inl ⟨Nat.find h, h1, h2, fun m hm hm' ↦ Nat.find_min h hm ⟨hm.trans h1, hm'⟩⟩
    · push Not at h
      exact .inr h
  · exact (lintegral_mono fun ω ↦ mul_le_mul_right ((sum_mark_le_measure M ω _ _ _ _ _ _ z).trans
      (measure_mono (hmass z (hnorm z hz)))) _).trans (hκl z (hnorm z hz))
  · by_cases hz : rampSup (ENNReal.ofReal (Real.exp lam - 1)) G.buf G.top d₁ n (G.top n - 2) z = 0
    · rw [hz, zero_mul]; exact zero_le
    · exact rampSup_mul_measure_le hl (by lia) rfl ENNReal.ofReal_ne_top
        ((exreplAnnulus_subset _ _).trans (cube_rung_subset (hnorm z hz) ((hrung j hj.le).trans htop3)))

/-- **One step of the ramp.** -/
theorem exists_ramp_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ d₁ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ c₂ : ℝ, 0 < c₂ → ∃ C c G₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → ∀ C₂ : ℝ, 0 ≤ C₂ →
    ∫⁻ ω, viscousMeasure M ω none (cube 0 0) ^ 2 ∂completedLaw M ≤ ENNReal.ofReal C₂ → ∀ lam : ℝ, 0 ≤ lam →
    ∀ G : BlockGrid, 5 ≤ G.H → 10 * G.s₁ ≤ G.M → G.M < 10 * G.s₁ + 10 → d₁ + 9 ≤ G.s₁ → G₀ ≤ c * G.M →
    ∀ n J : ℕ, rung (G.top n) d₁ J = topScale d₁ (d₁ + 4) G.r →
    molecularRatio M.nu γ cstar (G.top n - 2 - (G.M * G.H : ℕ) - (2 * d * (G.M * G.H) : ℕ) + 2) ≤
      (blockLength κ γ : ℝ)⁻¹ →
    sigmaBar M (G.top n - 2 - (G.M * G.H : ℕ) + 2) ≤
      4 * (3 : ℝ) ^ (-(γ * (G.M * G.H : ℕ))) * sigmaBar M (G.top n - 2 + 2) →
    rampMoment M γ c₂ lam G d₁ (n + 1) ≤ rampMoment M γ c₂ lam G d₁ n + ENNReal.ofReal (Real.exp lam - 1) *
      (∑ j ∈ Finset.range J, ENNReal.ofReal (rampRate C c γ c₂ lam G.M (G.M * G.H) (d * (d₁ + 4)) j) *
          rampMoment M γ c₂ lam G d₁ (n - j) +
        ENNReal.ofReal ((3 : ℝ) ^ (d * (G.r + n * G.M * G.H + 2)) *
          (Real.exp lam ^ n * (Real.exp (-(c * G.M * J / 2)) * Real.sqrt C₂)))) := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ramp_rung_zero d hd hcstar hκ
  obtain ⟨γ₂, hγ₂, H₂⟩ := exists_ramp_rung_pos d hd hcstar.1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun d₁ hd₁ hd₁' γ hγ hle c₂ hc₂ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨Cz, hCz, H₁⟩ := H₁ d₁ (le_trans (by unfold separationDepth; lia) hd₁) hd₁' γ hγ hle.1 c₂ hc₂
  obtain ⟨Cl, c, G₀, hCl, hc, H₂⟩ := H₂ d₁ hd₁ c₂ hc₂
  refine ⟨max Cz Cl, c, G₀, lt_max_of_lt_left hCz, hc,
    fun M hM hrot C₂ hC₂ h2m lam hlam G hH hs hs' hbig hG n J hJ hmol hσ ↦ ?_⟩
  have hrung (j : ℕ) (hj : j ≤ J) : rung (G.top n) d₁ j ≤ topScale d₁ (d₁ + 4) G.r := by
    rw [← hJ, rung, rung]
    have : ((d₁ : ℤ) + 4) * j ≤ (d₁ + 4) * J := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
    lia
  have hrung0 : G.top n + d₁ ≤ topScale d₁ (d₁ + 4) G.r := by
    have := hrung 0 (Nat.zero_le _); rw [rung] at this; push_cast at this; lia
  have hMH : G.s₁ * 5 ≤ G.M * G.H := Nat.mul_le_mul (by lia) hH
  have hS0 := (ladderSize_pos c₂ G.M).le
  have hC0 := hCz.le.trans (le_max_left Cz Cl)
  have ha1 := one_add_exp_sub hlam
  let κ' (j : ℕ) : ℝ := if j = 0 then max Cz Cl * (3 : ℝ) ^ (γ * (G.M * G.H : ℕ)) * Real.exp (-(G.M / 10)) *
      ladderSize c₂ G.M ^ 30 * Real.exp (c₂ * shellThreshold c₂ G.M ^ 2)
    else max Cz Cl * ladderSize c₂ G.M ^ 12 * Real.exp (-(c * G.M * j))
  have hκ0 (j) : 0 ≤ κ' j := by simp only [κ']; split_ifs <;> positivity
  refine (rampMoment_succ_le M (Ke := (G.M : ℝ) ^ 2) (Kh := shellThreshold c₂ G.M) (J := J) (by lia) hrung
    (κ' := fun j ↦ ENNReal.ofReal (κ' j)) (κl := ENNReal.ofReal (Real.exp (-(c * G.M * J / 2)) * Real.sqrt C₂))
    (fun j hj z hz ↦ ?_) fun z hz ↦ ?_).trans
      (add_le_add_right (mul_le_mul_right (add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_) _) _)
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hA0 : firstGood M γ d₁ (latticePt (G.top n - 2) z) (G.top n) ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M) 0 =
          goodRung M γ d₁ (latticePt (G.top n - 2) z) ((G.M : ℝ) ^ 2) (shellThreshold c₂ G.M)
            (rung (G.top n) d₁ 0) := by
        ext ω; simp [firstGood]
      rw [hA0]
      refine (H₁ M hM hrot G hH hs hs' hbig n _ (G.M * G.H) rfl rfl hrung0 hmol hσ _ (sq_nonneg _) z hz).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      simp only [κ', ite_true]
      have := le_max_left Cz Cl
      change Cz * _ * _ * ladderSize c₂ G.M ^ 30 * _ ≤ _
      gcongr
    · refine (lintegral_mono fun ω ↦ mul_le_mul_right ((sum_mark_le_measure M ω _ _ _ _ _ _ z).trans
        (measure_mono (TwoLevel.chainA_cube_subset _ ?_))) _).trans
          ((H₂ γ M hM hrot hle.2 G (G.top n) _ hG hz j (hrung j hj.le)).1.trans
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
      · have : (0 : ℤ) ≤ (d₁ + 4) * j := by positivity
        rw [rung]; lia
      · simp only [κ', ite_eq_right hj0.ne']
        have := le_max_right Cz Cl
        gcongr
  · refine ((H₂ γ M hM hrot hle.2 G (G.top n) _ hG hz J (hrung J le_rfl)).2 hJ).trans ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hC₂ (by norm_num)]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow h2m (by norm_num)) _
  · refine mul_le_mul_left (le_of_eq ?_) _
    rw [ha1, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (hκ0 j),
      ← ENNReal.ofReal_mul (mul_nonneg (hκ0 j) (by positivity))]
    rfl
  · rw [← Set.ncard_eq_toFinset_card _ (finite_cellIndex d _ 0),
      TwoLevel.ncard_cellIndex_eq_pow (by have := G.top_le n; lia), ha1,
      show (0 - (G.top n - 2)).toNat = G.r + n * G.M * G.H + 2 by
        rw [BlockGrid.top, show (0 - (-(G.r : ℤ) - n * G.M * G.H - 2)) = ((G.r + n * G.M * G.H + 2 : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast],
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    exact le_rfl

end ScalarMultifractal.One.Diff.Limit
