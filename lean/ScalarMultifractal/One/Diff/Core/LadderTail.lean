module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import ScalarMultifractal.One.Diff.Core.Ladder
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Count.ShellColumns
import AnomalousScaling.Prelim.Count.ShellTails
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Maximal.Geometry
import ScalarMultifractal.One.Blocks.Independence
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Diff.Core.CubeTail
import ScalarMultifractal.One.Diff.Core.ShellSizes
import ScalarMultifractal.One.Diff.Core.Witness
import ScalarMultifractal.One.Diff.Moments.Independent

/-! # The ladder (Section 14.2, Step 4(d))

Source: `sections/14b-one.tex:453-467`, (e.dif4.ladder). If the rungs `0, …, j - 1` are bad and
`H̃_j ≤ K_h`, then an event occurs which is independent of `𝒢_j` and has probability at most `e^{-Gj}`.
The rate `G` is any number between a constant and `c min {K_e^{1/2}, K_h²}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField QuenchedIntermittency.Moments
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The tail of the error of a rung. -/
private theorem exists_ladderError_tail (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ c γ₀ : ℝ, 0 < c ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → γ ≤ γ₀ → ∀ (z : Vec d) (i : ℤ) (K : ℝ), (exjN d + 1 : ℝ) ≤ K →
        M.P.toMeasure {ω | K < ladderError M z i ω} ≤
          ENNReal.ofReal (2 * (exjN d + 1) * Real.exp (-(c * Real.sqrt K))) := by
  obtain ⟨c, γ₀, hc, hγ₀, H⟩ := exists_matching_tail d (s := 1 / 32) (v₀ := 1) hcstar (by norm_num)
    (by norm_num) one_pos le_rfl
  set N : ℝ := exjN d + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; simp
  refine ⟨c / Real.sqrt N, min γ₀ 1, by positivity, by positivity, fun γ M hM hR hγ z i K hK ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let e (k : Fin (exjN d + 1)) (ω : ℤ → ShellField d) : ℝ :=
    homogErrorS (1 / 32) 1 (exreplCentre z i (exjIdx k)) (i - 2) (coeffField M.nu (i - 2) ω)
      (sigmaBar M (i - 2))
  have hsub : {ω | K < ladderError M z i ω} ⊆ ⋃ k, {ω | K / N < e k ω} := by
    intro ω hω
    by_contra! hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
    refine hω.not_ge (Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩)
    calc _ ≤ ∑ _k : Fin (exjN d + 1), (K / N) ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (homogErrorS_nonneg (by norm_num) ..) (hcon k) 2
      _ = K ^ 2 / N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← hN]; field_simp
      _ ≤ K ^ 2 := div_le_self (sq_nonneg _) hN1
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ ↦ H γ M hM hR (hγ.trans (min_le_left _ _)) _ (i - 2) (K / N)
    ((one_le_div (by linarith)).2 hK)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : c / Real.sqrt N * Real.sqrt K ≤ c / γ * Real.sqrt (K / N) := by
    rw [Real.sqrt_div (by linarith), div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_div_self hc.le hγ0 (hγ.trans (min_le_right _ _))) (by positivity)
  push_cast
  rw [← hN]
  calc _ = 2 * N * Real.exp (-(c / γ * Real.sqrt (K / N))) := by ring
    _ ≤ _ := by gcongr

/-- The witness count at the level `j / 2`, for sites without a gap. -/
private theorem measure_half_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (j : ℕ) {pos : ℕ → ℤ} (hpos : Function.Injective pos)
    (𝓢 : ℤ → MeasurableSpace Ω) (h𝓢 : ∀ i, 𝓢 i ≤ mΩ) (hind : iIndep 𝓢 μ) (B : ℕ → ℤ → Set Ω)
    (hB : ∀ k ∈ Finset.range j, ∀ i, MeasurableSet[𝓢 i] (B k i)) {C G : ℝ} (hC : 1 ≤ C) (hG2 : 2 ≤ G)
    (hG : Real.log (4 * C) ≤ G)
    (hp : ∀ k ∈ Finset.range j, ∀ i,
      μ (B k i) ≤ ENNReal.ofReal (C * Real.exp (-(16 * G * (1 + |pos k - i| : ℤ)))))
    [∀ ω, DecidablePred fun k ↦ ∃ i, ω ∈ B k i] :
    μ {ω | (j / 2 : ℝ) ≤ ((Finset.range j).filter fun k ↦ ∃ i, ω ∈ B k i).card} ≤
      ENNReal.ofReal (Real.exp (-((G + 1) * j))) := by
  refine (measure_card_witness_le μ (Finset.range j) hpos.injOn 𝓢 h𝓢 one_pos (fun c ↦ ?_) B hB hC
    (θ := 4 * G) (by linarith) ?_ hp _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · exact hind.precomp (g := fun n : ℤ ↦ n * (1 : ℕ) + c) fun x y hxy ↦ by simpa using hxy
  · have h4 : 0 < 4 * C := by linarith
    calc _ ≤ 4 * C * Real.exp (-Real.log (4 * C)) := by
          gcongr
          push_cast
          linarith
      _ = 1 := by rw [Real.exp_neg, Real.exp_log h4, mul_inv_cancel₀ h4.ne']
  · rw [Finset.card_range]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem rung_sub (l : ℤ) (d₁ : ℕ) (j m : ℤ) : rung l d₁ j - rung l d₁ m = (d₁ + 4) * (j - m) := by
  unfold rung; ring

/-- Lower rungs are at least `d₁ + 4` scales below. -/
theorem rung_add_le (l : ℤ) (d₁ : ℕ) {j m : ℤ} (h : m < j) : rung l d₁ m + d₁ + 4 ≤ rung l d₁ j := by
  have := rung_sub l d₁ j m
  nlinarith

/-- The shells of one rung are independent of those of the others. -/
private theorem iIndep_rung {γ cstar : ℝ} [NeZero d] (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (z : Vec d) (l : ℤ) {d₁ : ℕ} (hd₁ : separationDepth d ≤ d₁) :
    @iIndep _ _ (fun n : ℤ ↦ sigmaLE M (rung l d₁ n - 2) (exreplAnnulus z (rung l d₁ n)))
      (completedSigma M) (completedLaw M) := by
  have hs1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have h270 := (le_three_pow_separationDepth d).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd₁)
  have hlt (i j : ℤ) (hij : i < j) (x : Vec d) (hx : x ∈ exreplAnnulus z (rung l d₁ i)) (y : Vec d)
      (hy : y ∈ exreplAnnulus z (rung l d₁ j)) :
      Real.sqrt d * (3 : ℝ) ^ (rung l d₁ i - 2) ≤ vecNorm (x - y) := by
    refine le_trans ?_ (IntermittentField.exmax_norm_le_vecNorm _)
    have h1 := norm_sub_le_norm_sub_add_norm_sub y x z
    rw [norm_sub_rev y x] at h1
    have h2 : (3 : ℝ) ^ (rung l d₁ i + d₁ + 4) ≤ (3 : ℝ) ^ rung l d₁ j :=
      zpow_le_zpow_right₀ (by norm_num) (rung_add_le l d₁ hij)
    have h4 : (0 : ℝ) < (3 : ℝ) ^ rung l d₁ i := by positivity
    have h5 := hx.2
    have h6 := hy.1
    rw [zpow_add₀ three_ne_zero, zpow_add₀ three_ne_zero, zpow_natCast] at h2
    rw [zpow_sub₀ three_ne_zero]
    norm_num at h2 ⊢
    have h7 : (3 : ℝ) ^ rung l d₁ i * (270 * Real.sqrt d) ≤ (3 : ℝ) ^ rung l d₁ i * 3 ^ d₁ := by gcongr
    nlinarith
  have h := One.Blocks.iIndep_sigmaLE M hM (fun n : ℤ ↦ rung l d₁ n - 2)
    (fun n : ℤ ↦ exreplAnnulus z (rung l d₁ n)) (fun n ↦ (isOpen_exreplAnnulus z _).measurableSet)
    fun i j hij x hx y hy ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [min_eq_left (by have := rung_add_le l d₁ h; lia)]
        exact hlt _ _ h x hx y hy
      · rw [min_eq_right (by have := rung_add_le l d₁ h; lia)]
        exact (hlt _ _ h y hy x hx).trans_eq (norm_sub_rev (WithLp.toLp 2 y) (WithLp.toLp 2 x))
  exact (iIndep_iff _ _).2 ((iIndep_iff _ _).1 h)

/-- `𝒢_j` is independent of the shells of scale at most `i_j - d₁` near the lower rungs. -/
theorem indep_ladderSigma [NeZero d] (M : ABKModel d) (hrange : PointRangeDependence M) (z : Vec d) (l : ℤ)
    {d₁ : ℕ} (hd₁ : separationDepth d ≤ d₁) (j : ℤ) :
    @Indep _ (ladderSigma M d₁ z (rung l d₁ j))
      (sigmaLE M (rung l d₁ j - d₁) (cube z (rung l d₁ (j - 1) + 2))) (completedSigma M) (completedLaw M) := by
  refine indep_exterior M hrange _ (measurableSet_cube _ _) (measurableSet_cube _ _) fun x hx y hy ↦ ?_
  refine le_trans ?_ (IntermittentField.exmax_norm_le_vecNorm _)
  have h270 := (le_three_pow_separationDepth d).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hd₁)
  have h1 := norm_sub_le_norm_sub_add_norm_sub y x z
  rw [norm_sub_rev y x] at h1
  have h2 := mem_cube_iff_norm_sub_lt.1 hx
  have h3 : (3 : ℝ) ^ rung l d₁ j / 2 ≤ ‖y - z‖ := not_lt.1 fun h ↦ hy (mem_cube_iff_norm_sub_lt.2 h)
  have h4 : (3 : ℝ) ^ (rung l d₁ (j - 1) + 2) ≤ (3 : ℝ) ^ (rung l d₁ j - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by have := rung_add_le l d₁ (sub_one_lt j); lia)
  have h5 : Real.sqrt d * (3 : ℝ) ^ (rung l d₁ j - d₁) ≤ (3 : ℝ) ^ rung l d₁ j / 270 := by
    rw [zpow_sub₀ three_ne_zero, zpow_natCast, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have h6 : (0 : ℝ) < (3 : ℝ) ^ rung l d₁ j := by positivity
    nlinarith
  rw [zpow_sub₀ three_ne_zero] at h4
  norm_num at h4
  have h6 : (0 : ℝ) < (3 : ℝ) ^ rung l d₁ j := by positivity
  linarith

/-- **The ladder** (e.dif4.ladder). -/
theorem exists_ladder_event (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, separationDepth d ≤ d₁ → ∃ c G₀ : ℝ, 0 < c ∧ 0 < G₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (z : Vec d) (l : ℤ) (j : ℕ), rung l d₁ j ≤ d₁ → ∀ Ke Kh G : ℝ, 0 ≤ Kh → G₀ ≤ G →
      G ≤ c * Real.sqrt Ke → G ≤ c * Kh ^ 2 →
      ∃ D : Set (ℤ → ShellField d),
        MeasurableSet[sigmaLE M (rung l d₁ j - d₁) (cube z (rung l d₁ (j - 1) + 2))] D ∧
        completedLaw M D ≤ ENNReal.ofReal (Real.exp (-(G * j))) ∧
        ∀ ω, ladderShell γ d₁ z (rung l d₁ j) ω ≤ Kh →
          (∀ m < j, ω ∉ goodRung M γ d₁ z Ke Kh (rung l d₁ m)) → ω ∈ D := by
  classical
  obtain ⟨c, γ₀, hc, hγ₀, HE⟩ := exists_ladderError_tail d hcstar
  refine ⟨min γ₀ (1 / 4), by positivity, fun d₁ hd₁ ↦ ?_⟩
  set N : ℝ := exjN d + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; simp
  set C : ℝ := (3 : ℝ) ^ (d * (d₁ + 2)) with hC
  have hC1 : 1 ≤ C := one_le_pow₀ (by norm_num)
  set c' : ℝ := min (c / 16) (1 / 1024) with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨c', max 2 (max (max (Real.log (4 * (2 * N))) (Real.log (4 * C))) (c' * Real.sqrt N)), hc'0,
    by positivity, fun γ M hM hrot hγ z l j hj Ke Kh G hKh hG hGe hGh ↦ ?_⟩
  simp only [max_le_iff] at hG
  obtain ⟨hG2, ⟨hG3, hG4⟩, hG5⟩ := hG
  have hKe : N ≤ Ke := by
    have h1 : Real.sqrt N ≤ Real.sqrt Ke := le_of_mul_le_mul_left (hG5.trans hGe) hc'0
    by_contra! h
    exact h1.not_gt (Real.sqrt_lt_sqrt_iff_of_pos (by linarith) |>.2 h)
  have hKh4 : 1024 * G ≤ Kh ^ 2 := by
    have := hGh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    linarith
  have hKh8 : 8 ≤ Kh := by nlinarith
  -- the events of the errors and of the shells
  let BE (m : ℕ) (n : ℤ) : Set (ℤ → ShellField d) := {ω | n = m ∧ Ke < ladderError M z (rung l d₁ m) ω}
  let a (m : ℕ) : ℤ := rung l d₁ m - d₁
  let BS (m : ℕ) (k : ℤ) : Set (ℤ → ShellField d) := {ω | k ∈ Finset.Ioc (a m) (a j) ∧
    ENNReal.ofReal (Kh / 8 * (1 + (k - a m : ℤ))) < countZeta γ ∅ ω z (rung l d₁ m + 2) k}
  have hpath (n : ℤ) : pathCentre ∅ n z = z := by simp [pathCentre]
  let DE : Set (ℤ → ShellField d) :=
    {ω | (j / 2 : ℝ) ≤ ((Finset.range j).filter fun m ↦ ∃ n, ω ∈ BE m n).card}
  let DS : Set (ℤ → ShellField d) :=
    {ω | (j / 2 : ℝ) ≤ ((Finset.range j).filter fun m ↦ ∃ k, ω ∈ BS m k).card}
  have hPE : completedLaw M DE ≤ ENNReal.ofReal (Real.exp (-((G + 1) * j))) := by
    refine measure_half_le (completedLaw M) j (pos := fun m ↦ (m : ℤ)) Nat.cast_injective _
      (fun n ↦ sigmaLE_le_completedSigma M _ _) (iIndep_rung M hM z l hd₁) BE (fun m _ n ↦ ?_)
      (C := 2 * N) (by linarith) hG2 hG3 fun m _ n ↦ ?_
    · by_cases hn : n = m
      · subst hn
        have h1 := measurable_ladderError M z (le_refl (rung l d₁ m - 2))
        let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (rung l d₁ m - 2) (exreplAnnulus z (rung l d₁ m))
        exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const h1)
      · have h0 : BE m n = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hn hω.1
        rw [h0]; exact @MeasurableSet.empty _ (_)
    · by_cases hn : n = m
      · refine (measure_mono fun ω hω ↦ hω.2).trans ((HE γ M hM hrot (hγ.trans (min_le_left _ _)) z
          (rung l d₁ m) Ke hKe).trans (ENNReal.ofReal_le_ofReal ?_))
        rw [hn, sub_self, abs_zero]
        have h2 := hGe.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by linarith)
        push_cast
        linarith
      · have h0 : BE m n = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hn hω.1
        rw [h0, measure_empty]; exact zero_le
  have hPS : completedLaw M DS ≤ ENNReal.ofReal (Real.exp (-((G + 1) * j))) := by
    refine measure_half_le M.P.toMeasure j (pos := a) (fun m n hmn ↦ ?_)
      (fun k ↦ MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      (fun k ↦ (measurable_pi_apply k).comap_le) M.shellPrefix.independent BS (fun m _ k ↦ ?_)
      hC1 hG2 hG4 fun m _ k ↦ ?_
    · have h1 := rung_sub l d₁ m n
      have h2 : ((d₁ : ℤ) + 4) * (m - n) = 0 := by rw [← h1]; simp only [a] at hmn; lia
      rcases mul_eq_zero.1 h2 with h | h <;> lia
    · let : MeasurableSpace (ℤ → ShellField d) :=
        MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance
      exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
        ((measurable_countShell_iSup γ k _).comp (comap_measurable fun ω : ℤ → ShellField d ↦ ω k)))
    · by_cases hk : k ∈ Finset.Ioc (a m) (a j)
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, k - a m = n + 1 :=
          ⟨(k - a m - 1).toNat, by have := (Finset.mem_Ioc.1 hk).1; lia⟩
        have h1 : 1 ≤ Kh / 8 * (1 + (k - a m : ℤ)) := by
          rw [hn]; push_cast
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have htail := pre_count_zeta_tail M ∅ z (rung l d₁ m + 2) k _ h1
        rw [hM.1] at htail
        refine (measure_mono fun ω hω ↦ hω.2).trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
        refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
        · rw [hC, ← pow_mul]
          refine pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left d ?_)
          simp only [a] at hn; lia
        · rw [abs_sub_comm, abs_of_nonneg (by lia), hn]
          push_cast
          have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h3 : 16 * G * (1 + (n + 1)) ≤ Kh ^ 2 / 64 * (1 + (n + 1)) := by gcongr; linarith
          have h4 : Kh ^ 2 / 64 * (1 + (n + 1)) * 1 ≤ Kh ^ 2 / 64 * (1 + (n + 1)) * (1 + (n + 1)) := by
            gcongr; linarith
          linarith
      · have h0 : BS m k = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hk hω.1
        rw [h0, measure_empty]; exact zero_le
  have hle (m : ℕ) (hm : m < j) : rung l d₁ m + d₁ + 4 ≤ rung l d₁ j ∧ rung l d₁ m ≤ rung l d₁ (j - 1) := by
    refine ⟨rung_add_le l d₁ (by exact_mod_cast hm), ?_⟩
    have := rung_sub l d₁ (j - 1) m
    have h1 : (0 : ℤ) ≤ j - 1 - m := by lia
    nlinarith
  refine ⟨DE ∪ DS, ?_, ?_, fun ω hω hbad ↦ ?_⟩
  · let 𝓢 := sigmaLE M (rung l d₁ j - d₁) (cube z (rung l d₁ (j - 1) + 2))
    refine @MeasurableSet.union _ 𝓢 _ _ ?_ ?_
    · refine measurable_card_filter (m := 𝓢) _ (E := fun m ↦ {ω | ∃ n, ω ∈ BE m n}) (fun m hm ↦ ?_)
        (.of_discrete (s := {k : ℕ | (j / 2 : ℝ) ≤ k}))
      obtain ⟨h1, h2⟩ := hle m (Finset.mem_range.1 hm)
      have h3 := (measurable_ladderError M z (show rung l d₁ m - 2 ≤ rung l d₁ j - d₁ by lia)).mono
        (Weighted.wtSigmaLE_mono M le_rfl ((exreplAnnulus_subset z _).trans
          (TwoLevel.chainA_cube_subset z (show _ ≤ rung l d₁ (j - 1) + 2 by lia)))) le_rfl
      have h4 : {ω | ∃ n, ω ∈ BE m n} = {ω | Ke < ladderError M z (rung l d₁ m) ω} := by
        ext ω; simp [BE]
      rw [h4]
      let : MeasurableSpace (ℤ → ShellField d) := 𝓢
      exact measurableSet_lt measurable_const h3
    · refine measurable_card_filter (m := 𝓢) _ (E := fun m ↦ {ω | ∃ n, ω ∈ BS m n}) (fun m hm ↦ ?_)
        (.of_discrete (s := {k : ℕ | (j / 2 : ℝ) ≤ k}))
      obtain ⟨h1, h2⟩ := hle m (Finset.mem_range.1 hm)
      have h4 : {ω | ∃ n, ω ∈ BS m n} = ⋃ n, BS m n := by ext ω; simp
      rw [h4]
      refine @MeasurableSet.iUnion _ _ 𝓢 _ _ fun k ↦ ?_
      by_cases hk : k ≤ a j
      · have h3 := measurable_countZeta_sigmaLE M γ ∅ z (k := rung l d₁ m + 2) hk
          (U := cube z (rung l d₁ (j - 1) + 2)) (by
            rw [hpath]; exact TwoLevel.chainA_cube_subset z (by lia))
        let : MeasurableSpace (ℤ → ShellField d) := 𝓢
        exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const h3)
      · have h0 : BS m k = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hk (Finset.mem_Ioc.1 hω.1).2
        rw [h0]; exact @MeasurableSet.empty _ 𝓢
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using @prob_le_one _ (completedSigma M) (completedLaw M) _ (DE ∪ DS)
    refine (measure_union_le (μ := completedLaw M) DE DS).trans
      ((add_le_add hPE hPS).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-((G + 1) * j)) = Real.exp (-(G * j)) * Real.exp (-j) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(j : ℝ)) ≤ 1 / 2 := by
      have h3 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (j : ℝ)])
    rw [h1]
    nlinarith [Real.exp_pos (-(G * j))]
  · have hcov : Finset.range j ⊆ ((Finset.range j).filter fun m ↦ ∃ n, ω ∈ BE m n) ∪
        ((Finset.range j).filter fun m ↦ ∃ k, ω ∈ BS m k) := by
      intro m hm
      obtain ⟨h1, h2⟩ := hle m (Finset.mem_range.1 hm)
      have hb := hbad m (Finset.mem_range.1 hm)
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases lt_or_ge Ke (ladderError M z (rung l d₁ m) ω) with h | h
      · exact .inl ⟨hm, m, rfl, h⟩
      · right
        have h3 : Kh < ladderShell γ d₁ z (rung l d₁ m) ω := not_le.1 fun h4 ↦ hb ⟨h, h4⟩
        obtain ⟨k, hk, hlt⟩ := exists_large_shell (hγ.trans (min_le_right _ _)) hKh
          (TwoLevel.chainA_cube_subset z (show rung l d₁ m + 2 ≤ rung l d₁ j + 2 by lia))
          (cube_isDomain z _).2.1 (by lia) (by lia) h3 hω
        exact ⟨hm, k, hk, by simpa only [countZeta, hpath] using hlt⟩
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    by_contra! hcon
    have h2 : _ < (j / 2 : ℝ) := not_le.1 fun h ↦ hcon (Or.inl (show ω ∈ DE from h))
    have h3 : _ < (j / 2 : ℝ) := not_le.1 fun h ↦ hcon (Or.inr (show ω ∈ DS from h))
    have h4 : (j : ℝ) ≤ ((Finset.range j).filter fun m ↦ ∃ n, ω ∈ BE m n).card +
      ((Finset.range j).filter fun m ↦ ∃ k, ω ∈ BS m k).card := by exact_mod_cast h1
    linarith

end ScalarMultifractal.One.Diff.Core
