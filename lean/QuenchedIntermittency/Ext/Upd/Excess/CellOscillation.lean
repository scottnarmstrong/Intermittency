module

public import AnomalousScaling.Exports.LagrangianP2QTail
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Weighted.Affine.OneStep
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Weighted.Base.CutoffError
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # Excess iteration for the enclosing cube in Lemma 10.7

All scales below the top have full concentric cubes. Use the zero-forcing
case of the one-step estimate on those cubes, then the ABK26 iteration lemma
on the windows truncated by the top domain.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.GoodEvents Algsuperdiff.Section4.Provider.Regularity
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem cellOscillation_truncatedWindow_eq_cube (z : Vec d) (m j : ℤ)
    (hj : cube z j ⊆ cube 0 m) :
    stepThreeWindow z m j = cube z j := by
  change truncatedWindow z m j = _
  rw [truncatedWindow]
  have he : (fun y : Vec d ↦ z + y) '' openCubeSet (originCube d j) = cube z j := rfl
  rw [he, ← cube_zero_eq, Set.inter_eq_left.mpr hj]

private theorem adjustedError_ae_le_stepOneEpsJ (M : ABKModel d) (δ : ℝ) (j m : ℤ)
    (hjm : j ≤ m) (z : Vec d) :
    ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
      ω ∈ stepThreeGoodEvent M δ j z →
      ENNReal.ofReal (homogErrorS (1 / 32) 1 z j
          (fun x ↦ coeffField M.nu m ω.val x - rootCutoffShift M.nu 1 z j m ω.val)
          (sigmaBar M j)) ≤ stepOneEpsJ M j z δ ω := by
  let s : {s : ℝ // 0 < s} := ⟨stepOneSEighth, stepOneSEighth_pos⟩
  have he := (measurePreserving_translateCutoffSample M z).quasiMeasurePreserving.ae
    (fluxCorrectedError_ae_eq_representative M m j s)
  filter_upwards [he] with ω hω hgood
  have hshift : rootCutoffShift M.nu 1 z j m ω.val =
      volumeAverageMat (cube z j) (fun x ↦ cutoffSum m ω.val x - cutoffSum j ω.val x) := by
    rw [rootCutoffShift, ite_eq_left hjm, compare_rotCube_one]
    congr 1
    funext x
    simp only [coeffField, cutoffSum, dite_eq_left ω.property, Cutoff.coefficientCutoff_apply]
    abel
  rw [hshift, homogErrorS_cutoff_sub_average_eq, stepOneEpsJ]
  rw [stepThreeGoodEvent] at hgood
  rw [Set.indicator_of_mem hgood]
  have hs : (s : ℝ) = 1 / 32 := stepOneSEighth_eq
  rw [← hs, hω]
  exact le_fluxCorrectedErrorObservableSup M j s _ hjm

/-- The good-scale contraction and iteration give the cell oscillation with
the same count and coefficient used in the probability estimates. -/
theorem ae_oneCell_oscillation (d : ℕ) [NeZero d] :
    ∃ (C K δ : ℝ), 0 < C ∧ 0 < K ∧ δ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      ∀ cstar : ℝ, 0 < cstar → ∃ γ₀ : ℝ, 0 < γ₀ ∧
        ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
          ∀ (n m : ℤ), n + 4 ≤ m → ∀ z : Vec d, z ∈ cube 0 m → cube z (m - 1) ⊆ cube 0 m →
            ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure,
              let a := coeffField M.nu m ω.val
              let B := (stepThreeBadSet M δ (n + 2) m z ω).card + 1
              ∀ u : H1Function (cube (0 : Vec d) m), IsDivFormWeakSolutionOn a (cube 0 m) u 0 →
                ∀ R : ℝ, 0 ≤ R →
                  (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m), |u.toFun x| ≤ (3 : ℝ) ^ m * R) →
                cubeOscillation (cube z (n + 2)) (n + 2) u.toFun ≤
                  Real.exp (C * (B : ℝ) + C * ∑ j ∈ Finset.Icc (n + 2) (m - 1),
                    K * (stepOneEpsJ M j z δ ω).toReal) * R := by
  classical
  obtain ⟨k, hk, η, hη, _, K, hK, hstep⟩ := exists_excessDecay_onestep d
  obtain ⟨C, hC, hiter⟩ := Algsuperdiff.Frozen.Section4.iteration_lemma d (NeZero.ne d)
  obtain ⟨D, hD, hcap⟩ := ae_stepOneEpsJ_le d
  have hk₂ : 2 ≤ k := by omega
  let δ : ℝ := min (1 / 2) ((η / (D * stepOneSEighth)) ^ 2)
  have ht : 0 < η / (D * stepOneSEighth) := div_pos hη (mul_pos hD stepOneSEighth_pos)
  have hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (sq_pos_of_pos ht), min_le_left _ _⟩
  have hcapη : D * stepOneEp δ ≤ η := by
    have hs := Real.sqrt_le_sqrt (min_le_right (1 / 2 : ℝ) ((η / (D * stepOneSEighth)) ^ 2))
    rw [Real.sqrt_sq ht.le] at hs
    rw [stepOneEp, ← mul_assoc, ← le_div_iff₀' (mul_pos hD stepOneSEighth_pos)]
    exact hs
  refine ⟨2 * C * ((k : ℝ) + 1), K, δ, by positivity, zero_lt_one.trans_le hK, hδ, ?_⟩
  intro cstar hcstar
  let A := stepOneSEighth ^ (3 / 2 : ℝ) * cstar ^ 2 * stepOneEp δ
  have hA : 0 < A := mul_pos
    (mul_pos (Real.rpow_pos_of_pos stepOneSEighth_pos _) (sq_pos_of_pos hcstar))
    (stepOneEp_mem_Ioc hδ).1
  let g := min (1 / 256) (min (D⁻¹ * cstar ^ 10) ((A / 64) ^ (4 / 3 : ℝ)))
  refine ⟨g, lt_min (by norm_num) (lt_min (by positivity) (by positivity)), ?_⟩
  intro M hM hγ n m hnm z hz hcube
  let U := stepThreeWindow z m
  have hsub (j : ℤ) : U j ⊆ cube (0 : Vec d) m := by
    rw [cube_zero_eq]
    exact truncatedWindow_subset_domain z m j
  have hU (j : ℤ) (hj : j ≤ m - 1) : U j = cube z j :=
    cellOscillation_truncatedWindow_eq_cube z m j ((TwoLevel.chainA_cube_subset z hj).trans hcube)
  have hz' : z ∈ openCubeSet (originCube d m) := cube_zero_eq m ▸ hz
  have hs := hγ.trans (min_le_left _ _)
  obtain ⟨hreg, hAγ⟩ := le_min_iff.mp (hγ.trans (min_le_right _ _))
  have hlog := gamma_log_sq_le_of_le_threshold M.shellPrefix.gamma_pos
    (M.shellPrefix.gamma_le_quarter.trans (by norm_num)) hA hAγ
  have hcapj (j : ℤ) := hcap M (hM ▸ hreg) hs δ hδ (hM ▸ hlog) j z
  have herrj (j : ℤ) (hj : j ≤ m) := adjustedError_ae_le_stepOneEpsJ M δ j m hj z
  filter_upwards [ae_all_iff.2 hcapj, ae_all_iff.2
    (fun j : ℤ ↦ ae_all_iff.2 (fun hj : j ≤ m ↦ herrj j hj))]
    with ω hωcap hωerr
  intro a B u hu R hR hb
  let u' := Algsuperdiff.Section5.Support.castH1 (cube_zero_eq (d := d) m) u
  have huv : u'.toFun = u.toFun :=
    funext (Algsuperdiff.Section5.Support.castH1_toFun _ _)
  obtain ⟨cm, gm, hmin⟩ := exists_stepThreeWindow_affineMinimizerFamily hz' u'
  have hmin' : ∀ j : ℤ, j ≤ m → IsAffineMinimizer (U j) u.toFun (cm j) (gm j) := by
    intro j hj
    have hh := hmin j hj
    rwa [huv] at hh
  let bad := insert m (stepThreeBadSet M δ (n + 2) m z ω)
  have hmt : m ∉ stepThreeBadSet M δ (n + 2) m z ω := fun h ↦
    by have := (Finset.mem_Icc.mp (stepThreeBadSet_subset M δ (n + 2) m z ω h)).2; omega
  have hbadcard : bad.card = B := Finset.card_insert_of_notMem hmt
  have hbad : bad ⊆ Finset.Icc (n + 2) m :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      stepThreeBadSet_subset_Icc M δ (n + 2) m z ω⟩
  let e (j : ℤ) : ℝ := if j = m then 0 else K * (stepOneEpsJ M j z δ ω).toReal
  have he (j : ℤ) : 0 ≤ e j := by dsimp [e]; split_ifs <;> positivity
  have hLp (j : ℤ) : MemScalarL2 (U j) u.toFun :=
    u.memL2.mono_measure (Measure.restrict_mono (hsub j) le_rfl)
  have hstep' (j : ℤ) (hj₀ : n + 2 ≤ j) (hj₁ : j ≤ m) (hjbad : j ∉ bad) :
      affineExcess (U (j - (k : ℤ))) u.toFun ≤
        stepFiveTheta ^ k * affineExcess (U j) u.toFun +
          e j * slopeMagnitude (gm j) + (0 : ℤ → ℝ) j := by
    have hne : j ≠ m := fun hj ↦ hjbad (hj ▸ Finset.mem_insert_self _ _)
    have hj : j ≤ m - 1 := by omega
    have hgood : ω ∈ stepThreeGoodEvent M δ j z := by
      by_contra hb'
      exact hjbad (Finset.mem_insert_of_mem
        ((mem_stepThreeBadSet_iff M δ (n + 2) m z ω j).mpr ⟨⟨hj₀, hj⟩, hb'⟩))
    let H := rootCutoffShift M.nu 1 z j m ω.val
    let V := rotCube (1 : Mat d) z j
    have hV : V = U j := (compare_rotCube_one z j).trans (hU j hj).symm
    have hVU : V ⊆ cube 0 m := hV ▸ hsub j
    have ho : IsOpen V := (rotCube_isDomain (one_mem _) z j).1
    let v := u.restrict ho hVU
    have hv : v.toFun = u.toFun := rfl
    have hmv : IsAffineMinimizer V v.toFun (cm j) (gm j) := by
      rw [hv, hV]
      exact hmin' j hj₁
    let E := homogErrorS (1 / 32) 1 z j (fun x ↦ a x - H) (sigmaBar M j)
    have hEnn : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
    have hcapped := (hωcap j).trans (ENNReal.ofReal_le_ofReal hcapη)
    have hE : E ≤ η := (ENNReal.ofReal_le_ofReal_iff hη.le).1
      ((hωerr j hj₁ hgood).trans hcapped)
    have hEreal : E ≤ (stepOneEpsJ M j z δ ω).toReal := by
      have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcapped
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
      rw [ENNReal.ofReal_toReal hfinite]
      exact hωerr j hj₁ hgood
    have ht := hstep 1 (one_mem _) z j a
      (coeffField_isUniformlyElliptic M.nu_pos m ω.val (rotCube_isDomain (one_mem _) z j).2.1)
      H (rootCutoffShift_isSkew M.nu 1 z j m ω.val) (sigmaBar M) (Annealed.sigmaBar M j).2
      hE 0 (MemLp.zero ..) v (isDivFormWeakSolutionOn_restrict ho hVU hu)
      (cm j) (gm j) hmv
    have hf : sizeDelta (sigmaBar M) j V (0 : Vec d → Vec d) = 0 := by
      have hzero : holderHalfSeminorm V (0 : Vec d → Vec d) = 0 := by
        apply le_antisymm _ bot_le
        refine iInf_le_of_le 0 (iInf_le_of_le Filter.EventuallyEq.rfl ?_)
        simp [holderHalfSup, Homogenization.Book.Ch02.vecNorm]
      rw [sizeDelta, hzero, mul_zero]
    rw [hv, hf, add_zero, ← ENNReal.ofReal_mul (zero_lt_one.trans_le hK).le,
      compare_rotCube_one z (j - (k : ℤ)), ← hU _ (by omega : j - (k : ℤ) ≤ m - 1),
      show rotCube (1 : Mat d) z j = U j from hV,
      show -((k : ℝ) / 4) = -(1 / 4 : ℝ) * (k : ℝ) by ring, ← stepFiveTheta_pow] at ht
    have hterm : 0 ≤ K * (E * slopeMagnitude (gm j)) :=
      mul_nonneg (zero_lt_one.trans_le hK).le (mul_nonneg hEnn (slopeMagnitude_nonneg _))
    have hbase : 0 ≤ stepFiveTheta ^ k * affineExcess (U j) u.toFun :=
      mul_nonneg (pow_nonneg stepFiveTheta_mem.1.le _) (affineExcess_nonneg ..)
    change ENNReal.ofReal _ ≤ ENNReal.ofReal _ + ENNReal.ofReal (K * (E * slopeMagnitude (gm j))) at ht
    rw [← ENNReal.ofReal_add hbase hterm] at ht
    have ht' := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hbase hterm)).1 ht
    simp only [e, ite_eq_right hne, Pi.zero_apply, add_zero]
    refine ht'.trans (add_le_add le_rfl ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEreal
      (zero_lt_one.trans_le hK).le) (slopeMagnitude_nonneg _)
  obtain ⟨hm, hn, hd⟩ := iterationWindowFamily_stepThreeWindow z m hz'
  have hit := (hiter k stepFiveTheta stepFiveTheta_mem (stepFiveTheta_pow_mem hk₂)
    (n + 2) m (by omega) U hm hn hd u.toFun (hLp m) bad hbad e 0
    (fun j _ _ ↦ he j) (fun _ _ _ ↦ le_rfl) cm gm hmin' hstep').1
  have hsume : ∑ j ∈ Finset.Icc (n + 2) m, e j =
      ∑ j ∈ Finset.Icc (n + 2) (m - 1), K * (stepOneEpsJ M j z δ ω).toReal := by
    have hI : Finset.Icc (n + 2) m = insert m (Finset.Icc (n + 2) (m - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnm' : m ∉ Finset.Icc (n + 2) (m - 1) := by simp
    rw [hI, Finset.sum_insert hnm']
    simp only [e, ite_eq_left, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ite_eq_right ?_
    have := (Finset.mem_Icc.1 hj).2
    omega
  have hUpos : 0 < volume (U m) := volume_truncatedWindow_pos m hz'
  have hUfin : volume (U m) ≠ ∞ := (volume_truncatedWindow_lt_top z m m).ne
  let : IsFiniteMeasure (volume.restrict (U m)) := isFiniteMeasure_restrict.2 hUfin
  have hLp1 : IntegrableOn u.toFun (U m) volume :=
    (hLp m).integrable (by norm_num)
  have htop : normalizedL2On (U m) (fun x ↦ u.toFun x - volumeAverage (U m) u.toFun) ≤
      (3 : ℝ) ^ m * R := by
    refine (normalizedL2On_sub_average_le_sub_const hUpos hUfin hLp1 (hLp m).integrable_sq 0).trans ?_
    simp only [sub_zero]
    exact normalizedL2On_le_of_ae_abs_le hUpos hUfin (by positivity) (hLp m)
      (ae_restrict_of_ae_restrict_of_subset (hsub m) hb)
  have htop' := mul_le_mul_of_nonneg_left htop (zpow_nonneg three_pos.le (-m))
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul] at htop'
  rw [cubeOscillation, ← hU _ (by omega)]
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, hbadcard, hsume] at hit
  refine hit.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) htop'
    (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg ..))
    (Real.exp_nonneg _))
  have hB : 1 ≤ (B : ℝ) := by
    dsimp only [B]
    push_cast
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hS : 0 ≤ ∑ j ∈ Finset.Icc (n + 2) (m - 1), K * (stepOneEpsJ M j z δ ω).toReal :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  apply add_le_add
  · calc
      _ ≤ C * ((k : ℝ) + 1) * (2 * B) := by
        exact mul_le_mul_of_nonneg_left (by linarith only [hB]) (by positivity)
      _ = _ := by ring
  · apply mul_le_mul_of_nonneg_right _ hS
    nlinarith only [hC, mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) k)]

end QuenchedIntermittency
