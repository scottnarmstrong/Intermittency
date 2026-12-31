module

public import AZCondensed.Homogenization.Inputs.CutoffObservables
import AZCondensed.Homogenization.Inputs.AtomMoments
public import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import AZCondensed.Homogenization.Inputs.CutoffAtomLaw
import AZCondensed.Prelim.Cubes.Maximum
import Algsuperdiff.Section3.Observable.CutoffHomogenizationError
import Algsuperdiff.Section4.Provider.BoundsEaL.MinkowskiLp
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The homogenization error below the observation scale -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Observable
open Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal

namespace AZCondensed

variable {d : ℕ}

private theorem small_cutoff_weight {J q D γ : ℝ} (hJ : 64 ≤ J) (hq : 0 < q)
    (hqD : 32 * D ≤ q) (hγ : 0 ≤ γ) (m L : ℤ) (n : ℕ) :
    (3 : ℝ) ^ (-((n : ℝ) / 8)) * (3 : ℝ) ^ (D * (n : ℝ) * (2 / q)) *
        ((3 : ℝ) ^ (-2 * (((m - (n : ℤ) : ℤ) : ℝ) - L) / J) + γ) ≤
      ((3 : ℝ) ^ (-(1 / 32 : ℝ))) ^ n *
        ((3 : ℝ) ^ (-2 * ((m : ℝ) - L) / J) + γ) := by
  let a := -(1 / 8 : ℝ) + 2 * D / q
  have ha : a ≤ -(1 / 16 : ℝ) := by
    have h := (div_le_iff₀ hq).2 (show 2 * D ≤ (1 / 16 : ℝ) * q by linarith only [hqD])
    dsimp [a]
    linarith only [h]
  have hJ0 : 0 < J := by linarith only [hJ]
  have hJ' : 2 / J ≤ (1 / 32 : ℝ) := (div_le_iff₀ hJ0).2 (by linarith only [hJ])
  have hexp : -((n : ℝ) / 8) + D * n * (2 / q) = a * n := by dsimp [a]; ring
  have hsplit : -2 * (((m - (n : ℤ) : ℤ) : ℝ) - L) / J =
      -2 * ((m : ℝ) - L) / J + (2 / J) * n := by push_cast; ring
  rw [← Real.rpow_add three_pos, hexp,
    hsplit, Real.rpow_add three_pos, mul_add, mul_add,
    ← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
  apply add_le_add
  · rw [mul_left_comm, ← Real.rpow_add three_pos, ← add_mul, mul_comm ((3 : ℝ) ^ _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith only [ha, hJ']) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [ha]) (Nat.cast_nonneg _))) hγ

private theorem small_cutoff_square_moment [NeZero d] (M : ABKModel d) (m L : ℤ)
    {J q γ B : ℝ} (hJ : 64 ≤ J) (hq : 2 ≤ q) (hqD : 32 * d ≤ q) (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hAtoms : ∀ k : ℤ, k ≤ m →
      (∫⁻ ω, (ENNReal.ofReal (homogenizationAtom (cube 0 k)
        (coeffField M.nu L ω) (sigmaBar M L))) ^ (q / 2) ∂M.P.toMeasure) ^ (2 / q) ≤
      ENNReal.ofReal (B * ((3 : ℝ) ^ (-2 * ((k : ℝ) - L) / J) + γ))) :
    let E := fun ω : CutoffSample d ↦ homogenizationError 0 m (1 / 16)
      (coefficientCutoff M.nu L ω) (sigmaBar M L)
    (∫⁻ ω, ENNReal.ofReal (E ω) ^ q ∂(cutoffSampleLaw M).toMeasure) ^ (2 / q) ≤
      ENNReal.ofReal ((1 - (3 : ℝ) ^ (-(1 / 32 : ℝ)))⁻¹ *
        (B * ((3 : ℝ) ^ (-2 * ((m : ℝ) - L) / J) + γ))) := by
  classical
  intro E
  let σ := Annealed.sigmaBar M L
  let μ := (cutoffSampleLaw M).toMeasure
  let Q := originCube d m
  have hQ : Q.scale = m := rfl
  let I (n : ℕ) := {R // R ∈ descendantsAtDepth Q n}
  let U (R : TriadicCube d) := cutoffNormalizedBlockResponseRepresentative M L R
    (isotropicComparatorMatrix σ)
  let W (n : ℕ) (i : I n) (ω : CutoffSample d) := ENNReal.ofReal (U i.1 ω)
  let w (n : ℕ) := (3 : ℝ) ^ (-((n : ℝ) / 8))
  let X (n : ℕ) (ω : CutoffSample d) := ENNReal.ofReal (w n) * ⨆ i : I n, W n i ω
  let p := q / 2
  have hp : 1 ≤ p := by dsimp [p]; linarith only [hq]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := by linarith only [hq]
  have hW (n : ℕ) (i : I n) : Measurable (W n i) :=
    ENNReal.measurable_ofReal.comp
      (measurable_cutoffNormalizedBlockResponseRepresentative M L i.1 _)
  have hX (n : ℕ) : Measurable (X n) := measurable_const.mul (Measurable.iSup (hW n))
  have hAE := ae_forall_normalizedBlockResponseMax_cutoff_eq_representative M L
    (isotropicComparatorMatrix σ)
  have hsq : ∀ᵐ ω ∂μ, ENNReal.ofReal (E ω) ^ (2 : ℕ) ≤ ∑' n, X n ω := by
    filter_upwards [hAE] with ω hω
    let a := coefficientCutoffTriadicCoeffFamily M L ω
    have hE0 : 0 ≤ E ω := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_pow hE0]
    change ENNReal.ofReal (homogenizationError 0 m (1 / 16)
      (coefficientCutoff M.nu L ω) (σ : ℝ) ^ 2) ≤ _
    rw [centered_cutoff_error M m L ω (by norm_num : (0 : ℝ) < 1 / 16) σ,
      homogenizationErrorOnCube_infinity_two_sq_eq_tsum Q (by norm_num : (0 : ℝ) < 1 / 16)]
    simp only [hQ]
    have hk (n : ℕ) : m - (n : ℤ) ≤ Q.scale :=
      hQ.symm ▸ sub_le_self _ (Int.natCast_nonneg n)
    have hf n : 0 ≤ Book.Ch02.geometricWeight (1 / 16) 2 n *
        maxDescendantNormalizedBlockResponseAtScale Q (m - (n : ℤ)) a
          (isotropicComparatorMatrix σ) := by
      exact mul_nonneg (by
        rw [Book.Ch02.geometricWeight_eq_old]
        exact geometricWeight_nonneg n (by norm_num))
        (Book.Ch02.maxDescendantNormalizedBlockResponseAtScale_nonneg Q (hk _) a _)
    have hsum : Summable (fun n : ℕ ↦ Book.Ch02.geometricWeight (1 / 16) 2 n *
        maxDescendantNormalizedBlockResponseAtScale Q (m - (n : ℤ)) a
          (isotropicComparatorMatrix σ)) := by
      simp only [Book.Ch02.geometricWeight_eq_old]
      apply summable_geometricWeight_mul_of_nonneg_of_le (by norm_num)
      · intro n
        exact Book.Ch02.maxDescendantNormalizedBlockResponseAtScale_nonneg Q (hk _) a _
      · intro n
        exact maxDescendantNormalizedBlockResponseAtScale_le_uniform Q
          (sub_le_self _ (Int.natCast_nonneg n)) a _
    rw [ENNReal.ofReal_tsum_of_nonneg hf hsum]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    have hw : Book.Ch02.geometricWeight (1 / 16) 2 n ≤ w n := by
      rw [Book.Ch02.geometricWeight_eq_old, Homogenization.geometricWeight,
        Homogenization.geometricDiscount]
      change (1 - (3 : ℝ) ^ (-(1 / 16 : ℝ) * 2)) *
        (3 : ℝ) ^ (-(1 / 16 : ℝ) * 2 * (n : ℝ)) ≤ _
      rw [show -(1 / 16 : ℝ) * 2 * (n : ℝ) = -((n : ℝ) / 8) by ring]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
    rw [ENNReal.ofReal_mul (by
      rw [Book.Ch02.geometricWeight_eq_old]
      exact geometricWeight_nonneg n (by norm_num))]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal hw) ?_
    unfold Book.Ch02.maxDescendantNormalizedBlockResponseAtScale Book.Ch02.finsetSupReal
    rw [descendantsAtScale_eq_descendantsAtDepth Q (hk n),
      show Int.toNat (Q.scale - (m - (n : ℤ))) = n by rw [hQ]; omega]
    let Rf := fun R ↦ Book.Ch02.normalizedBlockResponseMax R a (isotropicComparatorMatrix σ)
    obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image (descendantsAtDepth Q n) Rf
      (descendantsAtDepth_nonempty Q n)
    have hsup : sSup (Rf '' (↑(descendantsAtDepth Q n) : Set (TriadicCube d))) ≤ Rf R := by
      refine Real.sSup_le ?_ (normalizedBlockResponseMax_nonneg _ _ _)
      rintro b ⟨S, hS, rfl⟩
      exact hmax S hS
    exact (ENNReal.ofReal_le_ofReal hsup).trans (le_iSup_of_le (⟨R, hR⟩ : I n)
      (le_of_eq (congrArg ENNReal.ofReal (hω R))))
  have hXq (n : ℕ) :
      (∫⁻ ω, X n ω ^ p ∂μ) ^ (1 / p) ≤
        ENNReal.ofReal (((3 : ℝ) ^ (-(1 / 32 : ℝ))) ^ n *
          (B * ((3 : ℝ) ^ (-2 * ((m : ℝ) - L) / J) + γ))) := by
    let N := (descendantsAtDepth Q n).card
    let e : I n ≃ Fin N :=
      (Fintype.equivFin (I n)).trans (finCongr (Fintype.card_coe (descendantsAtDepth Q n)))
    let V (i : Fin N) := W n (e.symm i)
    have hiSup (ω : CutoffSample d) : (⨆ i, V i ω) = ⨆ i : I n, W n i ω :=
      e.symm.iSup_comp (g := fun i ↦ W n i ω)
    have hmax := (Prelim.moment_iSup_le (μ := μ) hp (le_refl p)
      V (fun i ↦ hW n (e.symm i))).1.trans
      (Prelim.moment_iSup_le (μ := μ) hp (le_refl p)
        V (fun i ↦ hW n (e.symm i))).2
    have hscale (i : I n) : i.1.scale = m - (n : ℤ) :=
      scale_eq_sub_of_mem_descendantsAtDepth i.2
    have hterm (i : Fin N) :
        (∫⁻ ω, V i ω ^ p ∂μ) ^ (1 / p) ≤
          ENNReal.ofReal (B * ((3 : ℝ) ^ (-2 * (((m - (n : ℤ) : ℤ) : ℝ) - L) / J) + γ)) := by
      let R := (e.symm i).1
      have h := hAE.mono fun ω hω ↦ congrArg (fun r : ℝ ↦ ENNReal.ofReal r ^ p) (hω R).symm
      change ∀ᵐ ω ∂μ, V i ω ^ p = ENNReal.ofReal (normalizedBlockResponseMax R
        (coefficientCutoffTriadicCoeffFamily M L ω) (isotropicComparatorMatrix σ)) ^ p at h
      rw [lintegral_congr_ae h, cutoff_block_atom_lintegral M L R σ p, hscale (e.symm i),
        show 1 / p = 2 / q by dsimp [p]; ring]
      exact hAtoms _ (by omega)
    simp_rw [hiSup] at hmax
    have hN : (N : ℝ≥0∞) ^ (1 / p) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * n * (2 / q))) := by
      rw [show N = 3 ^ (d * n) from by
          dsimp only [N]
          rw [descendantsAtDepth_card, ← pow_mul]]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity)]
      congr 2
      push_cast
      dsimp [p]
      ring
    simp_rw [X, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      one_div, ENNReal.rpow_rpow_inv hp0.ne', ← one_div]
    refine (mul_le_mul' le_rfl (hmax.trans (mul_le_mul' hN.le (iSup_le hterm)))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have heq : w n * ((3 : ℝ) ^ ((d : ℝ) * n * (2 / q)) *
        (B * ((3 : ℝ) ^ (-2 * (((m - (n : ℤ) : ℤ) : ℝ) - L) / J) + γ))) =
        B * ((3 : ℝ) ^ (-((n : ℝ) / 8)) * (3 : ℝ) ^ ((d : ℝ) * n * (2 / q)) *
            ((3 : ℝ) ^ (-2 * (((m - (n : ℤ) : ℤ) : ℝ) - L) / J) + γ)) := by
      dsimp [w]; ring
    rw [heq, mul_left_comm _ B]
    exact mul_le_mul_of_nonneg_left (small_cutoff_weight hJ hq0 hqD hγ m L n) hB
  have hbound := lintegral_rpow_tsum_le_tsum_rpow (mu := μ) hp X (fun n ↦ (hX n).aemeasurable)
  have hpow : (fun ω ↦ ENNReal.ofReal (E ω) ^ q) =
      fun ω ↦ (ENNReal.ofReal (E ω) ^ (2 : ℕ)) ^ p := by
    funext ω
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    dsimp [p]; ring
  rw [hpow, show 2 / q = 1 / p by dsimp [p]; ring]
  refine (ENNReal.rpow_le_rpow (lintegral_mono_ae
    (hsq.mono fun _ h ↦ ENNReal.rpow_le_rpow h hp0.le)) (by positivity)).trans
      (hbound.trans ((ENNReal.tsum_le_tsum hXq).trans_eq ?_))
  let t := (3 : ℝ) ^ (-(1 / 32 : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one ht ht1).mul_right _),
    tsum_mul_right, tsum_geometric_of_lt_one ht ht1]

/-- Equation (3.17) (small cutoff). The normalized error below the observation scale follows from
the discounted sum of stationary finite maxima of the response atoms. -/
theorem small_cutoff_error_moment (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3))
    {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), L ≤ m → 1 ≤ q → q ≤ 3 * γ⁻¹ →
      let E := fun ω ↦ homogenizationError z m (1 / 16) (coeffField M.nu L ω) (sigmaBar M L)
      AEMeasurable E M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal (E ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((m : ℝ) - L) / (J : ℝ)) + Real.sqrt γ)) := by
  obtain ⟨B, δ, hB, hδ, hδ4, hatom⟩ := cutoff_atom_moment_le d hd J hJ hsep hc
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let D := 32 * (d : ℝ)
  have hD : 2 ≤ D := by dsimp [D]; linarith only [hd']
  let G := (1 - (3 : ℝ) ^ (-(1 / 32 : ℝ)))⁻¹
  have hG : 0 < G :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  let C := max 1 (Real.sqrt (G * B) * Real.sqrt D)
  refine ⟨C, min δ (3 / D), le_max_left _ _,
    lt_min hδ (by positivity), (min_le_left _ _).trans hδ4, ?_⟩
  intro γ hγ hγδ M hM z m L q _hLm hq hqγ E
  let : NeZero d := ⟨by omega⟩
  let q' := max q D
  have hqq := le_max_left q D
  have hq'D := le_max_right q D
  have hq' := hD.trans hq'D
  have hq'γ : q' ≤ 3 * γ⁻¹ := by
    refine max_le hqγ ?_
    have hx := (le_div_iff₀ (lt_of_lt_of_le zero_lt_two hD)).mp
      (hγδ.trans (min_le_right _ _))
    rw [← div_eq_mul_inv, le_div_iff₀ hγ]
    rwa [mul_comm]
  let s : ℝ := 1 / 16
  have hs : 0 < s := by norm_num
  let σ := Annealed.sigmaBar M L
  let F := cutoffHomogenizationErrorRepresentative M L m hs σ
  have hF := measurable_cutoffHomogenizationErrorRepresentative M L m hs σ
  have ha : (fun ω ↦ homogenizationError 0 m s (coefficientCutoff M.nu L ω) (sigmaBar M L))
      =ᵐ[(cutoffSampleLaw M).toMeasure] F := by
    filter_upwards [cutoffHomogenizationErrorRaw_ae_eq_representative M L m hs σ] with ω hω
    exact (centered_cutoff_error M m L ω hs σ).trans
      ((cutoffHomogenizationErrorRaw_characterization M L m s σ ω).symm.trans hω)
  obtain ⟨T, hT, hcut⟩ := exists_cutoff_sample_translate M z
  have hEF : E =ᵐ[M.P.toMeasure] F ∘ T := by
    filter_upwards [hcut, hT.quasiMeasurePreserving.ae ha] with ω hω hfω
    change homogenizationError z m s (coeffField M.nu L ω) (sigmaBar M L) = F (T ω)
    rw [error_translate, hω L]
    exact hfω
  have hE := (hF.comp hT.measurable).aemeasurable.congr hEF.symm
  refine ⟨hE, ?_⟩
  let a := (3 : ℝ) ^ (-((m : ℝ) - L) / (J : ℝ))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hroot := small_cutoff_square_moment M m L (show (64 : ℝ) ≤ J by exact_mod_cast hJ)
    hq' hq'D hγ.le (show 0 ≤ B * q' * γ by positivity)
      (fun k _ ↦ hatom γ hγ (hγδ.trans (min_le_left _ _)) M hM k L q' hq'D hq'γ)
  have hmap (p : ℝ) : (∫⁻ ω, ENNReal.ofReal (E ω) ^ p ∂M.P.toMeasure) =
      ∫⁻ ω, ENNReal.ofReal (F ω) ^ p ∂(cutoffSampleLaw M).toMeasure :=
    (lintegral_congr_ae (hEF.mono fun _ h ↦ congrArg (fun r : ℝ ↦ ENNReal.ofReal r ^ p) h)).trans
      (hT.lintegral_comp ((ENNReal.measurable_ofReal.comp hF).pow_const _))
  change (∫⁻ ω, ENNReal.ofReal (homogenizationError 0 m s
    (coefficientCutoff M.nu L ω) (sigmaBar M L)) ^ q' ∂(cutoffSampleLaw M).toMeasure) ^
      (2 / q') ≤ _ at hroot
  rw [lintegral_congr_ae (ha.mono fun _ h ↦ congrArg (fun r : ℝ ↦ ENNReal.ofReal r ^ q') h),
    ← hmap] at hroot
  have hmono : (∫⁻ ω, ENNReal.ofReal (E ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      (∫⁻ ω, ENNReal.ofReal (E ω) ^ q' ∂M.P.toMeasure) ^ (1 / q') := by
    have hm (r : ℝ) (hr : 0 < r) := eLpNorm_eq_lintegral_rpow_enorm_toReal
      (f := fun ω ↦ ENNReal.ofReal (E ω)) (μ := M.P.toMeasure)
      (p := ENNReal.ofReal r) (by simp [hr]) ENNReal.ofReal_ne_top
      (ENNReal.measurable_ofReal.comp_aemeasurable hE).aestronglyMeasurable
    have h := eLpNorm_le_eLpNorm_of_exponent_le
      (f := fun ω ↦ ENNReal.ofReal (E ω)) (μ := M.P.toMeasure) (ENNReal.ofReal_le_ofReal hqq)
    have hq'0 : 0 < q' := zero_lt_two.trans_le hq'
    rw [hm q (zero_lt_one.trans_le hq), hm q' hq'0] at h
    simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hq),
      ENNReal.toReal_ofReal hq'0.le, enorm_eq_self] using h
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have he : G * (B * q' * γ * ((3 : ℝ) ^ (-2 * ((m : ℝ) - L) / (J : ℝ)) + γ)) ≤
      (C * Real.sqrt (q * γ) * (a + Real.sqrt γ)) ^ 2 := by
    have ha2 : (3 : ℝ) ^ (-2 * ((m : ℝ) - L) / (J : ℝ)) = a ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le]
      congr 1
      dsimp [a]; ring
    rw [ha2]
    have hqBound : q' ≤ D * q := max_le (le_mul_of_one_le_left (by positivity) (by linarith only [hD]))
      (le_mul_of_one_le_right (by linarith only [hD]) hq)
    have h₁ := mul_le_mul_of_nonneg_left hqBound (show 0 ≤ G * B * γ by positivity)
    have h₂ : a ^ 2 + γ ≤ (a + Real.sqrt γ) ^ 2 := by
      nlinarith only [Real.sq_sqrt hγ.le, mul_nonneg ha0 (Real.sqrt_nonneg γ)]
    have h₃ : (Real.sqrt (G * B) * Real.sqrt D) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h₃
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = (G * B * γ * q') * (a ^ 2 + γ) := by ring
      _ ≤ (G * B * γ * (D * q)) * (a + Real.sqrt γ) ^ 2 :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ ≤ C ^ 2 * (q * γ) * (a + Real.sqrt γ) ^ 2 := by
        rw [show G * B * γ * (D * q) = (G * B * D) * (q * γ) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (by positivity))
          (sq_nonneg _)
  have hx := ENNReal.rpow_le_rpow (hroot.trans (ENNReal.ofReal_le_ofReal he))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul,
    show (2 / q') * (1 / 2) = 1 / q' by ring, ENNReal.ofReal_pow (by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] at hx
  exact hmono.trans hx

end AZCondensed
