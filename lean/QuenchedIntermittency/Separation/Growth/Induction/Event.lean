module

public import QuenchedIntermittency.Separation.Background.Errors.Event
public import QuenchedIntermittency.Separation.Growth.Errors.Amplitude
public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
public import QuenchedIntermittency.Separation.DirField.Strain
public import AnomalousScaling.Exports.CutoffP3
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import IntermittentField.Frozen.Defs.cubeMatrix
import QuenchedIntermittency.Separation.Background.Prob.Event
import QuenchedIntermittency.Separation.Growth.Induction.Shifted
import QuenchedIntermittency.Separation.Growth.Main.Bottom
import QuenchedIntermittency.Separation.Growth.Main.ShiftedField
import QuenchedIntermittency.Separation.Growth.Symmetric.Event
import AnomalousScaling.Prelim.Count.Diffusivity
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Exponents.Conventions.Real

/-! # Growth on the common background event of Proposition 10.3 -/

public section

open Filter MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- For one sample in the convergence event which satisfies the bounds `Y_i ≤ T/w_i`, the shifted
affine Dirichlet problem has a solution realizing the shifted cell matrix, and every solution has the
same lower bound on its central-cell mean gradient. -/
theorem qigrowB_shifted_cell_of_background (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar cG T Cf : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hcG : 0 < cG) (hT : 1 ≤ T) (hCf : 0 < Cf) (rstar : ℕ) :
    ∃ (c : ℝ) (r₀ L J Ds : ℤ) (Kmin : ℝ)
      (_hr₀ : 0 < r₀) (_hL : r₀ + 3 ≤ L) (_hJ : 2 ≤ J),
      0 < c ∧ (rstar : ℤ) ≤ r₀ ∧ 0 < Ds ∧ 1 ≤ Kmin ∧
      ∀ K ≥ Kmin, ∀ Cmol ≥ 0, ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γK →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (f : ShellField d), tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
      (∀ x, shellWeight 0 f x ≤ Cf) →
      (∀ ξ : Vec d, ∃ w : H10Function (cube (0 : Vec d) L),
        IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
          w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
        cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
          Cf * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
        let V := cube (0 : Vec d) (-J)
        let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
          (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
        vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
          (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
          affineExcessScaled (-J) V u.toFun ≤
          Cf * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
            vecNorm ξ) →
      ∀ (n m : ℤ), L + 2 + Ds ≤ m - n →
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      let S := qigrowA_count n m L Ds
      let I := qigrowA_prefix n m L Ds S
      let U := cube (0 : Vec d) m
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → (∀ i ≤ m + qibDs d, QibYBound M ω T n i) →
        (∃ u : H1Function U,
          IsDivFormWeakSolutionOn
            (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 ∧
          (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
            fun x ↦ u.toFun x - vecDot (basisVec 0) x) ∧
          matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n)
            (qicm_addShells ω (qicm_shellShift γ f K I))) (basisVec 0) =
            volumeAverageVec (cube 0 n) u.grad) ∧
        ∀ u : H1Function U,
          IsDivFormWeakSolutionOn
            (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 →
          (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
            fun x ↦ u.toFun x - vecDot (basisVec 0) x) →
          1 / 4 * Real.exp (c * K * Real.sqrt γ * (S : ℝ)) ≤
            vecNorm (volumeAverageVec (cube 0 n) u.grad) := by
  obtain ⟨c, δ, r₀, L, J, Ds, Kmin, hr₀, hL, hJ, hc₀, _, hδ, hrstar, hDs, hKmin, hInd⟩ :=
    qigrowB_shifted_induction_of_background d hd hc hcG hT hCf rstar
  obtain ⟨C, hC, hRead⟩ := qigrowC_bottom_readout d (L + Ds)
  obtain ⟨R, γR, hR, hγR, _, hRatio⟩ := Prelim.pre_count_diffusivity d cstar hc.1
  obtain ⟨γlog, hγlog, hLog⟩ := IntermittentField.exconv_small_sqrt_mul_log R
  let b := (2 * C)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨c, r₀, L, J, Ds, Kmin, hr₀, hL, hJ, hc₀, hrstar, hDs, hKmin, ?_⟩
  intro K hK Cmol hmol κ hκ
  have hK₀ : 0 < K := zero_lt_one.trans_le (hKmin.trans hK)
  obtain ⟨γI, hγI, hγI₁, hInd⟩ := hInd K hK Cmol hmol κ hκ
  let θ := (b ^ (4 : ℕ) / K) ^ (2 : ℕ)
  let η := ((2 * R)⁻¹) ^ (2 : ℕ)
  refine ⟨min γI (min γR (min γlog (min η θ))),
    lt_min hγI (lt_min hγR (lt_min hγlog (lt_min (by dsimp only [η]; positivity)
      (by dsimp only [θ]; positivity)))), (min_le_left ..).trans hγI₁, ?_⟩
  intro γ hγ hγK M hM hRot f hsupp hf hw n m hdepth hmol' S I U ω htail hY
  simp only [le_min_iff] at hγK
  obtain ⟨hγi, hγr, hγl, hη, hθ⟩ := hγK
  let X := K * Real.sqrt γ
  have hX₀ : 0 ≤ X := mul_nonneg hK₀.le (Real.sqrt_nonneg _)
  have hXsmall : C * X ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hθ
    change Real.sqrt γ ≤ Real.sqrt ((b ^ (4 : ℕ) / K) ^ (2 : ℕ)) at h
    rw [Real.sqrt_sq (by positivity)] at h
    have hx : X ≤ b ^ (4 : ℕ) := (mul_le_mul_of_nonneg_left h hK₀.le).trans_eq
      (mul_div_cancel₀ _ hK₀.ne')
    have hpow := Real.rpow_le_rpow hX₀ hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, show (↑(4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.rpow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by dsimp only [b]; field_simp)
  let l := qigrowA_index n m L Ds 0 + L
  have hm : n + 2 ≤ m := by omega
  obtain ⟨hS, hn₀, hn₁, htop⟩ := qigrowA_endpoints hDs hdepth
  have hn : n < l := by dsimp only [l]; omega
  have hDn : l - (L + Ds) ≤ n := by dsimp only [l]; omega
  have hl : l + 2 ≤ m := by
    have h := (qigrowA_index_strictMono n m L hDs).monotone (show 0 ≤ S by
      change 0 ≤ qigrowA_count n m L Ds
      omega)
    dsimp only [l, S] at h ⊢
    omega
  have hσ : sigmaBar M (l + 2) ≤ 2 * sigmaBar M l := by
    have hs := (hRatio γ M hM hγr (l + 2) (l + 2) le_rfl).2.2
    rw [add_sub_cancel_right, sub_self, mul_zero, Real.rpow_zero, mul_one, mul_add] at hs
    have hr := Real.sqrt_le_sqrt hη
    change Real.sqrt γ ≤ Real.sqrt (((2 * R)⁻¹) ^ (2 : ℕ)) at hr
    rw [Real.sqrt_sq (by have := one_pos.trans_le hR; positivity)] at hr
    have hR₀ := zero_le_one.trans hR
    have hbnd : R * Real.sqrt γ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hr hR₀).trans_eq (by field_simp [show R ≠ 0 by linarith only [hR]])
    have hh := (le_abs_self _).trans hs
    apply (div_le_iff₀ (Annealed.sigmaBar M l).2).mp
    rw [mul_one, mul_add, ← mul_assoc R] at hh
    change sigmaBar M (l + 2) / sigmaBar M l ≤ 2
    linarith only [hh, hbnd, hLog γ hγ hγl]
  have hind := qigrowC_active_indices (show 0 ≤ L by omega) hDs hdepth
  refine ⟨qigrowC_shifted_solution M htail γ K f
    (by omega) I (fun i hi ↦ (hind.2 i hi).le), ?_⟩
  intro u hu hbdy
  obtain ⟨hX, herr, hstep⟩ := hInd γ hγ hγi M hM hRot f hsupp hf hw n m hdepth hmol' ω htail hY
  obtain ⟨_, hlow, hlong, hcone, hE⟩ := hstep u hu hbdy 0 le_rfl (by omega)
  let v := u.restrict (cube_isDomain (0 : Vec d) l).1 (compare_cube_mono 0 (show l ≤ m by omega))
  let ξ := affineSlope (cube 0 l) (cube_isDomain 0 l) (v.memL2.toLp v.toFun)
  let t := ξ 0
  change 0 < t at hlong
  change vecNorm (ξ - t • basisVec 0) ≤ t / 4 at hcone
  change affineExcessScaled (l + 2) (cube (0 : Vec d) (l + 2)) u.toFun / t ≤ δ * X at hE
  have hdist := hRead M ω γ K f I m l n hl hDn hn u hu hσ
    (herr l hn.le (by omega)) (herr (l + 2) (by omega) hl) X hX₀ (hX.trans (by norm_num)) hlong hcone
    (hE.trans (mul_le_of_le_one_left hX₀ hδ))
  let vmean := volumeAverageVec (cube (0 : Vec d) n) u.grad
  have hΔ : vecNorm (vmean - ξ) ≤ t / 2 := by
    change vecNorm (vmean - ξ) ≤ C * X ^ (1 / 4 : ℝ) * t at hdist
    exact hdist.trans ((mul_le_mul_of_nonneg_right hXsmall hlong.le).trans_eq (by ring))
  have hlow' : (9 / 10 : ℝ) * Real.exp (c * X * S) ≤ t := by
    change (9 / 10 : ℝ) * Real.exp (c * X * (S - ((0 : ℤ) : ℝ))) ≤ t at hlow
    simpa only [Int.cast_zero, sub_zero] using hlow
  have hξ : t ≤ vecNorm ξ := (le_abs_self _).trans (compare_abs_le_vecNorm ξ 0)
  have htri := chain_vecNorm_add_le vmean (ξ - vmean)
  have hneg : vecNorm (ξ - vmean) = vecNorm (vmean - ξ) := by
    rw [← neg_sub, ← neg_one_smul ℝ (vmean - ξ), chain_vecNorm_smul, abs_neg, abs_one, one_mul]
  rw [add_comm vmean, sub_add_cancel, hneg] at htri
  rw [mul_assoc c K (Real.sqrt γ)]
  change (1 / 4 : ℝ) * Real.exp (c * X * S) ≤ vecNorm vmean
  linarith only [hΔ, hlow', hξ, htri, Real.exp_nonneg (c * X * S)]

/-- On the event of Lemma 10.1, the shifted affine Dirichlet problem has a
solution realizing the shifted cell matrix. Every solution on the event has
the same lower bound on its central-cell mean gradient. The event is invariant under the change
of sign of all shells. -/
theorem qigrowB_shifted_induction (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ cG : ℝ, 0 < cG → ∀ Cf : ℝ, 0 < Cf → ∀ rstar : ℕ,
    ∃ (c : ℝ) (r₀ L J Ds : ℤ) (Kmin : ℝ)
      (_hr₀ : 0 < r₀) (_hL : r₀ + 3 ≤ L) (_hJ : 2 ≤ J),
      0 < c ∧ (rstar : ℤ) ≤ r₀ ∧ 0 < Ds ∧ 1 ≤ Kmin ∧
      ∀ K ≥ Kmin, ∀ Cmol ≥ 0, ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γK →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (f : ShellField d), tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) →
      (∀ x, shellWeight 0 f x ≤ Cf) →
      (∀ ξ : Vec d, ∃ w : H10Function (cube (0 : Vec d) L),
        IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
          w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
        cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
          Cf * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
        let V := cube (0 : Vec d) (-J)
        let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
          (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
        vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
          (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
          affineExcessScaled (-J) V u.toFun ≤
          Cf * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
            vecNorm ξ) →
      ∀ (n m : ℤ), L + 2 + Ds ≤ m - n →
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      let S := qigrowA_count n m L Ds
      let I := qigrowA_prefix n m L Ds S
      let U := cube (0 : Vec d) m
      ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧ ShellField.negateSequence ⁻¹' G = G ∧
        ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤ M.P.toMeasure G ∧
        ∀ ω ∈ G,
          (∀ (l ell : ℤ) (i j : Fin d),
            TendstoUniformlyOn
              (fun q x ↦ Cutoff.finiteLowerCutoff l q ω x i j)
              (fun x ↦ cutoffSum l ω x i j) atTop (cube (0 : Vec d) ell)) ∧
          (∀ r : ℤ, n ≤ r → r ≤ m →
            homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤ B * Real.sqrt γ) ∧
          (∀ k : ℤ, n ≤ k → k ≤ m → countShellSup γ k (cube 0 k) (ω k) ≤ ENNReal.ofReal B) ∧
          (∃ u : H1Function U,
            IsDivFormWeakSolutionOn
              (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 ∧
            (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
              fun x ↦ u.toFun x - vecDot (basisVec 0) x) ∧
            matVecMul (IntermittentField.cubeMatrix M.nu_pos m 0 (cube 0 n)
              (qicm_addShells ω (qicm_shellShift γ f K I))) (basisVec 0) =
              volumeAverageVec (cube 0 n) u.grad) ∧
          ∀ u : H1Function U,
            IsDivFormWeakSolutionOn
              (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 →
            (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
              fun x ↦ u.toFun x - vecDot (basisVec 0) x) →
            1 / 4 * Real.exp (c * K * Real.sqrt γ * (S : ℝ)) ≤
              vecNorm (volumeAverageVec (cube 0 n) u.grad) := by
  obtain ⟨B₁, γ₁, T, _, hγ₁, hT, hEvent⟩ := qibackB_event hd cstar hc.1
  obtain ⟨B₀, γ₀, hB₀, hγ₀, hErr⟩ := qibackA_event d hd cstar hc.1 T hT
  refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), fun cG hcG Cf hCf rstar ↦ ?_⟩
  obtain ⟨c, r₀, L, J, Ds, Kmin, hr₀, hL, hJ, hc₀, hrstar, hDs, hKmin, hCell⟩ :=
    qigrowB_shifted_cell_of_background d hd hc hcG hT hCf rstar
  refine ⟨c, r₀, L, J, Ds, Kmin, hr₀, hL, hJ, hc₀, hrstar, hDs, hKmin, ?_⟩
  intro K hK Cmol hmol κ hκ
  obtain ⟨γK, hγK, hγK₁, hCell⟩ := hCell K hK Cmol hmol κ hκ
  refine ⟨min γK (min γ₀ γ₁), lt_min hγK (lt_min hγ₀ hγ₁), (min_le_left ..).trans hγK₁, ?_⟩
  intro γ hγ hγ' M hM hRot f hsupp hf hw n m hdepth hmol' S I U
  simp only [le_min_iff] at hγ'
  obtain ⟨hγc, hγ₀', hγ₁'⟩ := hγ'
  have hnm : n ≤ m := by omega
  obtain ⟨G, _, hprob, hG⟩ := hEvent γ M hM hRot hγ₁' n m hnm
  refine ⟨_, qibackB_measurableSet_event M T n (m + qibDs d),
    qigrowD_preimage_negateSequence_event M T n (m + qibDs d),
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (hprob.trans (measure_mono fun ω hω ↦ ⟨(hG ω hω).1, (hG ω hω).2.2.2⟩)), ?_⟩
  · have hmn : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right B₀ B₁)) (by linarith only [hmn])
  rintro ω ⟨htail, hY⟩
  obtain ⟨herror, hsize⟩ := hErr γ M hM hγ₀' ω htail n m hnm hY
  refine ⟨fun l ell i j ↦ ?_, fun r hnr hrm ↦ (herror r hnr hrm).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
    fun k hnk hkm ↦ (hsize k hnk hkm).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), hCell γ hγ hγc M hM hRot f
    hsupp hf hw n m hdepth hmol' ω htail hY⟩
  have heq : (fun x ↦ cutoffSum l ω x i j) = fun x ↦ ∑' r : ℕ, ω (l - r) x i j := by
    funext x
    simp only [cutoffSum, dite_eq_left htail]
    rfl
  rw [heq, cube_zero_eq]
  exact Cutoff.lowerTailGood_tendstoUniformlyOn_finiteLowerCutoff_entry htail ell l i j

end QuenchedIntermittency.Separation
