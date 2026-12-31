module

public import AnomalousScaling.Ext.Step.ResidueEnvelope
public import AnomalousScaling.Ext.Step.PairRemainderMoment
import AnomalousScaling.Ext.Step.ResidueGeometry
import AnomalousScaling.Ext.Step.FreshWeight
import AnomalousScaling.Ext.Second.TwoLevel
import AnomalousScaling.SecondOrder.Slopes.Joint.Bounds
import AnomalousScaling.SecondOrder.Slopes.Conditional
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Chain1.Weight
import AnomalousScaling.SecondOrder.Second.Main
import AnomalousScaling.Weighted.Moments.Normalization

/-! # The relative moments on the residue block

Use the lower-shell weight of the grandchild for both conditional Hölder
estimates in *The multifractal structure*, §6.1, Step 1.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Step

private theorem step_pow_coeff {C : ℝ} (hC : 1 ≤ C) {s t : ℝ} (hst : s ≤ t) :
    ENNReal.ofReal C ^ s ≤ ENNReal.ofReal C ^ t :=
  ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hC) hst

/-- The order-`k` weighted remainder and order-`v` weighted grandchild moments
on each pair of an actual residue block. -/
theorem step_residue_relative_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ (m L L' : ℤ), m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    let R ω := ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
      vecNorm (obsRemV M hs e' y ω) ^ p)
    let Q ω := ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hs.1 i.1.2 e' p ω)
    let σ ω := ENNReal.ofReal (matrixOperatorNorm (coarseSlope M hs i ω))
    let S := structureFunction M n e e' p L'
    (∀ k : ℝ, 0 ≤ k → k ≤ p → (∫⁻ ω, R ω * σ ω ^ k ∂completedLaw M) ≤
      ENNReal.ofReal (C * γ ^ ((p + k) / 2)) * S) ∧
    (∀ v : ℝ, 0 < v → v ≤ 2 * p → (∫⁻ ω, Q ω * σ ω ^ v ∂completedLaw M) ≤
      ENNReal.ofReal (C * γ ^ (v / 2)) * S) := by
  obtain ⟨δw, hδw, HW⟩ := step_weighted_window_envelope d hd cstar κ hcstar hκ
  obtain ⟨δs, _, Js, HS⟩ := so_slopes_joint_of_order 1 le_rfl two_level_b_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨Ju, HU⟩ := so_upsilon_moments_of_one_le d hd cstar κ hcstar hκ
  let δ := max δw δs
  refine ⟨max 1 (max Js Ju), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  have hJ1 := (le_max_left 1 (max Js Ju)).trans hJ
  have hJs := (le_max_left Js Ju).trans ((le_max_right 1 _).trans hJ)
  have hJu := (le_max_right Js Ju).trans ((le_max_right 1 _).trans hJ)
  obtain ⟨Cw, cw, hCw, hcw, HW⟩ := HW δ (le_max_left _ _) J j J₀ hJ1 hj hJ₀
  obtain ⟨Cs, cs, hCs, hcs, HS⟩ := HS δ (le_max_right _ _) J j J₀ hJs hj hJ₀
  obtain ⟨Cu, cu, hCu, hcu, HU⟩ := HU J j J₀ hJu hj hJ₀ 0
  let K : ℝ := max (max 2 (d : ℝ)) (max Cw (max Cs Cu))
  have hK2 : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hdK : (d : ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hCKw : Cw ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hCKs : Cs ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCKu : Cu ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans hK2
  refine ⟨K ^ (24 : ℝ), min cw (min cs cu), Real.one_le_rpow hK (by norm_num),
    ⟨lt_min hcw.1 (lt_min hcs.1 hcu.1), (min_le_left _ _).trans hcw.2⟩, ?_⟩
  intro c hc
  obtain ⟨γw, hγw, HW⟩ := HW c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γs, hγs, HS⟩ := HS c ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨γu, hγu, HU⟩ := HU c ⟨hc.1, hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨min γw (min γs γu),
    ⟨lt_min hγw.1 (lt_min hγs.1 hγu.1), (min_le_left _ _).trans hγw.2⟩, ?_⟩
  intro γ p hr hp₂ M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i R Q σ S
  have hp := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hγ := hr.1
  have hrw : (γ, p) ∈ pressureRange κ c γw := ⟨hγ, hr.2.1.trans (min_le_left _ _), hr.2.2⟩
  have hrs : (γ, p) ∈ Second.orderRange 1 κ c γs :=
    ⟨hγ, hr.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)), hr.2.2⟩
  have hru : (γ, p) ∈ pressureRange κ c γu :=
    ⟨hγ, hr.2.1.trans ((min_le_right _ _).trans (min_le_right _ _)), hr.2.2⟩
  let h := (blockLength κ M.gamma).toNat
  have hmγ : M.gamma = γ := hM.1
  obtain ⟨hlen, hh4, _⟩ := Second.pressure_blockLength_range hκ.1 hc.1
    (hc.2.trans ((min_le_left _ _).trans hcw.2)) hγw.2 hrw
  have hlen' : (h : ℤ) = blockLength κ M.gamma := by simpa only [h, hmγ] using hlen
  have hh : 0 < h := by dsimp [h]; rw [hmγ]; omega
  have hm' : m = residueScale n h r b := by rw [hlen']; exact hm
  have hL₂ : L = residueScale n h r (b - 1) := by rw [hlen']; exact hL
  have hL₁ : L' = residueScale n h r (b - 1 - j) := by rw [hlen']; exact hL'
  obtain ⟨hsc, hlag, k₀, hcfg⟩ := step_residue_configurations hh r.2 hJ1 hj hJ₀ hb hL₁ hL₂ hm'
  have hlag' : L' + J * blockLength κ M.gamma ≤ L := hlen' ▸ hlag
  let a := b - 1 - j
  have hres : L' = residueScale n (blockLength κ M.gamma) r (a : ℤ) := by
    rw [hL']
    congr 1
    dsimp only [a]
    omega
  have hmono' : AlmostMonotone M n e e' p κ r 2 a := fun u v huv hv ↦
    hmono u v huv (hv.trans (Nat.sub_le _ _))
  let j' := so_chain_pair n k₀ L' L hcfg.order i.1.2
  obtain ⟨Y, hYm, hYsize, hYmass⟩ := HW γ p hrw M hM hR n e e' he he' r a hmono' k₀ L' L hcfg hres j'
  obtain ⟨Wm, Yc, hRbound, hYweighted⟩ :=
    step_residue_envelope M hR hs hcfg.order i δ he' hp hYm hYsize hYmass
  let W (ω : ℤ → ShellField d) := maximalObservable (sigmaBar M) δ n e' p (baseWindow d L')
    (coeffField M.nu L' (envPull 1 (latticePt n i.1.2) ω))
  let U (ω : ℤ → ShellField d) := Y (envPull 1 (latticePt n i.1.1) ω)
  obtain ⟨Z, hZm, hZ₁, -, hZcond, hZQ, hZW, hWmean⟩ :=
    HS γ p hrs M hM hR n e e' he he' r a hmono' L' L m hsc hres hlag' i 0
  have hnorm (ω : ℤ → ShellField d) : windowSlope M hsc.order 1 (latticePt n 0) i ω =
      coarseSlope M hs i ω := by
    rw [windowSlope, latticePt_zero, so_envPull_one_zero,
      show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hσe : σ = fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (windowSlope M hsc.order 1 (latticePt n 0) i ω)) :=
    funext fun ω ↦ by rw [hnorm]
  have hσm : Measurable[completedSigma M] σ := by
    rw [hσe, latticePt_zero]
    exact (so_measurable_windowSlope M hM hR hsc.order i 0).ennreal_ofReal
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hG := sigmaLE_le_completedSigma M L' Set.univ
  have hZc := hZm.mono hG le_rfl
  have hQm : Measurable[sigmaLE M L' Set.univ] Q := so_measurable_cellMoment M hs.1 i.1.2 e' hp0.le
  simp only [zero_add] at hZQ hZW hWmean
  let T (ω : ℤ → ShellField d) := ENNReal.ofReal (soUpsilon M hs i 0 0 ω)
  obtain ⟨hTm, hTmom⟩ := HU γ p hru M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i 0 0
  have hTc : Measurable T := hTm.mono (completion_le_completedSigma M (shellsSigma_le_pi _)) le_rfl
  have hTm₄ := hTmom (4 * p) ⟨by linarith only [hp], by norm_num; linarith only [hp0]⟩
  have hTcond := step_upper_shell_condNorm_le M hTm (by linarith only [hp] : 1 ≤ 4 * p)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hCu) hTm₄
  have hE (ω : ℤ → ShellField d) :
      ENNReal.ofReal (Real.exp (matrixOperatorNorm (blockFresh M hs i ω))) ≤ T ω := by
    simp only [T, soUpsilon, lt_irrefl, ite_false]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (matrixOperatorNorm_nonneg _))))
  -- Uniform constants for the two conditional estimates.
  let Kₑ := ENNReal.ofReal K
  let g := ENNReal.ofReal γ
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hg (t : ℝ) (ht : 0 ≤ t) : g ^ t = ENNReal.ofReal (γ ^ t) :=
    ENNReal.ofReal_rpow_of_nonneg hγ.le ht
  have hKp (t : ℝ) (ht : 0 ≤ t) : Kₑ ^ t = ENNReal.ofReal (K ^ t) :=
    ENNReal.ofReal_rpow_of_nonneg hK₀ ht
  have hA : ENNReal.ofReal (Cs * Real.sqrt (p * γ)) ≤ Kₑ ^ (2 : ℝ) * g ^ (1 / 2 : ℝ) := by
    rw [hKp _ (by norm_num), hg _ (by norm_num), ← ENNReal.ofReal_mul (Real.rpow_nonneg hK₀ _),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hp0.le, Real.rpow_two, pow_two]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hCKs (le_trans (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [hp₂]⟩) hK2)
        (Real.sqrt_nonneg _) hK₀) (Real.sqrt_nonneg _)
  have hA₁ : ENNReal.ofReal (Cs * Real.sqrt (1 * γ)) ≤ Kₑ ^ (2 : ℝ) * g ^ (1 / 2 : ℝ) := by
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (zero_le_one.trans hCs))) hA
    exact mul_le_mul_of_nonneg_right hp hγ.le
  have hCsE (t : ℝ) (ht : 0 ≤ t) : ENNReal.ofReal (Cs ^ t) ≤ Kₑ ^ t := by
    rw [hKp _ ht]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (zero_le_one.trans hCs) hCKs ht)
  obtain ⟨_, _, hnormal⟩ := exists_normalization_bounds d
  have hWmean' : (∫⁻ ω, W ω ∂completedLaw M) ≤ Kₑ ^ (2 : ℝ) * S := by
    refine hWmean.trans (mul_le_mul_left ?_ _)
    refine (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (hnormal he' hp).2)).trans ((hCsE _ hp0.le).trans (step_pow_coeff hK hp₂))
  have hZQ' : (∫⁻ ω, Q ω * Z ω ^ (2 * p) ∂completedLaw M) ≤ Kₑ ^ (4 : ℝ) * S := by
    simp only [mul_comm (Q _)]
    refine hZQ.trans (mul_le_mul_left ((hCsE _ (by positivity)).trans (step_pow_coeff hK (by linarith))) _)
  constructor
  · intro k hk hkp
    let V (ω : ℤ → ShellField d) := (d : ℝ≥0∞) ^ (3 : ℝ) * U ω
    have hV : Measurable V := (Yc.const_mul _)
    have hR' : ∀ᵐ ω ∂completedLaw M, R ω ≤ W ω * (T ω ^ p * V ω ^ p) := by
      filter_upwards [hRbound] with ω hω
      refine hω.trans ?_
      dsimp only [V]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul]
      calc
        _ ≤ T ω ^ p * ((d : ℝ≥0∞) ^ (3 * p) * (U ω ^ p * W ω)) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow (hE ω) hp0.le) _
        _ = _ := by ac_rfl
    have hZD : (∫⁻ ω, W ω * Z ω ^ (2 * p) ∂completedLaw M) ≤ Kₑ ^ (6 : ℝ) * S := by
      simp only [mul_comm (W _)]
      refine hZW.trans ?_
      rw [← show (4 : ℝ) + 2 = 6 by norm_num, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        mul_assoc]
      exact mul_le_mul' ((hCsE _ (by positivity)).trans (step_pow_coeff hK (by linarith))) hWmean'
    have hD (ω : ℤ → ShellField d) :
        W ω * V ω ^ (2 * p) = (d : ℝ≥0∞) ^ (6 * p) * (U ω ^ (2 * p) * W ω) := by
      dsimp only [V]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (3 : ℝ) * (2 * p) = 6 * p by ring]
      ac_rfl
    have hYcoef : ENNReal.ofReal (Cw * p * γ) ^ p ≤ Kₑ ^ (4 : ℝ) * g ^ p := by
      rw [ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hCw) hp0.le),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      refine mul_le_mul_left ?_ _
      refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul hCKw (hp₂.trans hK2) hp0.le hK₀)) hp0.le).trans ?_
      rw [show K * K = K ^ (2 : ℝ) by rw [Real.rpow_two, pow_two], ← hKp _ (by norm_num),
        ← ENNReal.rpow_mul]
      exact step_pow_coeff hK (by linarith)
    have hdcoef : (d : ℝ≥0∞) ^ (6 * p) ≤ Kₑ ^ (12 : ℝ) := by
      refine (ENNReal.rpow_le_rpow ?_ (by positivity)).trans (step_pow_coeff hK (by linarith))
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hdK
    have hYD : (∫⁻ ω, W ω * V ω ^ (2 * p) ∂completedLaw M) ≤
        (Kₑ ^ (18 : ℝ) * g ^ p) * S := by
      simp only [hD]
      rw [lintegral_const_mul'' _ (f := fun ω ↦ U ω ^ (2 * p) * W ω)
        ((Yc.pow_const _).mul (Wm.mono hG le_rfl)).aemeasurable]
      refine (mul_le_mul' hdcoef (hYweighted.trans (mul_le_mul' hYcoef hWmean'))).trans_eq ?_
      rw [show (18 : ℝ) = 12 + (4 + 2) by norm_num,
        ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      ac_rfl
    have hcσ := hZcond p hp le_rfl
    rw [← hσe] at hcσ
    have hl := step_pair_remainder_moment M hs i e' hp0 hk hkp Wm hσm.aemeasurable hTc.aemeasurable
      hV.aemeasurable hZc.aemeasurable (ae_of_all _ hZ₁) hR'
      (Filter.EventuallyLE.trans hcσ (ae_of_all _ fun _ ↦ mul_le_mul_left hA _))
      (hTcond.trans (ae_of_all _ fun _ ↦ ENNReal.ofReal_le_ofReal hCKu)) hZD hYD
    refine hl.trans ?_
    have h0 : 0 ≤ (p + k) / 2 := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ hk, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [← ENNReal.rpow_mul]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK₀ _), ← hKp _ (by norm_num), ← hg _ h0]
    calc
      _ = Kₑ ^ (2 * k + p + 12) * g ^ ((p + k) / 2) * S := by
        rw [show (2 * k + p + 12) = 2 * k + p + (6 * (1 / 2) + 18 * (1 / 2)) by ring,
          ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by norm_num),
          ENNReal.rpow_add_of_nonneg _ _ (by positivity) hp0.le,
          ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          show (p + k) / 2 = (1 / 2) * k + p * (1 / 2) by ring,
          ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
        have hsq : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]
        conv =>
          rhs
          rw [← hsq]
        dsimp only [Kₑ]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left (step_pow_coeff hK (by linarith)) _) _
  · intro v hv hvp
    have hcσ := hZcond 1 le_rfl hp
    rw [show (4 * 1 : ℝ) = 4 by norm_num, ← hσe] at hcσ
    have hl := step_relative_multiplier_moment_of_conditional_bounds hG hp₂ hv hvp hQm hσm.aemeasurable
      hZc.aemeasurable (ae_of_all _ hZ₁)
      (Filter.EventuallyLE.trans hcσ (ae_of_all _ fun _ ↦ mul_le_mul_left hA₁ _)) hZQ'
    refine hl.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hv.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hK₀ _), ← hKp _ (by norm_num), ← hg _ (by positivity)]
    calc
      _ = Kₑ ^ (2 * v + 4) * g ^ (v / 2) * S := by
        rw [ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by norm_num),
          show v / 2 = 1 / 2 * v by ring]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left (step_pow_coeff hK (by linarith)) _) _

end AnomalousScaling.Step
