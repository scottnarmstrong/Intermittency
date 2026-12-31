module

public import AnomalousScaling.Weighted.TransferB.Dilution
public import AnomalousScaling.Weighted.TransferB.Shells
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Response
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.Prelim.Perturb.SmoothFamily
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Root.Near.Cutoff
import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Weighted.Defs.Window
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Algsuperdiff.Section5.Support.ShellPerturbation

/-!
# The errors `X_{v,i}` at a sample point

AZ `sections/08-weighted.tex:455-461`: the error of a cube as a weighted sum of suprema, and the
bound of `l.wt.transfer`(a) for the cube `Q`, the field `a_i`, `U = G = Q` and
`𝐊' = k_l - k_i`, whose size is bounded through the shells on `Q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `ℰ_s(Q;a,σ) = (∑_n (1-3^{-2s}) 3^{-2sn} max_{𝒬_{l-n}(Q)} 𝔍)^{1/2}`, in `[0,∞]`. -/
theorem ofReal_homogErrorS_eq_tsum [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    ENNReal.ofReal (homogErrorS s R x l a σ) =
      (∑' n : ℕ, transferWeight s n *
        ⨆ Q ∈ triadicSubcubes R x l (l - n), ENNReal.ofReal (coarseJ Q a σ)) ^ (1 / 2 : ℝ) := by
  have h := hasSum_homogErrorS_sq hR ha hs hσ
  have hE0 : 0 ≤ homogErrorS s R x l a σ := homogErrorS_nonneg hs ..
  have hw : ∀ n : ℕ, 0 ≤ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) :=
    fun n ↦ mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith only [hs]))) (Real.rpow_nonneg zero_le_three _)
  have hS : ∀ n : ℕ,
      0 ≤ sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l (l - n)) := fun n ↦
    Real.sSup_nonneg fun _ ⟨_, _, he⟩ ↦ he ▸ coarseJ_nonneg _ _ _
  have hsup : ∀ n : ℕ,
      ENNReal.ofReal (sSup ((fun Q ↦ coarseJ Q a σ) '' triadicSubcubes R x l (l - n))) =
        ⨆ Q ∈ triadicSubcubes R x l (l - n), ENNReal.ofReal (coarseJ Q a σ) := fun n ↦ by
    have hf : (triadicSubcubes R x l (l - n)).Finite :=
      finite_triadicSubcubes R x (sub_le_self _ (Int.natCast_nonneg n))
    refine le_antisymm ?_ (iSup₂_le fun Q hQ ↦ ENNReal.ofReal_le_ofReal
      (le_csSup (hf.image _).bddAbove (Set.mem_image_of_mem _ hQ)))
    rcases (triadicSubcubes R x l (l - n)).eq_empty_or_nonempty with he | hne
    · rw [he, Set.image_empty, Real.sSup_empty, ENNReal.ofReal_zero]
      exact zero_le
    obtain ⟨Q, hQ, heq⟩ := (hne.image _).csSup_mem (hf.image (fun Q ↦ coarseJ Q a σ))
    rw [← heq]
    exact le_iSup₂ (f := fun Q (_ : Q ∈ triadicSubcubes R x l (l - n)) ↦
      ENNReal.ofReal (coarseJ Q a σ)) Q hQ
  have hsq : ENNReal.ofReal (homogErrorS s R x l a σ) =
      ENNReal.ofReal (homogErrorS s R x l a σ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hE0]
  rw [hsq, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hw n) (hS n))
    h.summable]
  refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
  rw [ENNReal.ofReal_mul (hw n), hsup, transferWeight]

/-- `a_l - (a_l - a_i)_Q` is continuous, with symmetric part `ν Id`. -/
theorem continuous_symm_subtractedField (ν : ℝ) (l i : ℤ) {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    (ω : ℤ → ShellField d) :
    Continuous (fun y ↦ (coeffField ν l ω y - volumeAverageMat Q (shellBand ω i l) : Mat d)) ∧
      ∀ y, symmPart (coeffField ν l ω y - volumeAverageMat Q (shellBand ω i l)) =
        ν • (1 : Mat d) := by
  have hH : matTranspose (volumeAverageMat Q (shellBand ω i l)) =
      -volumeAverageMat Q (shellBand ω i l) := by
    ext a b
    have h : volumeAverage Q (fun y ↦ shellBand ω i l y b a) =
        -volumeAverage Q (fun y ↦ shellBand ω i l y a b) := by
      unfold volumeAverage
      have e : Set.EqOn (fun y ↦ shellBand ω i l y b a) (fun y ↦ -shellBand ω i l y a b) Q :=
        fun y _ ↦ show shellBand ω i l y b a = -shellBand ω i l y a b from
          congrFun (congrFun (matTranspose_shellBand ω i l y) a) b
      rw [setIntegral_congr_fun hQ e, integral_neg, mul_neg]
    exact h
  refine ⟨(continuous_coeffField ν l ω).sub continuous_const, fun y ↦ ?_⟩
  ext a b
  have h1 := coeffField_add_swap ν l ω y a b
  have h2 : volumeAverageMat Q (shellBand ω i l) b a =
      -volumeAverageMat Q (shellBand ω i l) a b := congrFun (congrFun hH a) b
  change ((coeffField ν l ω y a b - volumeAverageMat Q (shellBand ω i l) a b) +
    (coeffField ν l ω y b a - volumeAverageMat Q (shellBand ω i l) b a)) / 2 = ν * (1 : Mat d) a b
  linarith only [h1, h2]

/-- `‖k_l - k_i‖_(i) ≤ 2σ^{-1} 3^{γl} ∑_{k=i+1}^l M_k(U)`. -/
theorem skewSize_shellBand_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {i l : ℤ} (hil : i ≤ l)
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (ω : ℤ → ShellField d) :
    skewSize σ i U (shellBand ω i l) ≤
      ENNReal.ofReal (σ⁻¹ * (2 * (3 : ℝ) ^ (γ * (l : ℝ)) * transferShellSum γ i l U ω)) := by
  set I := Finset.Ioc i l with hI
  set T : ℝ := (3 : ℝ) ^ (γ * (l : ℝ)) * transferShellSum γ i l U ω with hT
  have hg : 0 ≤ (3 : ℝ) ^ (γ * (l : ℝ)) := Real.rpow_nonneg zero_le_three _
  have hT0 : 0 ≤ T := mul_nonneg hg (transferShellSum_nonneg _ _ _ _ _)
  set M : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (γ * (k : ℝ)) * (shellSize γ k U (ω k)).toReal with hM
  have hweight : ∀ k, ∀ x ∈ U, shellWeight k (ω k) x ≤ M k := by
    intro k x hx
    have h1 : ENNReal.ofReal (shellWeight k (ω k) x) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) * shellSize γ k U (ω k) := by
      rw [shellSize, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
        ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact le_iSup₂ (f := fun x (_ : x ∈ U) ↦ ENNReal.ofReal (shellWeight k (ω k) x)) x hx
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (transferShellSize_ne_top γ k hUb (ω k))) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _)] at h2
    exact (le_max_left _ _).trans ((ENNReal.toReal_ofReal' ..).symm.le.trans h2)
  have hsum : ∑ k ∈ I, M k ≤ T := by
    rw [hT, transferShellSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Int.cast_le.2 (Finset.mem_Ioc.1 hk).2) hγ)
  -- the two derivatives of the band
  have hb : ∀ x ∈ U,
      (3 : ℝ) ^ i * ShellField.matrixDerivativeNorm (fderiv ℝ (shellBand ω i l) x) ≤ T ∧
        (3 : ℝ) ^ (2 * i) * ShellField.matrixSecondDerivativeNorm
          (fderiv ℝ (fderiv ℝ (shellBand ω i l)) x) ≤ T := by
    rcases shellBand_eq_sum ω hil with ⟨-, hK⟩ | hK
    swap
    · have h0 : shellBand ω i l = fun _ ↦ 0 := funext hK
      have hn : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
        le_antisymm Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le
          (ShellField.matrixDerivativeNorm_nonneg _)
      have hn2 : ShellField.matrixSecondDerivativeNorm
          (0 : Vec d →L[ℝ] ShellField.MatrixDerivative d) = 0 :=
        le_antisymm Algsuperdiff.Section3.Provider.Stream.matrixSecondDerivativeNorm_zero_le
          (ShellField.matrixSecondDerivativeNorm_nonneg _)
      have h1 : fderiv ℝ (shellBand ω i l) = fun _ ↦ 0 := by
        rw [h0]
        exact funext fun x ↦ fderiv_const_apply _
      have h2 : ∀ x, fderiv ℝ (fderiv ℝ (shellBand ω i l)) x = 0 := fun x ↦ by
        rw [h1]
        exact fderiv_const_apply _
      intro x _
      erw [h2, h1]
      change (3 : ℝ) ^ i * ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) ≤ T ∧
        (3 : ℝ) ^ (2 * i) * ShellField.matrixSecondDerivativeNorm
          (0 : Vec d →L[ℝ] ShellField.MatrixDerivative d) ≤ T
      rw [hn, hn2, mul_zero, mul_zero]
      exact ⟨hT0, hT0⟩
    have h0 : shellBand ω i l = fun x ↦ ∑ k ∈ I, ω k x := funext hK
    have hD : ∀ x : Vec d, HasFDerivAt (shellBand ω i l)
        (∑ k ∈ I, ShellField.deriv (ω k) x) x := fun x ↦ by
      rw [h0]
      exact HasFDerivAt.fun_sum fun k _ ↦ (ω k).hasFDerivAt x
    have hH : ∀ x : Vec d, HasFDerivAt (fun x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x)
        (∑ k ∈ I, ShellField.secondDeriv (ω k) x) x := fun x ↦
      HasFDerivAt.fun_sum fun k _ ↦ (ω k).deriv_hasFDerivAt x
    intro x hx
    have e1 : fderiv ℝ (shellBand ω i l) = fun x ↦ ∑ k ∈ I, ShellField.deriv (ω k) x :=
      funext fun x ↦ (hD x).fderiv
    have e2 : fderiv ℝ (fderiv ℝ (shellBand ω i l)) x =
        ∑ k ∈ I, ShellField.secondDeriv (ω k) x := by
      rw [e1]
      exact (hH x).fderiv
    erw [e2, e1]
    have hterm : ∀ k ∈ I,
        (3 : ℝ) ^ i * ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) x) ≤ M k ∧
          (3 : ℝ) ^ (2 * i) *
              ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x) ≤ M k := by
      intro k hk
      have hik : i ≤ k := (Finset.mem_Ioc.1 hk).1.le
      have h1 := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv (ω k) x)
      have h2 := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv (ω k) x)
      have h3 : 0 ≤ matrixOperatorNorm (ω k x) := matrixOperatorNorm_nonneg _
      have hw := hweight k x hx
      unfold shellWeight at hw
      have h4 : 0 ≤ (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) x) :=
        mul_nonneg (zpow_nonneg zero_le_three _) h1
      have h5 : 0 ≤ (3 : ℝ) ^ (2 * k) *
          ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x) :=
        mul_nonneg (zpow_nonneg zero_le_three _) h2
      have h6 := mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hik) h1
      have h7 := mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show 2 * i ≤ 2 * k by lia)) h2
      exact ⟨by linarith only [hw, h3, h5, h6], by linarith only [hw, h3, h4, h7]⟩
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left (Finset.le_sum_of_subadditive
        ShellField.matrixDerivativeNorm
        Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le
        ShellField.matrixDerivativeNorm_add_le I fun k ↦ ShellField.deriv (ω k) x)
        (zpow_nonneg zero_le_three _)) ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k hk ↦ (hterm k hk).1).trans hsum
    · refine le_trans (mul_le_mul_of_nonneg_left (Finset.le_sum_of_subadditive
        ShellField.matrixSecondDerivativeNorm
        Algsuperdiff.Section3.Provider.Stream.matrixSecondDerivativeNorm_zero_le
        ShellField.matrixSecondDerivativeNorm_add_le I fun k ↦ ShellField.secondDeriv (ω k) x)
        (zpow_nonneg zero_le_three _)) ?_
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k hk ↦ (hterm k hk).2).trans hsum
  have hess : ∀ (e : ℤ) (f : Vec d → ℝ), (∀ x ∈ U, (3 : ℝ) ^ e * f x ≤ T) →
      ENNReal.ofReal ((3 : ℝ) ^ e) *
        essSup (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict U) ≤ ENNReal.ofReal T := by
    intro e f hf
    have h3 : (0 : ℝ) < (3 : ℝ) ^ e := zpow_pos three_pos _
    have h1 : essSup (fun x ↦ ENNReal.ofReal (f x)) (volume.restrict U) ≤
        ENNReal.ofReal (T / (3 : ℝ) ^ e) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀' h3]
      exact hf x hx
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul h3.le, mul_div_cancel₀ _ h3.ne']
  have e2 : σ⁻¹ * (2 * (3 : ℝ) ^ (γ * (l : ℝ)) * transferShellSum γ i l U ω) =
      σ⁻¹ * (T + T) := by
    rw [hT]
    ring
  rw [e2, ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_add hT0 hT0, skewSize]
  refine mul_le_mul_right (add_le_add ?_ ?_) _
  · refine hess i _ fun x hx ↦ ?_
    rw [Algsuperdiff.Section3.Provider.BadEvents.frozen_matrixDerivativeNorm_eq]
    exact (hb x hx).1
  · refine hess (2 * i) _ fun x hx ↦ ?_
    rw [Algsuperdiff.Section3.Provider.BadEvents.frozen_matrixSecondDerivativeNorm_eq]
    exact (hb x hx).2

/-- `X ≤ C (1 + E + B)² (E + B)` for the cube `Q = R(x + □_i)`, with `E = ℰ_s(Q;a_i,σ)` and
`B` the bound of the size of `k_l - k_i` (`08:455`). -/
theorem exists_homogErrorS_subtracted_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ∀ (σ γ : ℝ), 0 < σ → 0 ≤ γ → ∀ i l : ℤ, i ≤ l →
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (ω : ℤ → ShellField d),
      let E := homogErrorS (1 / 32) R x i (coeffField ν i ω).toFun σ
      let B := σ⁻¹ * (2 * (3 : ℝ) ^ (γ * (l : ℝ)) *
        transferShellSum γ i l (rotCube R x i) ω)
      homogErrorS (1 / 32) R x i (fun y ↦ coeffField ν l ω y -
          volumeAverageMat (rotCube R x i) (shellBand ω i l)) σ ≤
        C * (1 + E + B) ^ 2 * (E + B) := by
  obtain ⟨C, hC, hmain⟩ := familyError_add_smooth_skew_le (d := d) hd (Real.sqrt d)
  refine ⟨C * (1 / 32 : ℝ)⁻¹, mul_pos hC (by norm_num), ?_⟩
  intro ν hν σ γ hσ hγ i l hil R hR x ω E B
  set Q := rotCube R x i with hQ
  have hQd := isOpenBoundedConvexDomain_rotCube hR x i
  have hQdom := rotCube_isDomain hR x i
  have hvol : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos (hQd.1.measure_pos volume hQdom.2.2).ne' hQdom.2.1.measure_lt_top.ne
  have hdiam : ∀ y ∈ Q, ∀ z ∈ Q, vecNorm (y - z) ≤ Real.sqrt d * (3 : ℝ) ^ i := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [show matVecMul R p - matVecMul R q = matVecMul R (p - q) from
      (Matrix.mulVec_sub R p q).symm, vecNorm_matVecMul_orthogonal hR]
    refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (zpow_nonneg zero_le_three _))).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have h : ∀ k, |(p - q) k| ≤ (3 : ℝ) ^ i := fun k ↦ by
      have h1 := rootNear_mem_cube_iff.1 hp k
      have h2 := rootNear_mem_cube_iff.1 hq k
      have h3 := abs_sub_le (p k) (x k) (q k)
      rw [abs_sub_comm (x k)] at h3
      rw [Pi.sub_apply]
      linarith only [h1, h2, h3]
    calc vecNormSq (p - q) = ∑ k, |(p - q) k| ^ 2 := by
          change ∑ k, (p - q) k * (p - q) k = _
          exact Finset.sum_congr rfl fun k _ ↦ by rw [sq_abs, pow_two]
      _ ≤ ∑ _k : Fin d, ((3 : ℝ) ^ i) ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (h k) 2
      _ = d * ((3 : ℝ) ^ i) ^ 2 := by simp
  have ha : IsUniformlyElliptic Q (coeffField ν i ω).toFun :=
    coeffField_isUniformlyElliptic hν i ω hQd.isBoundedDomain.isBounded
  set K := shellBand ω i l with hKdef
  have hKeq : K = fun y ↦ (coeffField ν l ω y - coeffField ν i ω y : Mat d) := funext fun y ↦ by
    rw [coeffField_eq_add_shellBand ν ω i l y, add_sub_cancel_left]
  have hK : IsSkewW2Infty Q K := by
    rw [hKeq]
    exact rootNear_isSkewW2Infty ν l i ω hQd.2.2 hQdom.2.1
  have hA : IsWeightedFamily (subcubeFamily R x i) (scaleWeight (1 / 32) i) := by
    set V : Window d := ⟨1, 0, i, 0, funext fun _ ↦ by simp⟩ with hV
    have hw : scaleWeight (1 / 32) i = V.errorWeight .cor (1 / 32) := rfl
    have hsum := V.errorWeight_summable .cor (s := 1 / 32) (by norm_num) le_rfl
    rw [← hw] at hsum
    refine ⟨⟨i, fun k hk ↦ ⟨ite_eq_right (not_le.2 hk), ite_eq_right (not_le.2 hk)⟩⟩,
      fun k ↦ ?_, fun k P hP ↦ ?_, hsum.1, hsum.2.1⟩
    · unfold subcubeFamily
      split_ifs with hk
      · exact finite_triadicSubcubes R x hk
      · exact Set.finite_empty
    · unfold subcubeFamily at hP
      split_ifs at hP
      · obtain ⟨z, -, rfl⟩ := hP
        exact ⟨R, hR, _, rfl⟩
      · exact absurd hP (Set.notMem_empty _)
  have htop : ∀ k > i + 2, subcubeFamily R x i k = ∅ := fun k hk ↦
    ite_eq_right (by lia)
  have hwt : ∀ k, (subcubeFamily R x i k).Nonempty → scaleWeight (1 / 32) i k =
      (1 - (3 : ℝ) ^ (-(2 * (1 / 32 : ℝ)))) *
        (3 : ℝ) ^ (-(2 * (1 / 32 : ℝ)) * ((i - k : ℤ) : ℝ)) := fun k hk ↦ by
    have hki : k ≤ i := by
      by_contra h
      rw [subcubeFamily, ite_eq_right h] at hk
      exact Set.not_nonempty_empty hk
    exact ite_eq_left hki
  have hsub : ∀ k, ∀ P ∈ subcubeFamily R x i k, P ⊆ Q := fun k P hP ↦ by
    unfold subcubeFamily at hP
    split_ifs at hP with hk
    · exact subset_of_mem_triadicSubcubes hk hP
    · exact absurd hP (Set.notMem_empty _)
  have key := (hmain (l := i) (s := 1 / 32) (σ := σ) (by norm_num) le_rfl hσ hQd.1
    hQd.isBoundedDomain.isBounded hQd.2.2 hdiam hQd.1.measurableSet hvol (Set.Subset.refl Q) hA
    (isSubdivisionClosed_subcubeFamily hR x i) htop hwt hsub ha hK).2
  have hE : familyError (subcubeFamily R x i) (scaleWeight (1 / 32) i)
      (coeffField ν i ω).toFun σ = E :=
    (homogErrorS_eq_familyError hR ha (by norm_num) hσ).symm
  have hfield : (fun y ↦ (coeffField ν i ω).toFun y + (K y - volumeAverageMat Q K)) =
      fun y ↦ (coeffField ν l ω y - volumeAverageMat Q K : Mat d) := funext fun y ↦ by
    rw [coeffField_eq_add_shellBand ν ω i l y, add_sub_assoc]
  have hc := continuous_symm_subtractedField ν l i hQd.1.measurableSet ω
  have hb : IsUniformlyElliptic Q
      (fun y ↦ (coeffField ν l ω y - volumeAverageMat Q K : Mat d)) :=
    isUniformlyElliptic_rotCube_of_continuousOn hR hν hc.1.continuousOn fun y _ ↦ hc.2 y
  rw [hfield, hE, ← homogErrorS_eq_familyError hR hb (by norm_num) hσ] at key
  have hB0 : 0 ≤ B := mul_nonneg (inv_nonneg.2 hσ.le) (mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg zero_le_three _)) (transferShellSum_nonneg _ _ _ _ _))
  have hsize : (skewSize σ i Q K).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB0 (skewSize_shellBand_le hσ hγ hil hQd.1
      hQd.isBoundedDomain.isBounded ω)
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hs0 : 0 ≤ (skewSize σ i Q K).toReal := ENNReal.toReal_nonneg
  refine key.trans ?_
  have h1 : 0 ≤ C * (1 / 32 : ℝ)⁻¹ := mul_nonneg hC.le (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (add_nonneg zero_le_one hE0) hs0) (add_le_add le_rfl hsize) 2) h1)
    (add_le_add le_rfl hsize) (add_nonneg hE0 hs0) (mul_nonneg h1 (sq_nonneg _))

end AnomalousScaling.Weighted
