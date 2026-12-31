module

public import QuenchedIntermittency.Separation.Background.Errors.Good
public import QuenchedIntermittency.Separation.Growth.Errors.Amplitude
public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import QuenchedIntermittency.Separation.DirField.Strain
import QuenchedIntermittency.Separation.Growth.Errors.Steps
import QuenchedIntermittency.Separation.Growth.Errors.Active
import QuenchedIntermittency.Separation.Growth.Induction.Cone
import QuenchedIntermittency.Separation.Growth.Induction.Constants
import QuenchedIntermittency.Separation.Growth.Induction.Descent
import QuenchedIntermittency.Separation.Growth.Induction.StepBudget
import QuenchedIntermittency.Separation.Growth.Induction.Top
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The shifted-shell induction

Proposition 10.3, Steps 3–4. The error in the descent is that of the
centered shifted field on each cube. The constants for the descent and
the strain are fixed before the observation radius is chosen.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.Separation

private theorem qigrowB_gap_entry {d : ℕ} [NeZero d] {η α E : ℝ} {D : Mat d}
    {ξ ξb : Vec d} (hα : 0 < α) (hη : 0 ≤ η) (hD : η * matrixOperatorNorm D ≤ 1)
    (he : vecNorm (basisVec (0 : Fin d)) = 1)
    (hcone : vecNorm (ξ - α • basisVec 0) ≤ α / 4)
    (hfit : vecNorm (ξb - (ξ + η • matVecMul D ξ)) + E ≤ α) :
    vecNorm ξb + E ≤ 4 * α := by
  have hξ := chain_vecNorm_add_le (ξ - α • basisVec 0) (α • basisVec 0)
  rw [sub_add_cancel, chain_vecNorm_smul, abs_of_pos hα, he, mul_one] at hξ
  have hηD : vecNorm (η • matVecMul D ξ) ≤ vecNorm ξ := by
    rw [chain_vecNorm_smul, abs_of_nonneg hη]
    exact (mul_le_mul_of_nonneg_left (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm D ξ) hη).trans
      ((mul_assoc ..).ge.trans (mul_le_of_le_one_left (vecNorm_nonneg _) hD))
  let P := ξ + η • matVecMul D ξ
  have hP := chain_vecNorm_add_le ξ (η • matVecMul D ξ)
  have hb := chain_vecNorm_add_le (ξb - P) P
  rw [sub_add_cancel] at hb
  change vecNorm P ≤ _ at hP
  change vecNorm (ξb - P) + E ≤ α at hfit
  linarith only [hfit, hξ, hcone, hηD, hP, hb, hα]

private theorem qigrowB_molecular_fixed_clock {κ γ C A : ℝ} (hκ : 2 / 3 < κ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hC : 0 ≤ C)
    (hA : A ≤ C / (blockLength κ γ : ℝ)) :
    A ≤ (2 * C) / (blockLength 1 γ : ℝ) := by
  let z := |Real.logb 3 γ|
  have hz : 0 < z := abs_pos.mpr (Real.logb_neg (by norm_num) hγ hγ₁).ne
  have hκ₀ : 0 < κ := by linarith only [hκ]
  have hpos : (0 : ℝ) < (blockLength κ γ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr (mul_pos hκ₀ hz)).trans_lt' (by norm_num : (0 : ℤ) < 1)
  have h1 : (0 : ℝ) < (blockLength 1 γ : ℝ) := by
    exact_mod_cast (Int.one_le_ceil_iff.mpr (mul_pos one_pos hz)).trans_lt' (by norm_num : (0 : ℤ) < 1)
  have hle : (blockLength 1 γ : ℝ) ≤ 2 * (blockLength κ γ : ℝ) := by
    have hh : κ * z ≤ (blockLength κ γ : ℝ) := Int.le_ceil _
    have hz' := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * κ by linarith only [hκ]) hz.le
    have hh₂ : blockLength 1 γ ≤ 2 * blockLength κ γ := by
      change ⌈1 * z⌉ ≤ _
      rw [Int.ceil_le, Int.cast_mul, Int.cast_ofNat]
      linarith only [hh, hz']
    exact_mod_cast hh₂
  apply hA.trans
  apply (le_div_iff₀ h1).2
  calc
    _ ≤ (C / (blockLength κ γ : ℝ)) * (2 * (blockLength κ γ : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (div_nonneg hC hpos.le)
    _ = 2 * C := by field_simp

/-- On the good background of Lemma 10.1, the common Cameron–Martin shift
gives the cone, relative excess and longitudinal growth at every observation
in Proposition 10.3, Steps 3–4. The threshold may depend on the molecular bound. -/
theorem qigrowB_shifted_induction_of_background (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar cG T Cf : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hcG : 0 < cG) (hT : 1 ≤ T) (hCf : 0 < Cf) (rstar : ℕ) :
    ∃ (c δ : ℝ) (r₀ L J Ds : ℤ) (Kmin : ℝ)
      (_hr₀ : 0 < r₀) (_hL : r₀ + 3 ≤ L) (_hJ : 2 ≤ J),
      0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ (rstar : ℤ) ≤ r₀ ∧ 0 < Ds ∧ 1 ≤ Kmin ∧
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
        ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → (∀ i ≤ m + qibDs d, QibYBound M ω T n i) →
        let X := K * Real.sqrt γ
        let S := qigrowA_count n m L Ds
        let I := qigrowA_prefix n m L Ds S
        X ≤ 1 / 10 ∧
        (∀ r, n ≤ r → r ≤ m → qigrowA_error M ω m r γ f K I ≤ 1 / 4) ∧
        ∀ (u : H1Function (cube (0 : Vec d) m)),
        IsDivFormWeakSolutionOn (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x)
          (cube 0 m) u 0 →
        (∃ w : H10Function (cube (0 : Vec d) m),
          w.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) m)]
            fun x ↦ u.toFun x - vecDot (basisVec 0) x) →
        ∀ (j : ℤ), 0 ≤ j → j ≤ S →
        let l := qigrowA_index n m L Ds j + L
        ∃ (hL : MemScalarL2 (cube (0 : Vec d) l) u.toFun),
          let ξ := affineSlope (cube 0 l) (cube_isDomain 0 l) (hL.toLp u.toFun)
          let a := ξ 0
          (9 / 10 : ℝ) * Real.exp (c * X * ((S : ℝ) - j)) ≤ a ∧
          0 < a ∧ vecNorm (ξ - a • basisVec 0) ≤ a / 4 ∧
          affineExcessScaled (l + 2) (cube 0 (l + 2)) u.toFun / a ≤ δ * X := by
  obtain ⟨kstar, εstar, Cstep, hkstar, hεstar, hCstep, hDesc⟩ := qigrowB_descent d
  obtain ⟨C, hC, hDesc⟩ := hDesc 4 (by norm_num)
  obtain ⟨Ctop, hCtop, hTop⟩ := qigrowB_top d hd
  obtain ⟨A, Cfar, hA, hFar, hSteps⟩ := qigrowA_steps_one_two (κ := 1) (cG := cG) d hd hc (by norm_num) hT hCf
  obtain ⟨C₀, Cb, hC₀, hCb, hBudget⟩ := qigrowB_step_budget (d := d) A C Cfar Ctop hA hC hFar.le hCtop
  let lamG := qidirB_lambdaG d cG
  let Dstr := qidirB_strain d cG
  let q := cstar ^ (-(1 / 2 : ℝ))
  let cₗ := lamG * ((1 / 2 : ℝ) * q)
  let δ := min 1 (cₗ / (32 * C₀))
  let ε := min (δ / 8) (cₗ / 32)
  let Q := 2 * q * max lamG (matrixOperatorNorm Dstr)
  have hLam : 0 < lamG := by
    dsimp only [lamG, qidirB_lambdaG]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hc.1 _
  have hcₗ : 0 < cₗ := by dsimp only [cₗ]; positivity
  have hδ : 0 < δ := lt_min one_pos (by have := one_pos.trans_le hC₀; positivity)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hQ : 0 < Q := by
    have := hLam.trans_le (le_max_left lamG (matrixOperatorNorm Dstr))
    dsimp only [Q]
    positivity
  obtain ⟨r₀, hr, _, hScales⟩ :=
    qigrowB_choose_scales d hd (max 1 rstar) kstar C₀ Cb ε Q hC₀ hCb hε hQ
  have hr₀ : 0 < r₀ := by
    have : (1 : ℤ) ≤ ((max 1 rstar : ℕ) : ℤ) := by exact_mod_cast le_max_left 1 rstar
    omega
  have hrstar : (rstar : ℤ) ≤ r₀ := (Int.ofNat_le.mpr (le_max_right ..)).trans hr
  let A₀ := r₀ + 2 + ⌈Real.logb 3 (20 + 20 * Real.sqrt (d : ℝ))⌉
  have hcceil : (0 : ℤ) ≤ ⌈Real.logb 3 (20 + 20 * Real.sqrt (d : ℝ))⌉ :=
    Int.ceil_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) (by linarith [Real.sqrt_nonneg (d : ℝ)]))
  have hA₀ : r₀ + 2 ≤ A₀ := by dsimp only [A₀]; omega
  have hcast : (A₀.toNat : ℤ) = A₀ := Int.toNat_of_nonneg (by omega)
  have hcastR : (A₀.toNat : ℝ) = (A₀ : ℝ) := by exact_mod_cast hcast
  obtain ⟨Ca, Cn, Cs, hCa, hCn, hCs, hSteps⟩ :=
    hSteps r₀ hr₀.le A₀.toNat (by rw [hcast]; exact hA₀)
  let near := max C Ctop * Cn
  have hnear : 0 ≤ near := mul_nonneg (zero_le_one.trans (hC.trans (le_max_left ..))) hCn.le
  obtain ⟨L, hL, _, _, J, hJ, _, hScales⟩ := hScales near hnear
  obtain ⟨CJ, hCJ, hSteps⟩ := hSteps L J (by rw [hcast]; omega) (by omega) hJ
  let jcost := (1 + C) * CJ ^ 2 * max 1 Cn
  have hjcost : 0 < jcost := by
    have := one_pos.trans_le hC
    have := one_pos.trans_le (le_max_left 1 Cn)
    dsimp only [jcost]
    positivity
  obtain ⟨Ds, hDs, hspace, hgate, hg, hcontract, _, hScales⟩ := hScales Ca jcost hCa.le hjcost
  obtain ⟨CD, KA, hCD, hKA, hSteps⟩ := hSteps Ds hDs (by omega) hgate
  let depth := (max C Ctop + (1 + C) * CJ ^ 2) * CD
  have hdepth₀ : 0 < depth := by
    have := one_pos.trans_le (hC.trans (le_max_left C Ctop))
    have := one_pos.trans_le hC
    dsimp only [depth]
    positivity
  obtain ⟨KB, hKB, _, _, hScales⟩ := hScales depth hdepth₀
  let Kmin := max KA KB
  refine ⟨cₗ / 4, δ, r₀, L, J, Ds, Kmin, hr₀, by omega, hJ, by positivity, hδ, min_le_left ..,
    hrstar, hDs, hKA.trans (le_max_left ..), ?_⟩
  intro K hK Cmol hmol κ hκ
  have hK₁ : 1 ≤ K := hKA.trans ((le_max_left ..).trans hK)
  have hK₀ : 0 < K := one_pos.trans_le hK₁
  obtain ⟨γA, hγA, hSteps⟩ :=
    hSteps K ((le_max_left ..).trans hK) (2 * Cmol) (mul_nonneg two_pos.le hmol)
  let p := (3 : ℝ) ^ (-(1 / 64 : ℝ) * (Ds : ℝ))
  let v := (3 : ℝ) ^ (-(Ds : ℝ) / 2)
  let jdec := (3 : ℝ) ^ (-(J : ℝ) / 2)
  let ldec := (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - A₀))
  let ϖ := (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) +
    ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J))
  have hϖ : 0 ≤ ϖ := by dsimp only [ϖ]; positivity
  let F := A + A * ϖ + CJ ^ 2 * (CD + Cn * p + 1 + v)
  let G := CD + Cn * ldec + Cfar * jdec
  let s := min εstar (1 / 4)
  have hs : 0 < s := lt_min hεstar.1 (by norm_num)
  let U := max 1 (max F (max (Cstep * G) ((CD + Cs) / s)))
  have hU : 0 < U := one_pos.trans_le (le_max_left ..)
  obtain ⟨γK, hγK, hγbar, hScales⟩ := hScales K ((le_max_right ..).trans hK)
    (min γA (min ((U * K)⁻¹ ^ 2) (1 / 4))) (lt_min hγA (lt_min (by positivity) (by norm_num)))
  have hγK₁ : γK ≤ 1 / 4 :=
    hγbar.trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨γK, hγK, hγK₁, ?_⟩
  intro γ hγ hγK' M hM hRot f hsupp hf hw
  have hSteps := hSteps γ hγ (hγK'.trans (hγbar.trans (min_le_left ..))) M hM hRot f hsupp hf hw
  intro n m hdepth hmol' ω hω hY X S I
  have hγ₁ : γ < 1 := (hγK'.trans hγK₁).trans_lt (by norm_num)
  have hmol₁ := qigrowB_molecular_fixed_clock hκ.1 hγ hγ₁ hmol hmol'
  obtain ⟨hX, hQX, _, hR⟩ := hScales γ hγ hγK'
  have hX₀ : 0 ≤ X := mul_nonneg hK₀.le (Real.sqrt_nonneg _)
  have hX₁ : X ≤ 1 := hX.trans (by norm_num)
  have hroot : Real.sqrt γ ≤ X := le_mul_of_one_le_left (Real.sqrt_nonneg _) hK₁
  have hUX : U * X ≤ 1 := by
    have hh := Real.sqrt_le_sqrt (hγK'.trans (hγbar.trans ((min_le_right ..).trans (min_le_left ..))))
    rw [Real.sqrt_sq (by positivity : 0 ≤ (U * K)⁻¹)] at hh
    change U * (K * Real.sqrt γ) ≤ 1
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hUbound (x : ℝ) (hx : x ≤ max F (max (Cstep * G) ((CD + Cs) / s))) : x * X ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hx.trans (le_max_right ..)) hX₀).trans hUX
  let e (r : ℤ) := qigrowA_error M ω m r γ f K I
  obtain ⟨hfull, htop, hSteps⟩ := hSteps n m hdepth hmol₁ ω hω hY
  have hsmall : ∀ r, n ≤ r → r ≤ m → e r ≤ s := by
    intro r hnr hrm
    refine (hfull r hnr hrm).trans ?_
    have h := hUbound ((CD + Cs) / s) ((le_max_right ..).trans (le_max_right ..))
    calc
      CD * Real.sqrt γ + Cs * X ≤ (CD + Cs) * X := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hroot hCD.le) le_rfl
      _ ≤ s := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs, one_mul] at h
        exact h
  refine ⟨hX, fun r hn hr ↦ (hsmall r hn hr).trans (min_le_right ..), ?_⟩
  intro u hu hbc
  let R := Cb * (ϖ + jdec) + near * ldec + jcost * (p + v + X) + depth / K
  have hR' : R ≤ ε := by
    dsimp only [R]
    dsimp only at hR
    have hϖ' : ϖ = (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) +
        (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) +
        (1 + (J : ℝ)) * (3 : ℝ) ^ (-J) := by
      dsimp only [ϖ]
      ac_rfl
    rw [hϖ', ← Real.rpow_intCast, Int.cast_neg]
    exact hR
  have he₁ : vecNorm (basisVec (0 : Fin d)) = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]
  obtain ⟨hS, hn₀, _, hm⟩ := qigrowA_endpoints hDs hdepth
  let k := qigrowA_index n m L Ds
  change 1 ≤ S at hS
  change n ≤ k 0 at hn₀
  change k S + L + 2 = m at hm
  let g := Ds - L - J - 2
  have hg₀ : 0 ≤ g := by dsimp only [g]; omega
  have hmono := (qigrowA_index_strictMono n m L hDs).monotone
  have hnm : n ≤ m := by omega
  have hdom (j : ℤ) (hj : j ≤ S) : k j + L + 2 ≤ m := by
    have : k j ≤ k S := hmono hj
    omega
  let fit (r : ℤ) (hr : r ≤ m) :=
    affineSlope (cube 0 r) (cube_isDomain 0 r)
      ((u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 hr) le_rfl)).toLp u.toFun)
  have fit_congr {r t : ℤ} (hr : r ≤ m) (ht : t ≤ m) (h : r = t) :
      fit r hr = fit t ht := by subst t; rfl
  let ex (r : ℤ) := affineExcessScaled r (cube 0 r) u.toFun
  let SN := S.toNat
  have hSN : (SN : ℤ) = S := Int.toNat_of_nonneg (by omega)
  let obs (j : ℕ) := k (min j SN : ℕ) + L
  have hobs (j : ℕ) : obs j + 2 ≤ m :=
    hdom _ (by have := min_le_right j SN; omega)
  have hobs_le (j : ℕ) : obs j ≤ m := by have := hobs j; omega
  let ξ (j : ℕ) := fit (obs j) (hobs_le j)
  let E (j : ℕ) := ex (obs j + 2)
  let η (j : ℕ) := K * (3 : ℝ) ^ (γ * (k (j : ℤ) : ℝ)) / sigmaBar M (obs j)
  have hηbounds (j : ℕ) (hj : j < SN) :
      (1 / 2 : ℝ) * q * X ≤ η (j + 1) ∧ η (j + 1) ≤ 2 * q * X := by
    have hj₁ : (j : ℤ) + 1 ≤ S := by omega
    simpa only [η, obs, min_eq_left (show j + 1 ≤ SN by omega), Nat.cast_add, Nat.cast_one, add_comm L] using
      (hSteps ((j : ℤ) + 1) (by omega) hj₁).2.1
  have hη (j : ℕ) (hj : j < SN) :
      cₗ * X ≤ lamG * η (j + 1) ∧ lamG * η (j + 1) ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := hηbounds j hj
    refine ⟨?_, ?_⟩
    · simpa only [cₗ, mul_assoc] using mul_le_mul_of_nonneg_left hlo hLam.le
    · refine (mul_le_mul_of_nonneg_left hhi hLam.le).trans (le_trans ?_ hQX)
      change lamG * (2 * q * X) ≤ 2 * q * max lamG (matrixOperatorNorm Dstr) * X
      calc
        _ = 2 * q * lamG * X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) hX₀
  let B (x : Vec d) := qibTilde M.nu ω m (m - 2) x + qigrowA_shiftSum γ f K I x
  have hfields := qigrowA_active_fields M ω m (m - 2) (by omega) γ K f I u hu
  dsimp only at hfields
  obtain ⟨hBell, huB, hsym, hcent⟩ := hfields
  have hB : IsUniformlyElliptic (cube 0 m) B := by
    simpa only [sub_add_cancel] using hBell
  have huB' : IsDivFormWeakSolutionOn B (cube 0 m) u 0 := by
    rw [isDivFormWeakSolutionOn_def] at huB ⊢
    change ∀ φ : H10Function (cube (0 : Vec d) (m - 2 + 2)),
      (∫ x in cube (0 : Vec d) (m - 2 + 2), vecDot (matVecMul (B x) (u.grad x)) (φ.grad x)) =
        -∫ x in cube (0 : Vec d) (m - 2 + 2), vecDot ((0 : Vec d → Vec d) x) (φ.grad x) at huB
    rwa [sub_add_cancel] at huB
  have hcenter (r : ℤ) : r ≤ m → ∃ H : Mat d, matTranspose H = -H ∧
      homogErrorS (1 / 64) 1 0 r (fun x ↦ B x - H) (sigmaBar M r) = e r := hcent r
  have hCenters (r : ℤ) : ∃ H : Mat d, matTranspose H = -H ∧
      (r ≤ m → homogErrorS (1 / 64) 1 0 r (fun x ↦ B x - H) (sigmaBar M r) = e r) := by
    by_cases hr : r ≤ m
    · obtain ⟨H, hH, he⟩ := hcenter r hr
      exact ⟨H, hH, fun _ ↦ he⟩
    · exact ⟨0, by simp [matTranspose], fun h ↦ (hr h).elim⟩
  choose H hH hErr using hCenters
  have hTopBound : vecNorm (ξ SN - basisVec 0) + E SN ≤ R * X := by
    obtain ⟨Hm, hHm, hmerr⟩ := hcenter m le_rfl
    have hneg : matTranspose (-Hm) = -(-Hm) := by
      rw [show matTranspose (-Hm) = -matTranspose Hm from Matrix.transpose_neg Hm, hHm]
    let : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
      (isBox_cube (0 : Vec d) m).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
    have hEll : IsUniformlyElliptic (cube 0 m) (fun x ↦ B x - Hm) := by
      simpa only [sub_eq_add_neg] using hB.add_constant_skew hneg
    have hfit := hTop m (fun x ↦ B x - Hm) hEll M.nu M.nu_pos
      (.of_forall fun x ↦ (symmPart_sub_const_of_skew hHm _).trans (hsym x))
      (sigmaBar M m) (Annealed.sigmaBar M m).2 (basisVec 0) he₁ u
      (isDivFormWeakSolutionOn_sub_const_of_skew hHm huB') hbc
      (hmerr.symm ▸ (hsmall m hnm le_rfl).trans (min_le_right ..))
    rw [hmerr] at hfit
    have hobsTop : obs SN = m - 2 := by simp only [obs, min_self, hSN]; omega
    have hbound : Ctop * e m ≤ R * X := by
      have htop' : e m ≤ CD * Real.sqrt γ + Cn * ldec * X := by
        change e m ≤ CD * Real.sqrt γ + Cn * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - (A₀.toNat : ℤ))) * X at htop
        rwa [hcast] at htop
      have hh := mul_le_mul_of_nonneg_left htop' hCtop.le
      have hnear' : Ctop * Cn ≤ near := mul_le_mul_of_nonneg_right (le_max_right ..) hCn.le
      have hdepth' : Ctop * CD ≤ depth := mul_le_mul_of_nonneg_right
        ((le_max_right C Ctop).trans (le_add_of_nonneg_right (by
          have := one_pos.trans_le hC
          positivity))) hCD.le
      have hquot : depth / K * X = depth * Real.sqrt γ := by dsimp only [X]; field_simp
      refine hh.trans ?_
      dsimp only [R]
      rw [add_mul, hquot]
      have hbase := mul_le_mul_of_nonneg_right hdepth' (Real.sqrt_nonneg γ)
      have hdecay := mul_le_mul_of_nonneg_right hnear' (show 0 ≤ ldec * X by positivity)
      have hbg := mul_nonneg (show 0 ≤ Cb by linarith only [hCb]) (add_nonneg hϖ (by positivity : 0 ≤ jdec))
      have hcost : 0 ≤ jcost * (p + v + X) := by positivity
      nlinarith only [hbase, hdecay, mul_nonneg hbg hX₀, mul_nonneg hcost hX₀]
    have hxTop : ξ SN = fit (m - 2) (by omega) := fit_congr (hobs_le SN) (by omega) hobsTop
    have hETop : E SN = ex m := by dsimp only [E]; rw [hobsTop, sub_add_cancel]
    rw [hxTop, hETop]
    exact hfit.trans hbound
  have hGain := qigrowB_induction hd (cG := cG) hX₀ hX hcₗ hC₀ hcontract SN ξ E η
    (fun j _ ↦ mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _))
    hη hTopBound hR'
  have hAll := hGain (by
    intro j hj hα hcone hdj
    have hj₁ : (j : ℤ) + 1 ≤ S := by omega
    have hObs : obs (j + 1) = k ((j : ℤ) + 1) + L := by
      simp only [obs, min_eq_left (show j + 1 ≤ SN by omega), Nat.cast_add, Nat.cast_one]
    have hObsPrev : obs j = k j + L := by
      simp only [obs, min_eq_left (show j ≤ SN by omega)]
    let a := k j + L + 2
    let b := -J + k ((j : ℤ) + 1)
    have hba : b - a = g := by
      dsimp only [a, b, k, g]
      rw [qigrowA_index_succ]
      omega
    have hba' : (b : ℝ) - a = g := by exact_mod_cast hba
    have ha : a ≤ m := hdom j (by omega)
    have hb : b ≤ m := by
      have := hdom ((j : ℤ) + 1) hj₁
      dsimp only [b]
      omega
    have hna : n ≤ a := by
      have : k 0 ≤ k (j : ℤ) := hmono (Int.natCast_nonneg j)
      dsimp only [a]
      omega
    let α := ξ (j + 1) 0
    let P := ξ (j + 1) + η (j + 1) • matVecMul Dstr (ξ (j + 1))
    have hα' : vecDot (basisVec 0) (ξ (j + 1)) = α := vecDot_basisVec_left _ _
    obtain ⟨hgap, _, hActive⟩ := hSteps ((j : ℤ) + 1) (by omega) hj₁
    let l := L + k ((j : ℤ) + 1)
    have hl : l + 2 ≤ m := by have := hdom ((j : ℤ) + 1) hj₁; dsimp only [l]; omega
    have hlObs : l = obs (j + 1) := by rw [hObs]; dsimp only [l]; omega
    have hlm : l ≤ m := by omega
    have hfitObs : fit l hlm = ξ (j + 1) := fit_congr hlm (hobs_le (j + 1)) hlObs
    have hexObs : ex (l + 2) = E (j + 1) := by rw [hlObs]
    have hdot : vecDot (basisVec 0) (fit l hlm) = α := by rw [hfitObs, hα']
    have hh₀ : 0 < α := hα
    obtain ⟨εj, _, hεj, hfit⟩ := hActive u hu (basisVec 0) he₁
      (show 0 < vecDot (basisVec 0) (fit l hlm) by rwa [hdot])
      (show vecNorm (fit l hlm - vecDot (basisVec 0) (fit l hlm) • basisVec 0) ≤
        vecDot (basisVec 0) (fit l hlm) / 4 by rwa [hdot, hfitObs])
      (show ex (l + 2) / vecDot (basisVec 0) (fit l hlm) ≤ X by rwa [hdot, hexObs]) hX₁
    change εj ≤ CJ * (CD * Real.sqrt γ + Cn * p * X + X ^ 2 + v * X) at hεj
    change vecNorm (fit b hb - (fit l hlm +
      (K * (3 : ℝ) ^ (γ * (k ((j : ℤ) + 1) : ℝ)) / sigmaBar M l) •
        matVecMul Dstr (fit l hlm))) + ex b ≤
      (A * (ex (l + 2) / vecDot (basisVec 0) (fit l hlm)) +
        A * X * ϖ + CJ * εj) * vecDot (basisVec 0) (fit l hlm) at hfit
    rw [hdot, hexObs, hfitObs, hlObs] at hfit
    have hActFit : vecNorm (fit b hb - P) + ex b ≤
        (A * (E (j + 1) / α) + A * X * ϖ + CJ * εj) * α := by
      simpa only [P, η, Nat.cast_add, Nat.cast_one] using hfit
    have hcost : A * (E (j + 1) / α) + A * X * ϖ + CJ * εj ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (show E (j + 1) / α ≤ X from hdj) hA.le
      have h2 := mul_le_mul_of_nonneg_left hεj hCJ.le
      have h3 := mul_le_mul_of_nonneg_left hroot (show 0 ≤ CJ ^ 2 * CD by positivity)
      have h4 := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hX₀ hX₁) (sq_nonneg CJ)
      have hF := hUbound F (le_max_left ..)
      dsimp only [F] at hF
      nlinarith only [h1, h2, h3, h4, hF]
    obtain ⟨hηlo, hηhi⟩ := hηbounds j hj
    have hηD : η (j + 1) * matrixOperatorNorm Dstr ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right hηhi (matrixOperatorNorm_nonneg _)).trans (le_trans ?_ hQX)
      change 2 * q * X * matrixOperatorNorm Dstr ≤ 2 * q * max lamG (matrixOperatorNorm Dstr) * X
      calc
        _ = 2 * q * matrixOperatorNorm Dstr * X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)) hX₀
    have hentry := qigrowB_gap_entry hh₀ ((by positivity : 0 ≤ (1 / 2 : ℝ) * q * X).trans hηlo)
      hηD he₁ hcone (hActFit.trans (mul_le_of_le_one_left hh₀.le hcost))
    have hgap₀ := hgap 0 le_rfl (by norm_num)
    have hgap₁ := hgap (1 / 4) (by norm_num) le_rfl
    simp only [neg_zero, zero_mul, Real.rpow_zero, one_mul, sub_zero, hcastR, add_sub_cancel_right] at hgap₀
    simp only [hcastR, add_sub_cancel_right] at hgap₁
    change (∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-(1 / 4 : ℝ) * ((r : ℝ) - a)) * e r) ≤
      CD * Real.sqrt γ + X * (Cn * ldec + Cfar * (3 : ℝ) ^ (-(J : ℝ) / 2 - (1 / 4 : ℝ) * ((b : ℝ) - a))) at hgap₁
    rw [hba'] at hgap₁
    have hgapSum : ∑ r ∈ Finset.Icc a b, e r ≤
        CD * Real.sqrt γ + X * (Cn * ldec + Cfar * jdec) := hgap₀
    have hsum : Cstep * ∑ r ∈ Finset.Icc a b, e r ≤ 1 := by
      have hi := mul_le_mul_of_nonneg_left hgapSum (one_pos.le.trans hCstep)
      have hd' := mul_le_mul_of_nonneg_left hroot (mul_nonneg (one_pos.le.trans hCstep) hCD.le)
      have hG := hUbound (Cstep * G) ((le_max_left ..).trans (le_max_right ..))
      dsimp only [G] at hG
      nlinarith only [hi, hd', hG]
    have hmatch (r : ℤ) (hr : r ∈ Finset.Icc a b) :
        matTranspose (H r) = -H r ∧
          homogErrorS (1 / 64) 1 0 r (fun x ↦ B x - H r) (sigmaBar M r) = e r := by
      have hrm := (Finset.mem_Icc.mp hr).2.trans hb
      exact ⟨hH r, hErr r hrm⟩
    have hdes := hDesc a b m (by omega) hb B hB (sigmaBar M)
      (fun r _ ↦ (Annealed.sigmaBar M r).2) H (fun r hr ↦ (hmatch r hr).1) u huB' α hh₀
    dsimp only at hdes
    let er (r : ℤ) := homogErrorS (1 / 64) 1 0 r (fun x ↦ B x - H r) (sigmaBar M r)
    have hsumEq : ∑ r ∈ Finset.Icc a b, er r = ∑ r ∈ Finset.Icc a b, e r :=
      Finset.sum_congr rfl fun r hr ↦ (hmatch r hr).2
    have hweightEq : (∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-(((r : ℝ) - a) / 4)) * er r) =
        ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-(((r : ℝ) - a) / 4)) * e r :=
      Finset.sum_congr rfl fun r hr ↦ congrArg (_ * ·) (hmatch r hr).2
    rw [hsumEq, hweightEq] at hdes
    obtain ⟨hslope, hEx⟩ := hdes
      (fun r hr ↦ ((hmatch r hr).2.le.trans
        (hsmall r (hna.trans (Finset.mem_Icc.mp hr).1) ((Finset.mem_Icc.mp hr).2.trans hb))).trans
          (min_le_left ..)) hsum hb ha (by omega) hentry
    have hprev : a - 2 = obs j := by dsimp only [a]; omega
    have hap : a - 2 ≤ m := by omega
    change vecNorm (fit (a - 2) hap - fit b hb) ≤ _ at hslope
    change ex a ≤ _ at hEx
    have hξprev : fit (a - 2) hap = ξ j := fit_congr hap (hobs_le j) hprev
    rw [hξprev] at hslope
    rw [hba'] at hEx
    have hw : (3 : ℝ) ^ (-(J : ℝ) / 2 - (1 / 4 : ℝ) * g) =
        jdec * (3 : ℝ) ^ (-((g : ℝ) / 4)) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    rw [hw] at hgap₁
    have hweighted : ∑ r ∈ Finset.Icc a b, (3 : ℝ) ^ (-(((r : ℝ) - a) / 4)) * e r ≤
        CD * Real.sqrt γ + X * (Cn * ldec + Cfar * (jdec * (3 : ℝ) ^ (-((g : ℝ) / 4)))) := by
      have hweight (r : ℤ) : -(1 / 4 : ℝ) * ((r : ℝ) - a) = -(((r : ℝ) - a) / 4) := by ring
      simpa only [hweight] using hgap₁
    have hbudget := hBudget Cn CJ CD hCn.le hCJ hCD.le L A₀ J Ds g
      α (E (j + 1) / α) ϖ εj K γ (ex b) (ex a) P (fit b hb) (ξ j)
      hh₀ (div_nonneg (mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)) hh₀.le)
      hϖ hK₀ hg₀ hεj hActFit
      (hslope.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgapSum hh₀.le)) (one_pos.le.trans hC)))
      (hEx.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hweighted hh₀.le)) (one_pos.le.trans hC)))
    have hexprev : ex a = E j := by dsimp only [a, E]; rw [hObsPrev]
    simpa only [hexprev, R] using And.intro hbudget.1 hbudget.2.1)
  intro j hj hjS l
  let t := j.toNat
  have ht : (t : ℤ) = j := Int.toNat_of_nonneg hj
  have htS : t ≤ SN := by omega
  have hobsj : obs t = l := by simp only [obs, min_eq_left htS, ht, l, k]
  have hsub : l ≤ m := by have := hobs t; omega
  refine ⟨u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 hsub) le_rfl), ?_⟩
  have hcount : ((SN - t : ℕ) : ℝ) = (S : ℝ) - j := by
    rw [Nat.cast_sub htS]
    exact_mod_cast (show (SN : ℤ) - (t : ℤ) = S - j by rw [hSN, ht])
  have hr := hAll t htS
  rw [hcount] at hr
  have hξt : ξ t = fit l hsub := fit_congr (hobs_le t) hsub hobsj
  have hEt : E t = ex (l + 2) := by dsimp only [E]; rw [hobsj]
  have hExp : cₗ * X * ((S : ℝ) - j) / 4 = cₗ / 4 * X * ((S : ℝ) - j) := by ring
  simpa only [hξt, hEt, hExp, fit, ex] using hr

end QuenchedIntermittency.Separation
