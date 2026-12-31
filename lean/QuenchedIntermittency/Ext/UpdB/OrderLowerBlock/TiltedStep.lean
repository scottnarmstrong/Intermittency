module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockBounds
public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.LocalStability.Modified34.Cube
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.ShellBand
import IntermittentField.Propagation.Law.Scales
import IntermittentField.Second.Dirichlet.Skew
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockErrors
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockPassage
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.BlockResponses
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Thresholds
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.TiltBounds
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.ShellDrift

/-! # One tilted block

Section 11, Step 6e, (e.ord6.step) (`12-order.tex:322–346`): for a sample with the bounds of Step 6d, the
slope of a solution for the field `a_0` is multiplied over the block `j` by `Id + η̄_j 𝐃^{(K)}`, up to the
excess and an error `κ x_*`. Both observations are read on the cubes `W_j^+ = □_{l_j + 2}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Decay
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField
open QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

variable {d : ℕ}

open scoped Matrix.Norms.Elementwise in
private theorem centredSum_regular (I : Finset ℤ) (ω m : ℤ → ShellField d) (i j : Fin d) :
    ContDiff ℝ 2 fun y ↦ (∑ k ∈ I, (ω k y - m k y)) i j :=
  sodir_entry_contDiff (n := 2)
    (ContDiff.sum fun k _ ↦ (ω k).contDiff_two.sub (m k).contDiff_two) i j

open scoped Matrix.Norms.Elementwise in
private theorem shellSum_regular (I : Finset ℤ) (ω : ℤ → ShellField d) (i j : Fin d) :
    ContDiff ℝ 2 fun y ↦ (∑ k ∈ I, ω k y) i j :=
  sodir_entry_contDiff (n := 2) (ContDiff.sum fun k _ ↦ (ω k).contDiff_two) i j

/-- The sums of the defects of the responses, from the bounds in the coordinate directions. -/
private theorem defects_le [NeZero d] {l v : ℤ} {t : ℝ} {T : Mat d}
    {ψa ψb : Fin d → H10Function (cube (0 : Vec d) l)}
    (h₁ : ∀ i, cubeOscillation (cube (0 : Vec d) l) l (ψa i).toH1Function.toFun ≤ t)
    (h₂ : ∀ i, vecNorm (cubeSlope 0 v (ψa i).toH1Function.toFun - matVecMul T (basisVec i)) +
      cubeExcess 0 v (ψa i).toH1Function.toFun ≤ t)
    (h₃ : ∀ i, cubeOscillation (cube (0 : Vec d) l) l (ψb i).toH1Function.toFun ≤ t)
    (h₄ : ∀ i, vecNorm (cubeSlope 0 v (ψb i).toH1Function.toFun) +
      cubeExcess 0 v (ψb i).toH1Function.toFun ≤ t) :
    activeDefect 0 v T (fun i ↦ (ψa i).toH1Function.toFun) +
        bufferDefect 0 v (fun i ↦ (ψb i).toH1Function.toFun) +
        innerOscillation 0 l (fun i ↦ (ψa i).toH1Function.toFun)
          (fun i ↦ (ψb i).toH1Function.toFun) ≤ 4 * d * t := by
  have hs {f : Fin d → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : ∑ i, f i ≤ d * c := by
    refine (Finset.sum_le_card_nsmul _ _ c fun i _ ↦ h i).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have k₁ : activeDefect 0 v T (fun i ↦ (ψa i).toH1Function.toFun) ≤ d * t := hs h₂
  have k₂ : bufferDefect 0 v (fun i ↦ (ψb i).toH1Function.toFun) ≤ d * t :=
    hs fun i ↦ by rw [cubeFit, one_mul]; exact h₄ i
  have k₃ : innerOscillation 0 l (fun i ↦ (ψa i).toH1Function.toFun)
      (fun i ↦ (ψb i).toH1Function.toFun) ≤ d * (2 * t) := hs fun i ↦
    (oscillation_add_le (ψa i).toH1Function.memL2 (ψb i).toH1Function.memL2).trans
      (by linarith only [h₁ i, h₃ i])
  linarith only [k₁, k₂, k₃]

/-- **One tilted block, (e.ord6.step).** The constant `C₉` and the least length `g₀` of the spacer
depend only on the dimension. For every tolerance `κ`, with the constants chosen in the order `r`,
`δ`, `(L_s, J)`, `(ε, L_hom)`, `D_sp`, `L_act`, `γ`, and for every sample `ω` with the bounds of Step 6d,
the slopes and the excesses of a solution for `a_0` on the cubes `□_{l_j+2}` and `□_{l_{j-1}+2}` satisfy
(e.ord6.step) with the error `κ x_*`, `x_* = L_act √γ`. -/
theorem exists_tilted_block_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (g₀ : ℕ) (C₉ : ℝ), 1 ≤ C₉ ∧ ∀ (cstar : ℝ), 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∀ K₁ κ : ℝ, 0 ≤ K₁ → 0 < κ →
    ∃ r₁ : ℕ, Real.sqrt d ≤ 3 ^ r₁ ∧ ∀ r : ℕ, r₁ ≤ r → ∀ C : ℝ, 1 ≤ C →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), δ ≤ δ₁ →
    ∃ o₁ : ℕ, r + 3 ≤ o₁ ∧ ∃ J₁ : ℕ, 1 ≤ J₁ ∧ ∀ outer inner : ℤ, o₁ ≤ outer → J₁ ≤ inner →
    ∀ T : ℝ, 1 ≤ T → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ D₁ : ℕ, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₁,
    ∀ L hom : ℤ, 1 ≤ L → L + D₁ ≤ hom → ∀ spacer : ℤ, outer + inner + hom + g₀ + 2 ≤ spacer →
    ∃ a₁ : ℕ, ∀ act : ℤ, a₁ ≤ act → ∃ γ₁ ϱ₁ : ℝ, 0 < γ₁ ∧ 0 < ϱ₁ ∧
    ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₁ → IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ count : ℕ, let G : BlockScales := ⟨act, outer, inner, hom, spacer, count⟩
    ∀ K ∈ Set.Icc 0 K₁, ∀ mean : ℤ → ShellField d,
      (∀ k x i j, mean k x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r 0 G.active K) →
    ∀ j ∈ Finset.Icc (1 : ℤ) G.count, molecularRatio M.nu γ cstar (G.cutoff j) ≤ ϱ₁ →
    ∀ (hv : G.innerScale j ≤ G.outerScale j) (n : ℤ), n ≤ G.outerScale (j - 1) + 2 →
    ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → SampleBounds M C T ε L n 0 ω →
      BlockFluctuationBound M C (δ * (1 - δ) ^ ((G.outerScale j - G.cutoff j).toNat + r + 4))
        (b := G.cutoff j) hv mean ω →
    ∀ m' : ℤ, G.outerScale j + 2 ≤ m' → ∀ u : H1Function (cube (0 : Vec d) m'),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube 0 m') u 0 →
    let ξ := cubeSlope 0 (G.outerScale j + 2) u.toFun
    let E := cubeExcess 0 (G.outerScale j + 2) u.toFun
    vecNorm (cubeSlope 0 (G.outerScale (j - 1) + 2) u.toFun -
        (ξ + blockAmplitude M G j •
          matVecMul (tiltedStrainMatrix d cstar (tiltedMean M cstar r K)) ξ)) ≤
        C₉ * E + κ * (act * Real.sqrt γ) * (vecNorm ξ + E) ∧
      cubeExcess 0 (G.outerScale (j - 1) + 2) u.toFun ≤
        C₉ * (3 : ℝ) ^ (-(((spacer : ℝ) - outer - inner - 1) / 4)) * E +
          κ * (act * Real.sqrt γ) * (vecNorm ξ + E) := by
  obtain ⟨g₀, ε₀, C₉, hε₀, hε₀', hC₉, hpass⟩ := exists_block_passage d hd
  have hC₉0 : 0 < C₉ := zero_lt_one.trans_le hC₉
  refine ⟨g₀, C₉, hC₉, fun cstar hcstar K₁ κ hK₁ hκ ↦ ?_⟩
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  set κ₁ : ℝ := κ / (8 * d * C₉) with hκ₁
  have hκ₁0 : 0 < κ₁ := by positivity
  have hκκ : κ₁ * (8 * d * C₉) = κ := div_mul_cancel₀ _ (by positivity)
  set a₀ : ℝ := cstar ^ (-(1 / 2 : ℝ)) with ha₀
  have ha₀0 : 0 < a₀ := Real.rpow_pos_of_pos hcstar.1 _
  obtain ⟨Cd, hCd, hderiv⟩ := exists_abs_deriv_logMGF_le d cstar hcstar.1
  obtain ⟨r₁, hr₁, hresp⟩ := exists_responseBounds d hd cstar hcstar hK₁ hκ₁0
  refine ⟨r₁, hr₁, fun r hr C hC ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hresp⟩ := hresp r hr C hC
  refine ⟨δ₁, hδ₁, fun δ hδ hδ' ↦ ?_⟩
  obtain ⟨o₁, ho₁, J₁, hJ₁, hresp⟩ := hresp δ hδ hδ'
  refine ⟨o₁, ho₁, J₁, hJ₁, fun outer inner ho hi T hT ↦ ?_⟩
  obtain ⟨ε₁, hε₁, D₁, hfine⟩ := exists_sum_fineError_le hC hT hκ₁0
  refine ⟨ε₁, hε₁, D₁, fun ε hε L hom hL hh spacer hs ↦ ?_⟩
  obtain ⟨a₁, hresp⟩ := hresp outer inner hom spacer ho hi (by omega) (by omega)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  set A : ℝ := driftFactor d with hA
  have hA0 : 0 ≤ A := zero_le_one.trans (one_le_driftFactor d)
  obtain ⟨a₂, ha₂⟩ := exists_nat_ge ((spacer * (C * T ^ 2)) / κ₁)
  obtain ⟨a₃, ha₃⟩ := exists_nat_ge ((4 * A * Real.sqrt T * a₀) / κ₁)
  refine ⟨a₁ + a₂ + a₃ + (outer + inner).toNat + 1, fun act hact ↦ ?_⟩
  obtain ⟨γ₁, ϱ₁, hγ₁, hϱ₁, hresp⟩ := hresp act (by omega)
  have hact0 : (0 : ℝ) < act := by exact_mod_cast (show 0 < act by omega)
  -- the two depths of the block
  obtain ⟨Nb, hNb⟩ : ∃ N : ℕ, (N : ℤ) = outer + act + inner + hom - 1 :=
    ⟨(outer + act + inner + hom - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨Nv, hNv⟩ : ∃ N : ℕ, (N : ℤ) = act + outer + inner - 1 :=
    ⟨(act + outer + inner - 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨C₅, hC₅, hpass⟩ := hpass Nv
  have hC₅0 := zero_le_one.trans hC₅
  obtain ⟨P, γ₂, ϱ₂, hP, hγ₂, hϱ₂, hdrift⟩ := exists_blockDrift d hd cstar hcstar (T := T) hA0 Nb
  obtain ⟨γ₃, ϱ₃, hγ₃, hϱ₃, hratio⟩ := exists_sigmaBar_ratio_le d hd cstar hcstar
  obtain ⟨γ₄, ϱ₄, hγ₄, hϱ₄, hamp⟩ := exists_blockAmplitude d hd cstar hcstar one_pos Nb
  obtain ⟨γ₅, hγ₅, h5⟩ := exists_mul_sqrt_le (κ * act) (mul_pos hC₉0 hε₀)
  obtain ⟨γ₆, hγ₆, h6⟩ := exists_mul_sqrt_le (C₅ * P) one_pos
  obtain ⟨γ₇, hγ₇, h7⟩ := exists_mul_sqrt_le (C * T ^ 2) one_pos
  obtain ⟨γ₈, hγ₈, h8⟩ := exists_mul_sqrt_le
    (2 * a₀ * act * (Real.sqrt cstar * (Cd * (1 + K₁) ^ 2))) one_pos
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min (min γ₅ γ₆) (min γ₇ γ₈)),
    min (min ϱ₁ ϱ₂) (min ϱ₃ ϱ₄), by positivity, by positivity, ?_⟩
  intro γ M hγ hγ' hM hR count G K hK mean hmean j hj hmol hv n hn ω hω hS hfl m' hm' u hu ξ E
  simp only [le_min_iff] at hγ' hmol
  obtain ⟨⟨⟨hg1, hg2⟩, hg3, hg4⟩, ⟨hg5, hg6⟩, hg7, hg8⟩ := hγ'
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hmol
  have hg : M.gamma = γ := hM.1
  have hsq := Real.sqrt_nonneg γ
  set x : ℝ := act * Real.sqrt γ with hx
  have hx0 : 0 ≤ x := by positivity
  -- the scales
  have hj' := Finset.mem_Icc.1 hj
  set l := G.outerScale j with hl
  set v := G.innerScale j with hvd
  set b := G.cutoff j with hb
  set c := G.outerScale (j - 1) + 2 with hc
  have hP0 : 0 ≤ G.period := by change 0 ≤ act + spacer; omega
  have hlb : l - b = outer + act + inner + hom - 1 := G.outerScale_sub_cutoff j
  have hlN : l = b + Nb := by omega
  have hlv : l = v + Nv := by
    have : b = v - hom := rfl
    omega
  have hvc : v - c = spacer - outer - inner - 1 := by
    have h := G.innerScale_sub_outerScale j
    change v - G.outerScale (j - 1) - 2 = spacer - outer - inner - 1 at h
    omega
  have hl2 : l + 2 ≤ -1 := by
    have h1 := G.outerScale_mono hP0 hj'.2
    have h2 := G.outerScale_count
    omega
  have hσ : (0 : ℝ) < sigmaBar M b := (Annealed.sigmaBar M b).2
  -- the fields
  let F : Vec d → Mat d := fun y ↦ ∑ k ∈ Finset.Ioc b 0, ω k y
  have hfield (y : Vec d) : coeffField M.nu b ω y + F y = coeffField M.nu 0 ω y := by
    change _ + ∑ k ∈ Finset.Ioc b 0, ω k y = _
    rw [← LocalStability.coeffField_sub_coeffField hω (by omega : b ≤ 0), add_sub_cancel]
  have hFskew (y : Vec d) : matTranspose (F y) = -F y := by
    have e : F y = shellBand ω b 0 y :=
      add_left_cancel ((hfield y).trans (coeffField_eq_add_shellBand M.nu ω b 0 y))
    rw [e]
    exact matTranspose_shellBand ω b 0 y
  let H (q : ℤ) := volumeAverageMat (cube (0 : Vec d) q)
    (fun z ↦ coeffField M.nu 0 ω z - coeffField M.nu q ω z)
  have hHskew (q : ℤ) : matTranspose (H q) = -H q := by
    have e : (fun z ↦ coeffField M.nu 0 ω z - coeffField M.nu q ω z) = shellBand ω q 0 :=
      funext fun z ↦ sub_eq_of_eq_add' (coeffField_eq_add_shellBand M.nu ω q 0 z)
    dsimp only [H]
    rw [e]
    exact LocalStability.modified_centre_skew ω q 0 _
  have hfull (q : ℤ) : (fun y ↦ coeffField M.nu b ω y + F y - H q) = qibTilde M.nu ω 0 q := by
    funext y; rw [hfield]; rfl
  have hr' : Real.sqrt d ≤ 3 ^ r := hr₁.trans (pow_le_pow_right₀ (by norm_num) hr)
  have hmean0 : ∀ k ∉ G.active, ∀ x, mean k x = 0 := fun k hk x ↦
    shellTilt_mean_eq_zero cstar hcstar M hM hR r hr' G.active hK.1 hmean hk x
  have hsplit (y : Vec d) : F y = ∑ k ∈ Finset.Icc (G.first j) (G.last j), mean k y +
      ∑ k ∈ Finset.Ioc b l, (ω k y - mean k y) + ∑ k ∈ Finset.Ioc l 0, ω k y := by
    rw [← sum_block_eq_mean_add G (by change 0 ≤ outer; omega) (by change 0 ≤ inner; omega)
      (by change 1 ≤ hom; omega) hP0 (by change outer + inner + hom ≤ spacer + 1; omega) hj hmean0 y]
    change ∑ k ∈ Finset.Ioc b 0, ω k y = _
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (by omega : b ≤ l) (by omega : l ≤ 0),
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  -- the full errors
  have hfl1 (q : ℤ) (hq : n ≤ q) (hq0 : q ≤ 0) :
      homogErrorS (1 / 64) 1 0 q (fun y ↦ coeffField M.nu b ω y + F y - H q) (sigmaBar M q) ≤ 1 := by
    rw [hfull]
    refine (homogErrorS_antitone (by norm_num) (by norm_num) ..).trans
      ((hS q hq hq0).2.1.trans ?_)
    rw [hg]
    exact h7 γ hg7
  have hS' := sum_fullError_le (κ := κ₁) hC0.le (by change 0 ≤ outer; omega)
    (by change 0 ≤ inner; omega) (by change outer + inner ≤ spacer; omega)
    (by
      change (spacer : ℝ) * _ ≤ κ₁ * act
      have h1 := (div_le_iff₀ hκ₁0).1 (ha₂.trans
        (by exact_mod_cast (show (a₂ : ℤ) ≤ act by omega) : (a₂ : ℝ) ≤ act))
      linarith only [h1]) hn (by omega : v ≤ 0) hS
  have hSf := hfine ε hε d M G L n j ω (by change 0 ≤ act; omega) hh
    (by change outer + inner ≤ act; omega) (by omega) (by omega) hS
  rw [hg] at hS' hSf
  change _ ≤ κ₁ * x at hS' hSf
  -- the drifts
  have hz (y : Vec d) (hy : y ∈ cube (0 : Vec d) l) := hdrift γ M hγ hg2 hM hR b l 0 hlN (by omega) hq2 ω
    (hg ▸ (hS l (by omega) (by omega)).1) y hy
  have hsum_nonneg₁ (I : Finset ℤ) (y : Vec d) :
      0 ≤ ∑ k ∈ I, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) :=
    Finset.sum_nonneg fun k _ ↦ ShellField.matrixDerivativeNorm_nonneg _
  have hsum_nonneg₂ (I : Finset ℤ) (y : Vec d) :
      0 ≤ ∑ k ∈ I, ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) :=
    Finset.sum_nonneg fun k _ ↦ ShellField.matrixSecondDerivativeNorm_nonneg _
  have hAp : 0 < A := zero_lt_one.trans_le (one_le_driftFactor d)
  have hdr := shellSum_drift_le ω (Finset.Ioc b 0) (0 : Vec d) l
    (b := sigmaBar M b * (P * Real.sqrt γ) * (3 : ℝ) ^ (-l) / A)
    (c := sigmaBar M b * (P * Real.sqrt γ) * (3 : ℝ) ^ (-(2 * l)) / A) (by positivity) (by positivity)
    (fun y hy ↦ (le_div_iff₀' hAp).2 (hz y hy).1) (fun y hy ↦ (le_div_iff₀' hAp).2 (hz y hy).2.1)
  have hdo := (shellSum_drift_le ω (Finset.Ioc l 0) (0 : Vec d) l
    (b := sigmaBar M b * (4 * A * Real.sqrt T * a₀ * Real.sqrt γ) * (3 : ℝ) ^ (-l) / A)
    (c := ∑ k ∈ Finset.Ioc l 0, 0 + sigmaBar M b * (P * Real.sqrt γ) * (3 : ℝ) ^ (-(2 * l)) / A)
    (by positivity) (by simp only [Finset.sum_const_zero, zero_add]; positivity)
    (fun y hy ↦ (le_div_iff₀' hAp).2 (hz y hy).2.2) (fun y hy ↦ by
      rw [Finset.sum_const_zero, zero_add]
      refine le_trans ?_ ((le_div_iff₀' hAp).2 (hz y hy).2.1)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
        fun k _ _ ↦ ShellField.matrixSecondDerivativeNorm_nonneg _)).1
  simp only [← hA, mul_div_cancel₀ _ hAp.ne'] at hdr hdo
  -- the responses
  have he (i : Fin d) : vecNorm (basisVec i) = 1 := by
    apply (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]
  choose ψa ψb k₁ k₂ k₃ k₄ k₅ k₆ using fun i : Fin d ↦
    hresp γ M hγ hg1 hM hR count K hK mean hmean j hj hq1 hv ω hfl (basisVec i) (he i)
  let T' : Mat d := blockAmplitude M G j • tiltedStrainMatrix d cstar (tiltedMean M cstar r K)
  have hT' (e : Vec d) : matVecMul T' e =
      blockAmplitude M G j • matVecMul (tiltedStrainMatrix d cstar (tiltedMean M cstar r K)) e :=
    Matrix.smul_mulVec _ _ _
  have hdef := defects_le (T := T') k₃ (fun i ↦ by
      rw [cubeSlope_eq (memLp_child hv (ψa i).toH1Function.memL2), hT']; exact k₄ i) k₅
    (fun i ↦ by rw [cubeSlope_eq (memLp_child hv (ψb i).toH1Function.memL2)]; exact k₆ i)
  -- the size of the amplitude
  have hampl : vecNorm (matVecMul T' ξ) ≤ vecNorm ξ := by
    have hη0 : 0 ≤ blockAmplitude M G j :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (Real.rpow_nonneg three_pos.le _) hσ.le
    have h1 := (hamp γ M hγ hg4 hM hR G (by change 0 ≤ act; omega) (by change 0 ≤ inner; omega)
      (by change 0 ≤ hom; omega) (by change act + inner + hom ≤ _; omega) j hq4).2
    have h2 := hderiv _ ⟨hcstar, M, hg.symm ▸ hM, hR, rfl⟩ r K hK.1
    change |tiltedMean M cstar r K| ≤ _ at h2
    have h3 : Cd * (1 + K) ^ 2 ≤ Cd * (1 + K₁) ^ 2 := by
      have := hK.1; have := hK.2; gcongr
    have h4 := h8 γ hg8
    rw [hT', chain_vecNorm_smul, abs_of_nonneg hη0]
    have hn0 := vecNorm_nonneg ξ
    have h1' : blockAmplitude M G j ≤ 2 * a₀ * act * Real.sqrt γ := by
      have e : (G.act : ℝ) = act := rfl
      rw [e] at h1
      linarith only [h1]
    calc _ ≤ (2 * a₀ * act * Real.sqrt γ) *
          (Real.sqrt cstar * (Cd * (1 + K₁) ^ 2) * vecNorm ξ) :=
          mul_le_mul h1' ((vecNorm_tiltedStrainMatrix_le hd _ _ ξ).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h3)
              (Real.sqrt_nonneg _)) hn0))
            (vecNorm_nonneg _)
            (by positivity)
      _ = 2 * a₀ * act * (Real.sqrt cstar * (Cd * (1 + K₁) ^ 2)) * Real.sqrt γ * vecNorm ξ := by ring
      _ ≤ 1 * vecNorm ξ := mul_le_mul_of_nonneg_right h4 hn0
      _ = _ := one_mul _
  -- the total error
  have hβ : C₅ * (P * Real.sqrt γ) ≤ 1 := by rw [← mul_assoc]; exact h6 γ hg6
  have hβo : 4 * A * Real.sqrt T * a₀ * Real.sqrt γ ≤ κ₁ * x := by
    have h1 := (div_le_iff₀ hκ₁0).1 (ha₃.trans
      (by exact_mod_cast (show (a₃ : ℤ) ≤ act by omega) : (a₃ : ℝ) ≤ act))
    have h2 := mul_le_mul_of_nonneg_right h1 hsq
    rw [hx]
    linarith only [h2]
  set eb := homogErrorS (1 / 64) 1 (0 : Vec d) l (coeffField M.nu b ω) (sigmaBar M b) with heb
  have heb0 : 0 ≤ eb := homogErrorS_nonneg (by norm_num) ..
  have hebS : eb ≤ κ₁ * x := le_trans (Finset.single_le_sum
    (f := fun q ↦ homogErrorS (1 / 64) 1 (0 : Vec d) q (coeffField M.nu b ω) (sigmaBar M b))
    (fun q _ ↦ homogErrorS_nonneg (by norm_num) ..) (Finset.mem_Icc.2 ⟨hv, le_rfl⟩)) hSf
  have hprod : C₅ * (eb * (P * Real.sqrt γ)) ≤ κ₁ * x := by
    have h1 := mul_le_mul_of_nonneg_left hβ heb0
    linarith only [h1, hebS]
  have hRx : 8 * d * (κ₁ * x) = κ * x / C₉ := by
    rw [eq_div_iff hC₉0.ne', ← hκκ]; ring
  have hfin := hpass (0 : Vec d) l v c m' hlv (by omega) hm' (coeffField M.nu b ω) F
    (fun y ↦ ∑ k ∈ Finset.Icc (G.first j) (G.last j), mean k y)
    (fun y ↦ ∑ k ∈ Finset.Ioc b l, (ω k y - mean k y)) (fun y ↦ ∑ k ∈ Finset.Ioc l 0, ω k y)
    (shellSum_regular _ ω) (shellSum_regular _ mean) (centredSum_regular _ ω mean)
    (shellSum_regular _ ω) hFskew hsplit
    (coeffField_isUniformlyElliptic M.nu_pos b ω (cube_isDomain (0 : Vec d) l).2.1)
    (by simpa only [hfield] using
      coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain (0 : Vec d) m').2.1)
    M.nu M.nu_pos (fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu b ω p)
    (fun p ↦ by rw [hfield]; exact FirstOrder.osa_symmPart_coeffField M.nu 0 ω p)
    (sigmaBar M b) hσ (fun q ↦ sigmaBar M q) (fun q ↦ (Annealed.sigmaBar M q).2)
    (hratio γ M hγ hg3 hM hR l
      ((pglaw_molecular_anti M.nu hγ hcstar.1 (by omega : b ≤ l)).trans hq3))
    H hHskew (hfl1 l (by omega) (by omega))
    (hfl1 (l + 2) (by omega) (by omega)) (P * Real.sqrt γ)
    (4 * A * Real.sqrt T * a₀ * Real.sqrt γ) (by positivity) (by positivity) hβ hdr.1 hdr.2 hdo
    ψa ψb k₁ k₂ T' (κ * x / C₉) (by
      rw [div_le_iff₀ hC₉0]
      have h1 := h5 γ hg5
      rw [hx]
      linarith only [h1])
    (by
      simp only [hfull]
      change _ + _ + _ + _ + C₅ * (eb * _) + _ + _ ≤ _
      rw [← hRx]
      have h1 : κ₁ * x ≤ d * (κ₁ * x) := le_mul_of_one_le_left (by positivity) hd0
      linarith only [hdef, hβo, hprod, hSf, hS', h1])
    u (by simpa only [hfield] using hu) hampl
  have hC₉x : C₉ * (κ * x / C₉) = κ * x := mul_div_cancel₀ _ hC₉0.ne'
  have hgap : (v : ℝ) - c = spacer - outer - inner - 1 := by exact_mod_cast hvc
  have hTξ : matVecMul (1 + T') ξ = ξ + blockAmplitude M G j •
      matVecMul (tiltedStrainMatrix d cstar (tiltedMean M cstar r K)) ξ := by
    rw [add_matVecMul, hT']
    exact congrArg (· + _) (Matrix.one_mulVec ξ)
  rw [hC₉x, hgap] at hfin
  rw [← hTξ]
  exact hfin

end QuenchedIntermittency.OrderLowerBlock
