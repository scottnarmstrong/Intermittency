module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Defs.Field
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Prelim.Defs.Response
public import Algsuperdiff.Section3.Disorder.Cstar
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Modified12.Pointwise
import AnomalousScaling.Prelim.Perturb.Centering
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.Dipole.Representer
import Algsuperdiff.Section3.Provider.Base.AnnealedPlateau
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty

/-!
# A stopped cube in the patch

Step 3 of the proof of the modified-field estimate (AZ `sections/12-local-stability.tex:338-342`):
on a cube `Q''` of scale `l''` on which `𝔯 ≥ 3^{l''+1}`, the centred modified field is
`σ̄_𝔩 I + K` with `K = ∑_{l'' < k ≤ l} θ_k(𝔩) j_k + ∑_{l < k ≤ n} (j_k - (j_k)_{U_l})`, and the
pointwise bound of Step 1 gives
`𝔍(Q'') ≤ C 3^{3γ(l-l'')} (γ² (l - l'' + |log γ|²)² + γ 𝖬_{l,l''}²)`.

The cutoff `n ≥ l` is arbitrary: both modified fields of the source are covered, since
`ã_m` is the modified field of cutoff `m` (`patchCoeffFine_eq_patchCoeff`).
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (matrixNorm matrixOperatorNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `ã_L + k_m - k_L` is the modified field of cutoff `m`, as `θ_k(𝔩) = 1` for `k > L`. -/
theorem patchCoeffFine_eq_patchCoeff {ν : ℝ} {σbar : ℤ → ℝ} {W' : Set (Vec d)} {L' L m : ℤ}
    (hL : L' ≤ L) (hm : L ≤ m) (ω : ℤ → ShellField d) :
    patchCoeffFine ν σbar W' L' L m ω = patchCoeff ν σbar W' L' m ω := by
  classical
  funext x
  by_cases h : Cutoff.LowerTailGood ω ∧ x ∈ patch W' L'
  swap
  · simp only [patchCoeffFine, patchCoeff, ite_eq_right h, add_sub_cancel]
  have ht : localScale W' L' x ≤ L := (localScale_le h.2).trans (by exact_mod_cast hL)
  have hfl : ⌊localScale W' L' x⌋ ≤ L := (Int.floor_le_floor ht).trans_eq (Int.floor_intCast _)
  rw [patchCoeffFine, patchCoeff, patchCoeff, ite_eq_left h, ite_eq_left h,
    coeffField_sub_coeffField h.1 hm, add_assoc,
    ← Finset.Ioc_union_Ioc_eq_Ioc hfl hm,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_))
  have hk' : ((L + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ioc.1 hk).1
  push_cast at hk'
  rw [patchWeight_of_add_one_le (by linarith only [ht, hk']), one_smul]

/-- `(k_n - k_l)_U` is antisymmetric. -/
theorem modified_centre_skew (ω : ℤ → ShellField d) (l n : ℤ) (U : Set (Vec d)) :
    matTranspose (volumeAverageMat U (TwoLevel.shellBand ω l n)) =
      -volumeAverageMat U (TwoLevel.shellBand ω l n) := by
  funext i j
  change volumeAverageMat U _ j i = -volumeAverageMat U _ i j
  have h : ∀ y, TwoLevel.shellBand ω l n y j i = -TwoLevel.shellBand ω l n y i j := fun y ↦
    congrFun (congrFun (TwoLevel.matTranspose_shellBand ω l n y) i) j
  simp only [volumeAverageMat, volumeAverage, h, integral_neg, mul_neg]

/-- The centred modified field is uniformly elliptic on bounded sets, if `σ̄` is almost
monotone. -/
theorem modified_isUniformlyElliptic (M : ABKModel d)
    (hmono : ∀ a b : ℤ, a ≤ b → sigmaBar M a ≤ 2 * sigmaBar M b) (W' V : Set (Vec d))
    (L' l n : ℤ) (ω : ℤ → ShellField d) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    IsUniformlyElliptic U (fun x ↦ patchCoeff M.nu (sigmaBar M) W' L' n ω x -
      volumeAverageMat V (TwoLevel.shellBand ω l n)) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have ha := isUniformlyElliptic_patchCoeff (ν := M.nu) (σbar := sigmaBar M) (W' := W')
    (L' := L') (L := n) (ω := ω) M.nu_pos
    ⟨M.nu, M.nu_pos, fun a ↦ (Provider.Base.annealedPlateau M a).1⟩
    ⟨2 * sigmaBar M (L' + 1), fun a ha ↦ hmono a _ ha⟩ hU
  have hskew : matTranspose (-volumeAverageMat V (TwoLevel.shellBand ω l n)) =
      - -volumeAverageMat V (TwoLevel.shellBand ω l n) := by
    have h := modified_centre_skew ω l n V
    change Matrix.transpose _ = _
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg h
  simpa only [sub_eq_add_neg] using IsUniformlyElliptic.add_constant_skew ha hskew

private theorem modified_opNorm_add_le (A B : Mat d) :
    matrixOperatorNorm (A + B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
  have h :=
    Homogenization.Book.Ch02.matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub
    (A + B) A
  rwa [add_sub_cancel_left] at h

private theorem modified_opNorm_le_norm (A : Mat d) :
    matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
  refine (Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry A).trans
    ((Finset.sum_le_card_nsmul _ _ ‖A‖ fun p _ ↦ ?_).trans_eq ?_)
  · exact (norm_le_pi_norm (A p.1) p.2).trans (norm_le_pi_norm A p.1)
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- The skew part of the centred modified field is bounded by the shell sizes on `U_l`. -/
private theorem modified_skewPart_le [NeZero d] (γ : ℝ) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) (z : Vec d) {l n s : ℤ} (hl : l ≤ n) {x : Vec d}
    (hx : x ∈ cube z l) {θ : ℤ → ℝ} (hθ : ∀ k, θ k ∈ Set.Icc (0 : ℝ) 1) :
    let Ms : ℤ → ℝ := fun k ↦ (Root.shellSize γ k (cube z l) (ω k)).toReal
    matrixOperatorNorm ((∑ k ∈ Finset.Ioc s l, θ k • ω k x) +
        (TwoLevel.shellBand ω l n x -
          volumeAverageMat (cube z l) (TwoLevel.shellBand ω l n))) ≤
      (∑ k ∈ Finset.Ioc s l, (3 : ℝ) ^ (γ * k) * Ms k) +
        (d : ℝ) ^ 3 * ∑ k ∈ Finset.Ioc l n,
          (3 : ℝ) ^ (-(k - l)) * ((3 : ℝ) ^ (γ * k) * Ms k) := by
  intro Ms
  set U := cube z l with hU
  have hball : U = Metric.ball z ((3 : ℝ) ^ l / 2) := TwoLevel.azDipole_cube_eq_ball z l
  have hUb : Bornology.IsBounded U := hball ▸ Metric.isBounded_ball
  have hUconv : Convex ℝ U := hball ▸ convex_ball _ _
  have hUm : MeasurableSet U := hball ▸ measurableSet_ball
  have hUvol : 0 < (volume U).toReal := by
    refine ENNReal.toReal_pos ?_ hUb.measure_lt_top.ne
    rw [hball]
    exact (Metric.measure_ball_pos volume z (half_pos (zpow_pos three_pos _))).ne'
  have hH0 : ∀ k : ℤ, 0 ≤ (3 : ℝ) ^ (γ * k) * Ms k := fun k ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hlow : matrixOperatorNorm (∑ k ∈ Finset.Ioc s l, θ k • ω k x) ≤
      ∑ k ∈ Finset.Ioc s l, (3 : ℝ) ^ (γ * k) * Ms k := by
    refine (Finset.le_sum_of_subadditive matrixOperatorNorm ?_ modified_opNorm_add_le _ _).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    · exact Homogenization.Book.Ch02.matrixOperatorNorm_zero.le
    · rw [Provider.Stream.matrixOperatorNorm_smul_real, abs_of_nonneg (hθ k).1]
      exact (mul_le_of_le_one_left (Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _)
        (hθ k).2).trans (locEst_shell_bounds γ k (ω k) hUb hx).1
  have hband : TwoLevel.shellBand ω l n = fun y ↦ ∑ k ∈ Finset.Ioc l n, ω k y := by
    funext y
    have h := TwoLevel.coeffField_eq_add_shellBand 1 ω l n y
    rw [← coeffField_sub_coeffField (ν := 1) hω hl, h, add_sub_cancel_left]
  have hreg := locEst_isSkewW2Infty_sum ω (Finset.Ioc l n) hUconv hUb
  rw [← hband] at hreg
  have hder : ∀ y ∈ U, Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (TwoLevel.shellBand ω l n) y) ≤
        ∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-k) * ((3 : ℝ) ^ (γ * k) * Ms k) := fun y hy ↦
    (hreg.2 y).1.trans (Finset.sum_le_sum fun k _ ↦ (locEst_shell_bounds γ k (ω k) hUb hy).2.1)
  have hdiam : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ (3 : ℝ) ^ l := by
    intro a ha b hb
    rw [hball, Metric.mem_ball] at ha hb
    linarith only [dist_triangle_right a b z, ha, hb]
  have hosc := (perturb_centering hUconv hUm hUvol subset_rfl hreg.1 hder hdiam).2 x hx
  refine (modified_opNorm_add_le _ _).trans (add_le_add hlow ?_)
  refine (modified_opNorm_le_norm _).trans ((mul_le_mul_of_nonneg_left hosc (sq_nonneg _)).trans_eq
    ?_)
  have hpow : ∀ k : ℤ, (3 : ℝ) ^ (-k) * (3 : ℝ) ^ l = (3 : ℝ) ^ (-(k - l)) := fun k ↦ by
    rw [← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    ring
  rw [show (∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(k - l)) * ((3 : ℝ) ^ (γ * k) * Ms k)) =
      (∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-k) * ((3 : ℝ) ^ (γ * k) * Ms k)) * (3 : ℝ) ^ l by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hpow]; ring]
  ring

/-- **Step 3** (`12:338-342`). A cube of scale `s` of `U_l` on which `𝔯 ≥ 3^{s+1}`. Here `S` is
any bound for `𝖬_{l,s} = ∑_{s < k ≤ n} 3^{-(1-γ)(k-l)_+} M_k(U_l)`. -/
theorem exists_modified_coarseJ_patch_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ (z' y : Vec d) (L' l n s : ℤ), L' < l → l ≤ n → cube y s ⊆ cube z' l →
          (∀ x ∈ cube y s, (3 : ℝ) ^ (s + 1) ≤ patchRadius (cube z' L') L' x) →
          ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω → ∀ S : ℝ,
            (∑ k ∈ Finset.Ioc s l, (Root.shellSize M.gamma k (cube z' l) (ω k)).toReal) +
              (∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - l)) *
                (Root.shellSize M.gamma k (cube z' l) (ω k)).toReal) ≤ S →
            coarseJ (cube y s)
                (fun x ↦ patchCoeff M.nu (sigmaBar M) (cube z' L') L' n ω x -
                  volumeAverageMat (cube z' l) (TwoLevel.shellBand ω l n))
                (sigmaBar M l) ≤
              C * (3 : ℝ) ^ (3 * M.gamma * ((l : ℝ) - s)) *
                (M.gamma ^ 2 * ((l : ℝ) - s + |Real.log M.gamma| ^ 2) ^ 2 + M.gamma * S ^ 2) := by
  obtain ⟨Cr, γr, hCr, hγr, hroot⟩ := Root.sigmaBar_root_bounds d hc
  set c₂ : ℝ := 2 * (Real.sqrt cstar)⁻¹ * (d : ℝ) ^ 3 with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  refine ⟨max (Cr ^ 2) (c₂ ^ 2), γr, (sq_nonneg _).trans (le_max_left _ _), hγr, ?_⟩
  intro M hcs hγ z' y L' l n s hL hl hsub hrad ω hω S hS
  set γ := M.gamma with hγdef
  have hγ0 : 0 < γ := M.shellPrefix.gamma_pos
  set σ := sigmaBar M l with hσdef
  have hσ : ∀ a, 0 < sigmaBar M a := fun a ↦ (Annealed.sigmaBar M a).2
  have hr := hroot M hcs hγ
  set Δ : ℝ := (l : ℝ) - s with hΔ
  set P : ℝ := Δ + |Real.log γ| ^ 2 with hP
  set W' := cube z' L' with hW'
  set H := volumeAverageMat (cube z' l) (TwoLevel.shellBand ω l n) with hH
  set b : CoeffField d := fun x ↦ patchCoeff M.nu (sigmaBar M) W' L' n ω x - H with hb
  have hyball : cube y s = Metric.ball y ((3 : ℝ) ^ s / 2) := TwoLevel.azDipole_cube_eq_ball y s
  have hym : MeasurableSet (cube y s) := hyball ▸ measurableSet_ball
  have hyb : Bornology.IsBounded (cube y s) := hyball ▸ Metric.isBounded_ball
  have hyvol : (volume (cube y s)).toReal ≠ 0 := by
    refine (ENNReal.toReal_pos ?_ hyb.measure_lt_top.ne).ne'
    rw [hyball]
    exact (Metric.measure_ball_pos volume y (half_pos (zpow_pos three_pos _))).ne'
  have h3s : (0 : ℝ) < (3 : ℝ) ^ (s + 1) := zpow_pos three_pos _
  have hsL : s + 1 ≤ L' := by
    have hy : y ∈ cube y s := by
      rw [hyball]
      exact Metric.mem_ball_self (half_pos (zpow_pos three_pos _))
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
      ((hrad y hy).trans (patchRadius_le _ _ _))
  -- the local scale on the cube
  have hloc : ∀ x ∈ cube y s, x ∈ patch W' L' ∧ s + 1 ≤ ⌊localScale W' L' x⌋ ∧
      ⌊localScale W' L' x⌋ ≤ L' := by
    intro x hx
    have hpos : 0 < patchRadius W' L' x := h3s.trans_le (hrad x hx)
    refine ⟨hpos, Int.le_floor.2 ?_,
      (Int.floor_le_floor (localScale_le (show x ∈ patch W' L' from hpos))).trans_eq
        (Int.floor_intCast _)⟩
    rw [localScale, Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_intCast]
    exact hrad x hx
  -- the diffusivities between the scales `s` and `l`
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ, sub_nonneg]
    exact_mod_cast (show s ≤ l by omega)
  have hP0 : 0 ≤ P := add_nonneg hΔ0 (sq_nonneg _)
  set q : ℝ := (3 : ℝ) ^ (γ * Δ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos three_pos _
  have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) (mul_nonneg hγ0.le hΔ0)
  have hdiff : ∀ a : ℤ, s ≤ a → a ≤ l →
      σ ≤ 2 * q * sigmaBar M a ∧ |sigmaBar M a - σ| ≤ Cr * γ * P * q * σ := by
    intro a hsa hal
    have h := hr a l hal
    have hmon : (3 : ℝ) ^ (γ * ((l : ℝ) - a)) ≤ q := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hγ0.le)
      exact sub_le_sub_left (by exact_mod_cast hsa) _
    constructor
    · have h2 : 2 * σ ≤ 4 * (3 : ℝ) ^ (γ * ((l : ℝ) - a)) * sigmaBar M a := h.2.2.1
      have h3 := mul_le_mul_of_nonneg_right hmon (hσ a).le
      linarith only [h2, h3]
    · have h4 : |sigmaBar M l / sigmaBar M a - 1| + |sigmaBar M a / σ - 1| ≤
          Cr * γ * ((l : ℝ) - a + |Real.log γ| ^ 2) * (3 : ℝ) ^ (γ * ((l : ℝ) - a)) := h.2.2.2
      have h5 : |sigmaBar M a / σ - 1| ≤ Cr * γ * P * q := by
        refine (le_add_of_nonneg_left (abs_nonneg _)).trans (h4.trans ?_)
        have hPa : (l : ℝ) - a + |Real.log γ| ^ 2 ≤ P :=
          add_le_add (sub_le_sub_left (by exact_mod_cast hsa) _) le_rfl
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPa (by positivity)) hmon
          (Real.rpow_nonneg zero_le_three _) (mul_nonneg (by positivity) hP0)
      have h6 : sigmaBar M a - σ = (sigmaBar M a / σ - 1) * σ := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (hσ l).ne']
      rw [h6, abs_mul, abs_of_pos (hσ l)]
      exact mul_le_mul_of_nonneg_right h5 (hσ l).le
  set α : Vec d → ℝ := fun x ↦ interpDiffusivity (sigmaBar M) (localScale W' L' x) with hα
  have hαb : ∀ x ∈ cube y s, σ ≤ 2 * q * α x ∧ |α x - σ| ≤ Cr * γ * P * q * σ := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := hloc x hx
    set t := localScale W' L' x
    have ha := hdiff ⌊t⌋ (by omega) (by omega)
    have ha' := hdiff (⌊t⌋ + 1) (by omega) (by omega)
    have hτ0 : 0 ≤ t - ⌊t⌋ := sub_nonneg.2 (Int.floor_le _)
    have hτ1 : 0 ≤ 1 - (t - ⌊t⌋) := by linarith only [Int.lt_floor_add_one t]
    have hcomb : α x = (1 - (t - ⌊t⌋)) * sigmaBar M ⌊t⌋ +
        (t - ⌊t⌋) * sigmaBar M (⌊t⌋ + 1) := by
      simp only [hα, interpDiffusivity, t]
      ring
    constructor
    · have e1 := mul_le_mul_of_nonneg_left ha.1 hτ1
      have e2 := mul_le_mul_of_nonneg_left ha'.1 hτ0
      rw [hcomb]
      linarith only [e1, e2]
    · have e1 := mul_le_mul_of_nonneg_left ha.2 hτ1
      have e2 := mul_le_mul_of_nonneg_left ha'.2 hτ0
      have heq : α x - σ = (1 - (t - ⌊t⌋)) * (sigmaBar M ⌊t⌋ - σ) +
          (t - ⌊t⌋) * (sigmaBar M (⌊t⌋ + 1) - σ) := by
        rw [hcomb]
        ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_nonneg hτ1]
      linarith only [e1, e2]
  have hα0 : ∀ x ∈ cube y s, 0 < α x := fun x hx ↦
    pos_of_mul_pos_right ((hσ l).trans_le (hαb x hx).1) (by positivity)
  -- the skew part
  set K : CoeffField d := fun x ↦ b x - α x • (1 : Mat d) with hK
  have hKrep : ∀ x ∈ cube y s, K x =
      (∑ k ∈ Finset.Ioc s l, patchWeight k (localScale W' L' x) • ω k x) +
        (TwoLevel.shellBand ω l n x - H) := by
    intro x hx
    obtain ⟨hmem, h1, h2⟩ := hloc x hx
    set t := localScale W' L' x with ht
    have hband : TwoLevel.shellBand ω l n x = ∑ k ∈ Finset.Ioc l n, ω k x := by
      have h := TwoLevel.coeffField_eq_add_shellBand 1 ω l n x
      rw [← coeffField_sub_coeffField (ν := 1) hω hl, h, add_sub_cancel_left]
    have hsum : ∑ k ∈ Finset.Ioc ⌊t⌋ n, patchWeight k t • ω k x =
        (∑ k ∈ Finset.Ioc s l, patchWeight k t • ω k x) + ∑ k ∈ Finset.Ioc l n, ω k x := by
      rw [Finset.sum_subset (Finset.Ioc_subset_Ioc_left (show s ≤ ⌊t⌋ by omega)),
        ← Finset.Ioc_union_Ioc_eq_Ioc (show s ≤ l by omega) hl,
        Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
      · refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
        have hk' : L' + 1 ≤ k := by
          have := (Finset.mem_Ioc.1 hk).1
          omega
        have hk'' : (L' : ℝ) + 1 ≤ k := by exact_mod_cast hk'
        rw [patchWeight_of_add_one_le
          (by linarith only [localScale_le hmem, hk'', ht]), one_smul]
      · intro k hk hk'
        rw [Finset.mem_Ioc] at hk hk'
        have hkt : (k : ℝ) ≤ t :=
          le_trans (by exact_mod_cast (show k ≤ ⌊t⌋ by omega)) (Int.floor_le t)
        rw [patchWeight_of_le hkt, zero_smul]
    simp only [hK, hb, patchCoeff, ite_eq_left (And.intro hω hmem), ← ht, hα, hsum, hband]
    abel
  have hKskew : ∀ x ∈ cube y s, matTranspose (K x) = -K x := by
    intro x hx
    rw [hKrep x hx]
    change Matrix.transpose _ = _
    have h1 : Matrix.transpose (∑ k ∈ Finset.Ioc s l,
        patchWeight k (localScale W' L' x) • ω k x) =
        -∑ k ∈ Finset.Ioc s l, patchWeight k (localScale W' L' x) • ω k x := by
      rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_smul, ← smul_neg]
      refine congrArg _ ?_
      ext i j
      exact (ω k).skew_entry x j i
    have h2 : Matrix.transpose (TwoLevel.shellBand ω l n x) = -TwoLevel.shellBand ω l n x :=
      TwoLevel.matTranspose_shellBand ω l n x
    have h3 : Matrix.transpose H = -H := modified_centre_skew ω l n _
    rw [Matrix.transpose_add, Matrix.transpose_sub, h1, h2, h3]
    abel
  set Ms : ℤ → ℝ := fun k ↦ (Root.shellSize γ k (cube z' l) (ω k)).toReal with hMs
  have hMs0 : ∀ k, 0 ≤ Ms k := fun k ↦ ENNReal.toReal_nonneg
  have hS0 : 0 ≤ S := le_trans (add_nonneg (Finset.sum_nonneg fun k _ ↦ hMs0 k)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) (hMs0 k))) hS
  have hscale : ∀ k : ℤ, (3 : ℝ) ^ (γ * k) ≤
      σ * (2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ) * (3 : ℝ) ^ (γ * ((k : ℝ) - l)) := by
    intro k
    have h1 : σ⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤ 2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ :=
      (hr l l le_rfl).1
    rw [inv_mul_le_iff₀ (hσ l)] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1
      (Real.rpow_nonneg zero_le_three _))
    rw [← Real.rpow_add three_pos]
    congr 1
    ring
  have hKnorm : ∀ x ∈ cube y s, matrixNorm (K x) ≤ σ * (c₂ * Real.sqrt γ * S) := by
    intro x hx
    rw [Homogenization.Book.Ch02.matrixNorm_eq_matrixOperatorNorm, hKrep x hx]
    refine (modified_skewPart_le γ ω hω z' hl (hsub hx)
      (θ := fun k ↦ patchWeight k (localScale W' L' x)) fun k ↦ patchWeight_mem_Icc _ _).trans ?_
    set A : ℝ := σ * (2 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ) with hA
    have hA0 : 0 ≤ A := mul_nonneg (hσ l).le (by positivity)
    have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
    have h1 : ∑ k ∈ Finset.Ioc s l, (3 : ℝ) ^ (γ * k) * Ms k ≤
        A * ∑ k ∈ Finset.Ioc s l, Ms k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (hMs0 k)
      refine (hscale k).trans (mul_le_of_le_one_right hA0 ?_)
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos hγ0.le (sub_nonpos.2 ?_))
      exact_mod_cast (Finset.mem_Ioc.1 hk).2
    have h2 : ∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(k - l)) * ((3 : ℝ) ^ (γ * k) * Ms k) ≤
        A * ∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) * Ms k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h3 : (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) =
          (3 : ℝ) ^ (-(k - l)) * (3 : ℝ) ^ (γ * ((k : ℝ) - l)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
        congr 1
        push_cast
        ring
      rw [h3]
      have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hscale k) (hMs0 k))
        (zpow_nonneg (zero_le_three (α := ℝ)) (-(k - l)))
      exact h4.trans_eq (by ring)
    have hU0 : 0 ≤ ∑ k ∈ Finset.Ioc s l, Ms k := Finset.sum_nonneg fun k _ ↦ hMs0 k
    refine (add_le_add (h1.trans (le_mul_of_one_le_left (mul_nonneg hA0 hU0) hd3))
      (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
    rw [← mul_add, ← mul_add]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hA0)
      (by positivity)).trans_eq ?_
    rw [hA, hc₂]
    ring
  -- the pointwise bound of Step 1
  have hell : IsUniformlyElliptic (cube y s) b :=
    modified_isUniformlyElliptic M (fun a a' h ↦ (hr a a' h).2.1) W' _ L' l n ω hyb
  have h3q : (3 : ℝ) ^ (3 * γ * Δ) = q ^ 3 := by
    rw [hq, ← Real.rpow_mul_natCast zero_le_three]
    congr 1
    push_cast
    ring
  refine modified_coarseJ_le_of_scalar_add_skew hym hyvol (hσ l) hell hα0 hKskew
    (fun x _ ↦ (add_sub_cancel (α x • (1 : Mat d)) (b x)).symm) fun x hx ↦ ?_
  rw [h3q, div_le_iff₀ (mul_pos (mul_pos two_pos (hσ l)) (hα0 x hx))]
  set C := max (Cr ^ 2) (c₂ ^ 2) with hC
  set X := γ ^ 2 * P ^ 2 + γ * S ^ 2 with hX
  have hX0 : 0 ≤ X := add_nonneg (by positivity) (mul_nonneg hγ0.le (sq_nonneg _))
  have hC0 : 0 ≤ C := (sq_nonneg _).trans (le_max_left _ _)
  have h1 : (σ - α x) ^ 2 ≤ (Cr * γ * P * q * σ) ^ 2 := by
    rw [← sq_abs, abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) (hαb x hx).2 2
  have h2 : matrixNorm (K x) ^ 2 ≤ (σ * (c₂ * Real.sqrt γ * S)) ^ 2 :=
    pow_le_pow_left₀ (by
      rw [Homogenization.Book.Ch02.matrixNorm_eq_matrixOperatorNorm]
      exact Homogenization.Book.Ch02.matrixOperatorNorm_nonneg _) (hKnorm x hx) 2
  have h3 : (σ - α x) ^ 2 + matrixNorm (K x) ^ 2 ≤ σ ^ 2 * (q ^ 2 * (C * X)) := by
    refine (add_le_add h1 h2).trans ?_
    have e1 : (Cr * γ * P * q * σ) ^ 2 = σ ^ 2 * (q ^ 2 * (Cr ^ 2 * (γ ^ 2 * P ^ 2))) := by ring
    have e2 : (σ * (c₂ * Real.sqrt γ * S)) ^ 2 = σ ^ 2 * (c₂ ^ 2 * (γ * S ^ 2)) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ0.le]
      ring
    have e3 : c₂ ^ 2 * (γ * S ^ 2) ≤ q ^ 2 * (c₂ ^ 2 * (γ * S ^ 2)) :=
      le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (mul_nonneg hγ0.le (sq_nonneg _)))
        (one_le_pow₀ hq1)
    rw [e1, e2]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 (sq_nonneg σ))).trans ?_
    rw [← mul_add, ← mul_add, hX, mul_add C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hγ0.le (sq_nonneg _))))
      (sq_nonneg q)) (sq_nonneg σ)
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left (hαb x hx).1
    (show 0 ≤ σ * q ^ 2 * (C * X) from mul_nonneg (mul_nonneg (hσ l).le (sq_nonneg _))
      (mul_nonneg hC0 hX0))
  calc σ ^ 2 * (q ^ 2 * (C * X)) = σ * q ^ 2 * (C * X) * σ := by ring
    _ ≤ σ * q ^ 2 * (C * X) * (2 * q * α x) := h4
    _ = C * q ^ 3 * X * (2 * σ * α x) := by ring

end AnomalousScaling.LocalStability
