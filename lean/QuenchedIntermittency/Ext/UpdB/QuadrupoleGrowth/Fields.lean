module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
import AnomalousScaling.LocalStability.Far.Drift
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The active field and its drift

The fields `𝐊_c = ∑_{k=r+1}^m (𝐣_k - (𝐣_k)_{□_r})` and `𝐊_tot = ∑_{k=r_*+1}^r 𝐣_k + 𝐊_c` of Step D6.1 of
*Quenched intermittency* (`sections/13-bshells.tex:262`), the identity
`𝐚_m - (𝐤_m - 𝐤_r)_{□_r} = 𝐚_{r_*} + 𝐊_tot`, and the bounds for `∇·𝐊_tot` and `𝐊_c` on `□_r` from the bounds
`A_sh(k)` of the shells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Frozen.Section24
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ}

/-- `𝐊_c = ∑_{k=r+1}^m (𝐣_k - (𝐣_k)_{□_r})`. -/
@[expose] noncomputable def centeredField (ω : ℤ → ShellField d) (r m : ℤ) (x : Vec d) : Mat d :=
  shellBand ω r m x - volumeAverageMat (cube 0 r) (shellBand ω r m)

/-- `𝐊_tot = ∑_{k=s+1}^r 𝐣_k + 𝐊_c`, with `s = r_*`. -/
@[expose] noncomputable def totalField (ω : ℤ → ShellField d) (s r m : ℤ) (x : Vec d) : Mat d :=
  shellBand ω s r x + centeredField ω r m x

theorem qibTilde_eq (ν : ℝ) (ω : ℤ → ShellField d) (s r m : ℤ) :
    Separation.qibTilde ν ω m r = fun x ↦ coeffField ν s ω x + totalField ω s r m x := by
  have h : (fun z ↦ coeffField ν m ω z - coeffField ν r ω z) = shellBand ω r m := by
    funext z
    rw [coeffField_eq_add_shellBand ν ω r m z, add_sub_cancel_left]
  funext x
  rw [Separation.qibTilde, h, totalField, centeredField, coeffField_eq_add_shellBand ν ω r m x,
    coeffField_eq_add_shellBand ν ω s r x]
  abel

private theorem totalField_eq (ω : ℤ → ShellField d) (s r m : ℤ) (x : Vec d) :
    totalField ω s r m x =
      shellBand ω s m x - volumeAverageMat (cube 0 r) (shellBand ω r m) := by
  simp only [totalField, centeredField, shellBand]
  abel

theorem shellBand_apply_of_good {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) {s r : ℤ}
    (hs : s ≤ r) (x : Vec d) : shellBand ω s r x = ∑ k ∈ Finset.Ioc s r, ω k x := by
  simp only [shellBand, cutoffSum, dite_eq_left hω]
  rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hs, Cutoff.finiteShellIncrement_apply]
  rfl

theorem contDiff_totalField (ω : ℤ → ShellField d) (s r m : ℤ) (i j : Fin d) :
    ContDiff ℝ 2 fun x ↦ totalField ω s r m x i j := by
  simp only [totalField_eq, Matrix.sub_apply]
  exact (contDiff_shellBand ω s m i j).sub contDiff_const

theorem contDiff_centeredField (ω : ℤ → ShellField d) (r m : ℤ) (i j : Fin d) :
    ContDiff ℝ 2 fun x ↦ centeredField ω r m x i j :=
  (contDiff_shellBand ω r m i j).sub contDiff_const

theorem matTranspose_totalField [NeZero d] (ω : ℤ → ShellField d) (s r m : ℤ) (x : Vec d) :
    matTranspose (totalField ω s r m x) = -totalField ω s r m x := by
  have h1 := matTranspose_shellBand ω s m x
  have h2 : matTranspose (volumeAverageMat (cube (0 : Vec d) r) (shellBand ω r m)) =
      -volumeAverageMat (cube (0 : Vec d) r) (shellBand ω r m) := by
    funext i j
    change (volume _).toReal⁻¹ * ∫ y in _, shellBand ω r m y j i =
      -((volume _).toReal⁻¹ * ∫ y in _, shellBand ω r m y i j)
    rw [← mul_neg, ← integral_neg]
    congr 2
    funext y
    exact congrFun (congrFun (matTranspose_shellBand ω r m y) i) j
  rw [totalField_eq]
  change Matrix.transpose (_ - _) = _
  rw [Matrix.transpose_sub]
  change matTranspose _ - matTranspose _ = _
  rw [h1, h2]
  abel

theorem skewFieldDiv_totalField (ω : ℤ → ShellField d) (s r m : ℤ) :
    skewFieldDiv (totalField ω s r m) = bandForcing ω m s := by
  funext x j
  simp only [bandForcing, skewFieldDiv, euclideanCoordDeriv, totalField_eq, Matrix.sub_apply,
    fderiv_sub_const]

/-- The bound `A_sh(k)` in real numbers. -/
private theorem weight_le {γ B : ℝ} (hB : 0 ≤ B) {k : ℤ} {S : Set (Vec d)} {j : ShellField d}
    (h : Root.shellSize γ k S j ≤ ENNReal.ofReal B) {x : Vec d} (hx : x ∈ S) :
    shellWeight k j x ≤ (3 : ℝ) ^ (γ * k) * B := by
  have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(γ * k))) * ENNReal.ofReal (shellWeight k j x) ≤
      ENNReal.ofReal B :=
    (mul_le_mul_right (le_iSup₂ (f := fun x _ ↦ ENNReal.ofReal (shellWeight k j x)) x hx) _).trans h
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hB,
    Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)] at h1
  exact h1

/-- A geometric sum with ratio at most `3^{-1/2}`. -/
private theorem geom_sum_le {γ : ℝ} (hγ : γ ≤ 1 / 2) (s m : ℤ) :
    ∑ k ∈ Finset.Ioc s m, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - s)) ≤ 3 := by
  set ρ : ℝ := (3 : ℝ) ^ (-(1 - γ)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 3 / 4 := by
    have h1 : ρ ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ])
    have h2 : (4 / 3 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow] at h1
    refine h1.trans ((inv_anti₀ (by norm_num) h2).trans_eq (by norm_num))
  have key (n : ℕ) : ∑ k ∈ Finset.Ioc s (s + n), (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - s)) ≤
      3 * (1 - ρ ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hset : Finset.Ioc s (s + (n + 1 : ℕ)) = insert (s + n + 1) (Finset.Ioc s (s + n)) := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hterm : (3 : ℝ) ^ (-(1 - γ) * (((s + n + 1 : ℤ) : ℝ) - s)) = ρ ^ (n + 1) := by
        rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        ring
      rw [hset, Finset.sum_insert (by simp), hterm]
      have hp : 0 < ρ ^ n := by positivity
      rw [pow_succ]
      nlinarith only [ih, mul_le_mul_of_nonneg_left hρ1 hp.le]
  rcases le_total s m with h | h
  · have h1 := key (m - s).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h1
    have : 0 < ρ ^ (m - s).toNat := by positivity
    linarith only [h1, this]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    norm_num

/-- The drift of `𝐊_tot` on `□_r`, for `r = s + 3L + 3`. -/
theorem exists_drift_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (L : ℕ) (r m : ℤ), r ≤ m → ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ B : ℝ, 0 ≤ B → (∀ k, r - 3 * L - 3 < k → k ≤ m →
        Root.shellSize γ k (cube (0 : Vec d) r) (ω k) ≤ ENNReal.ofReal B) →
      let σ := sigmaBar M (r - 3 * L - 3)
      let A := C * (B * (3 : ℝ) ^ (6 * L + 6) * √γ)
      let b := skewFieldDiv (totalField ω (r - 3 * L - 3) r m)
      (∀ y ∈ cube (0 : Vec d) r, vecNorm (b y) ≤ A * σ * (3 : ℝ) ^ (-r)) ∧
        ∀ y ∈ cube (0 : Vec d) r, ∀ z ∈ cube (0 : Vec d) r,
          vecNorm (b y - b z) ≤ A * σ * (3 : ℝ) ^ (-(2 * r)) * vecNorm (y - z) := by
  obtain ⟨C, γ₁, hC, hγ₁, hdrift⟩ := LocalStability.exists_loc_far_drift_le d hc
  refine ⟨3 * C + 1, min γ₁ (1 / 2), by positivity, lt_min hγ₁ (by norm_num), ?_⟩
  intro γ M hM hγ L r m hrm ω hω B hB hsh σ A b
  set s := r - 3 * L - 3 with hs
  have hσ : 0 < σ := (Annealed.sigmaBar M s).2
  have hbox := isBox_cube (0 : Vec d) r
  have hconv : Convex ℝ (cube (0 : Vec d) r) := by
    have h : cube (0 : Vec d) r = Metric.ball 0 ((3 : ℝ) ^ r / 2) := by
      ext y
      rw [Metric.mem_ball, dist_eq_norm, mem_cube_iff_norm_sub_lt]
    exact h ▸ convex_ball _ _
  obtain ⟨h1, h2⟩ := hdrift γ M hM (hγ.trans (min_le_left _ _)) s s m le_rfl (by omega) ω hω
    (cube 0 r) hbox.isBounded hconv
  have hF : LocalStability.shellSum γ (fun k ↦ (Root.shellSize γ k (cube (0 : Vec d) r) (ω k)).toReal)
      s m ≤ 3 * B := by
    rw [LocalStability.shellSum]
    calc _ ≤ ∑ k ∈ Finset.Ioc s m, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - s)) * B := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mem_Ioc] at hk
          exact ENNReal.toReal_le_of_le_ofReal hB (hsh k hk.1 hk.2)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (geom_sum_le (hγ.trans (min_le_right _ _)) s m) hB
  set R := C * √γ * (3 : ℝ) ^ (-(1 - γ) * ((s : ℝ) - s)) *
    LocalStability.shellSum γ (fun k ↦ (Root.shellSize γ k (cube (0 : Vec d) r) (ω k)).toReal) s m
    with hR
  have hRle : R * (3 : ℝ) ^ (6 * L + 6) ≤ A := by
    rw [hR, sub_self, mul_zero, Real.rpow_zero, mul_one]
    have h3 : 0 ≤ B * (3 : ℝ) ^ (6 * L + 6) * √γ := by positivity
    have h4 := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ C * √γ * (3 : ℝ) ^ (6 * L + 6))
    simp only [A]
    linarith only [h3, h4]
  have hR0 : 0 ≤ R := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg
  have hb : b = bandForcing ω m s := skewFieldDiv_totalField ω s r m
  constructor
  · intro y hy
    have h := h1 y hy
    have hp : (3 : ℝ) ^ (-r) * (3 : ℝ) ^ (3 * L + 3) = ((3 : ℝ) ^ s)⁻¹ := by
      rw [← zpow_natCast, ← zpow_add₀ three_ne_zero, ← zpow_neg]
      congr 1
      push_cast
      omega
    have hR2 : R * (3 : ℝ) ^ (3 * L + 3) ≤ A :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hR0).trans hRle
    rw [hb]
    have h5 : vecNorm (bandForcing ω m s y) ≤ R * σ * ((3 : ℝ) ^ s)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [mul_assoc, inv_mul_le_iff₀ hσ] at h
      linarith only [h]
    refine h5.trans ?_
    rw [← hp]
    have := mul_le_mul_of_nonneg_right hR2 (by positivity : 0 ≤ σ * (3 : ℝ) ^ (-r))
    linarith only [this]
  · intro y hy z hz
    have h := h2 y hy z hz
    have hp : (3 : ℝ) ^ (-(2 * r)) * (3 : ℝ) ^ (6 * L + 6) = ((3 : ℝ) ^ (2 * s))⁻¹ := by
      rw [← zpow_natCast, ← zpow_add₀ three_ne_zero, ← zpow_neg]
      congr 1
      push_cast
      omega
    rw [hb]
    have hn := vecNorm_nonneg (y - z)
    have h5 : vecNorm (bandForcing ω m s y - bandForcing ω m s z) ≤
        R * vecNorm (y - z) * σ * ((3 : ℝ) ^ (2 * s))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      rw [mul_assoc, inv_mul_le_iff₀ hσ] at h
      linarith only [h]
    refine h5.trans ?_
    rw [← hp]
    have := mul_le_mul_of_nonneg_right hRle
      (by positivity : 0 ≤ vecNorm (y - z) * σ * (3 : ℝ) ^ (-(2 * r)))
    linarith only [this]

/-- One shell above `r`, between two points of `□_r`. -/
private theorem shell_sub_le {γ B : ℝ} (hB : 0 ≤ B) {k r : ℤ} {j : ShellField d}
    (hj : shellSize γ k (cube (0 : Vec d) r) j ≤ ENNReal.ofReal B) {x y : Vec d}
    (hx : x ∈ cube (0 : Vec d) r) (hy : y ∈ cube (0 : Vec d) r) :
    ‖countOpCLM d (j y - j x)‖ ≤
      (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - r)) * (√d * B * (3 : ℝ) ^ (γ * r)) := by
  rw [← matrixOperatorNorm_eq_norm_countOpCLM]
  have hd1 (z : Vec d) (hz : z ∈ cube (0 : Vec d) r) :
      ShellField.matrixDerivativeNorm (ShellField.deriv j z) ≤
        (3 : ℝ) ^ (-(k : ℝ)) * ((3 : ℝ) ^ (γ * k) * B) := by
    have h := weight_le hB hj hz
    have a1 : 0 ≤ matrixOperatorNorm (j z) := matrixOperatorNorm_nonneg _
    have a2 : 0 ≤ (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm
        (ShellField.secondDeriv j z) :=
      mul_nonneg (by positivity) (ShellField.matrixSecondDerivativeNorm_nonneg _)
    rw [shellWeight] at h
    rw [Real.rpow_neg (by norm_num), Real.rpow_intCast, le_inv_mul_iff₀ (by positivity)]
    linarith only [h, a1, a2]
  refine (matrixOperatorNorm_shell_sub_le j hd1 hy hx).trans_eq ?_
  have e : (3 : ℝ) ^ (-(k : ℝ)) * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (r : ℝ) =
      (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - r)) * (3 : ℝ) ^ (γ * r) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 1
    ring
  rw [← Real.rpow_intCast 3 r]
  linear_combination (B * √d) * e

private theorem band_sub_le {γ B : ℝ} (hγ : γ ≤ 1 / 2) (hB : 0 ≤ B) {r m : ℤ} (hrm : r ≤ m)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (hsh : ∀ k, r < k → k ≤ m → shellSize γ k (cube (0 : Vec d) r) (ω k) ≤ ENNReal.ofReal B)
    {x y : Vec d} (hx : x ∈ cube (0 : Vec d) r) (hy : y ∈ cube (0 : Vec d) r) :
    ‖countOpCLM d (shellBand ω r m y - shellBand ω r m x)‖ ≤
      3 * √d * B * (3 : ℝ) ^ (γ * r) := by
  rw [shellBand_apply_of_good hω hrm, shellBand_apply_of_good hω hrm, ← Finset.sum_sub_distrib,
    map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦
    shell_sub_le hB (hsh k (Finset.mem_Ioc.1 hk).1 (Finset.mem_Ioc.1 hk).2) hx hy).trans ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (geom_sum_le hγ r m) (by positivity)).trans_eq (by ring)

open scoped Matrix.Norms.Elementwise in
private theorem integrableOn_band (ω : ℤ → ShellField d) (r m : ℤ) :
    IntegrableOn (shellBand ω r m) (cube (0 : Vec d) r) volume := by
  have hc : Continuous (shellBand ω r m) :=
    continuous_matrix fun i j ↦ (contDiff_shellBand ω r m i j).continuous
  have hb := (isBox_cube (0 : Vec d) r).isBounded
  exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

open scoped Matrix.Norms.Elementwise in
private theorem average_sub_le {f : Vec d → Mat d} {r : ℤ} {K : ℝ}
    (hf : IntegrableOn f (cube (0 : Vec d) r) volume) (A : Mat d)
    (h : ∀ y ∈ cube (0 : Vec d) r, ‖countOpCLM d (f y - A)‖ ≤ K) :
    matrixOperatorNorm (A - volumeAverageMat (cube 0 r) f) ≤ K := by
  have h1 := matrixOperatorNorm_average_sub_le hf A h
  rw [matrixOperatorNorm_eq_norm_countOpCLM] at h1 ⊢
  rw [← neg_sub, map_neg, norm_neg]
  exact h1

/-- The field `𝐊_c` on `□_r`. -/
theorem centeredField_le {γ B : ℝ} (hγ : γ ≤ 1 / 2) (hB : 0 ≤ B) {r m : ℤ} (hrm : r ≤ m)
    {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (hsh : ∀ k, r < k → k ≤ m → shellSize γ k (cube (0 : Vec d) r) (ω k) ≤ ENNReal.ofReal B)
    {x : Vec d} (hx : x ∈ cube (0 : Vec d) r) :
    matrixOperatorNorm (centeredField ω r m x) ≤ 3 * √d * B * (3 : ℝ) ^ (γ * r) :=
  average_sub_le (integrableOn_band ω r m) _ fun _ hy ↦ band_sub_le hγ hB hrm hω hsh hx hy

end QuenchedIntermittency.QuadrupoleGrowth
