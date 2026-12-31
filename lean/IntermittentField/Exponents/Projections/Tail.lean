module

public import IntermittentField.Exponents.Projections.Perturbation
public import IntermittentField.Exponents.Projections.ErrorTail
import IntermittentField.Exponents.Projections.ShellWeights
import AnomalousScaling.Exports.ShellSets
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Prelim.Defs.Seminorms

/-!
# The coefficient tail on a family of small cubes

Lemma 8.2(a), sections/08-exponents.tex:71–75 and 91–95: the pointwise bound of the centered error by
the errors at scale `i` and the discounted shell sum, and the tail that follows from it.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- The shell size at scale `k` on `U` in the proof of Lemma 8.2(a). -/
@[expose] noncomputable def exprojShellSize {d : ℕ} (γ : ℝ) (U : Set (Vec d)) (k : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  let first := sSup ((fun y ↦ matrixDerivativeNorm (ShellField.deriv (ω k) y)) '' U)
  let second := sSup ((fun y ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y)) '' U)
  (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * first + (3 : ℝ) ^ (2 * k) * second)

/-- The discounted sum of shell sizes over the scales `i < k ≤ m`. -/
@[expose] noncomputable def exprojShellPsi {d : ℕ} (γ : ℝ) (U : Set (Vec d)) (i m : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  ∑ k ∈ Finset.Ioc i m, (3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) * exprojShellSize γ U k ω

theorem exproj_shellSize_nonneg {d : ℕ} (γ : ℝ) (U : Set (Vec d)) (k : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ exprojShellSize γ U k ω := by
  unfold exprojShellSize
  refine mul_nonneg (Real.rpow_nonneg three_pos.le _) (add_nonneg ?_ ?_)
  · exact mul_nonneg (zpow_nonneg three_pos.le _) (Real.sSup_nonneg
      fun _ ⟨_, _, he⟩ ↦ he ▸ matrixDerivativeNorm_nonneg _)
  · exact mul_nonneg (zpow_nonneg three_pos.le _) (Real.sSup_nonneg
      fun _ ⟨_, _, he⟩ ↦ he ▸ matrixSecondDerivativeNorm_nonneg _)


theorem exproj_shellPsi_nonneg {d : ℕ} (γ : ℝ) (U : Set (Vec d)) (i m : ℤ)
    (ω : ℤ → ShellField d) : 0 ≤ exprojShellPsi γ U i m ω :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg three_pos.le _) (exproj_shellSize_nonneg γ U k ω)

private theorem exproj_shell_sum_tail (d : ℕ) [NeZero d] {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 1 ≤ θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ABKModel d, M.gamma ≤ 1 / 4 → ∀ (i m : ℤ) (U : Set (Vec d)),
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) → ∀ t : ℝ, 1 ≤ t →
        M.P.toMeasure {ω | B * Real.sqrt (1 + t) <
          ∑ k ∈ Finset.Ioc i m, (3 : ℝ) ^ (-(1 - M.gamma) * ((k - i : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(M.gamma * k)) *
              ((3 : ℝ) ^ k * sSup ((fun y ↦ matrixDerivativeNorm (ShellField.deriv (ω k) y)) '' U) +
               (3 : ℝ) ^ (2 * k) *
                 sSup ((fun y ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y)) '' U)))} ≤
          ENNReal.ofReal (2 * Real.exp (-(θ * t))) := by
  obtain ⟨c, hc, _, Hc⟩ := Exports.shellSeries_gaussian_of_diam_le d hC₀
  let L := Real.sqrt (θ / c)
  have hθ₀ := zero_lt_one.trans_le hθ
  have hL : 0 < L := Real.sqrt_pos.mpr (div_pos hθ₀ hc)
  refine ⟨L, hL, fun M hγ i m U hdiam t ht ↦ ?_⟩
  let γ := M.gamma
  let α (k : {k : ℤ // i < k}) := (3 : ℝ) ^ (-(1 - γ) * ((k.1 - i : ℤ) : ℝ))
  have hα₀ (k : {k : ℤ // i < k}) : 0 ≤ α k := Real.rpow_nonneg three_pos.le _
  obtain ⟨hα, hαsum⟩ := exproj_shell_weights i hγ
  let X (ω : ℤ → ShellField d) := ∑' k : {k : ℤ // i < k}, α k * exprojShellSize γ U k.1 ω
  obtain ⟨hfin, _, htail⟩ := Hc M i U hdiam α hα₀ hα hαsum
  let I := Finset.Ioc i m
  let J := I.subtype (fun k ↦ i < k)
  have hJ : J.map (Function.Embedding.subtype (fun k : ℤ ↦ i < k)) = I := by
    rw [Finset.subtype_map]
    exact Finset.filter_eq_self.mpr fun k hk ↦ (Finset.mem_Ioc.mp hk).1
  have hcompare : ∀ᵐ ω ∂M.P.toMeasure, exprojShellPsi γ U i m ω ≤ X ω := by
    filter_upwards [hfin] with ω hω
    change (∑ k ∈ I, (3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) *
      exprojShellSize γ U k ω) ≤ X ω
    rw [← hJ, Finset.sum_subtype_map_embedding
      (f := fun k ↦ α k * exprojShellSize γ U k.1 ω) (fun _ _ ↦ rfl)]
    exact hω.sum_le_tsum J (fun k _ ↦ mul_nonneg (hα₀ k) (exproj_shellSize_nonneg γ U k.1 ω))
  have hev : {ω | L * Real.sqrt (1 + t) < exprojShellPsi γ U i m ω}
      ≤ᵐ[M.P.toMeasure] {ω | L * Real.sqrt (1 + t) < X ω} := by
    filter_upwards [hcompare] with ω hω hgt
    exact hgt.trans_le hω
  have ht₀ : 0 ≤ 1 + t := by linarith only [ht]
  have hreal : c * (L * Real.sqrt (1 + t)) ^ 2 = θ * (1 + t) := by
    rw [mul_pow, ← mul_assoc, Real.sq_sqrt ht₀]
    have hLc : c * L ^ 2 = θ := by
      dsimp only [L]
      rw [Real.sq_sqrt (div_nonneg hθ₀.le hc.le)]
      field_simp
    rw [hLc]
  refine (measure_mono_ae hev).trans ((htail (L * Real.sqrt (1 + t)) (by positivity)).trans ?_)
  rw [hreal]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  linarith only [hθ]

/-- **The pointwise decomposition** in the proof of Lemma 8.2(a). On cubes of scale `i` in a convex set
`U` of diameter at most `C₀ 3^i`, the centered error `Z` is at most `1 + C (1 + E + √γ ψ)³`, where `E²`
is the sum of the squared errors of the field cut off at scale `i` and `ψ` is the discounted sum of the
shell sizes on `U` of scales `i < k ≤ m`. The constants do not depend on the number of cubes. -/
theorem exproj_le_decomp (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    (C₀ : ℝ) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {i m : ℤ}, i ≤ m → ∀ {U : Set (Vec d)}, IsOpen U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) →
      ∀ {N : ℕ} (x : Fin (N + 1) → Vec d), (∀ j, rotCube 1 (x j) i ⊆ U) →
      ∀ ω : ℤ → ShellField d,
      let H := volumeAverageMat (rotCube 1 (x 0) i) (shellBand ω i m)
      let Z := 1 + ⨆ j : Fin (N + 1),
        homogErrorS (1 / 32) 1 (x j) i (fun y ↦ coeffField M.nu m ω y - H)
          (Annealed.sigmaBar M i)
      let E := Real.sqrt (∑ j : Fin (N + 1),
        homogErrorS (1 / 32) 1 (x j) i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i) ^ 2)
      let ψ := ∑ k ∈ Finset.Ioc i m, (3 : ℝ) ^ (-(1 - γ) * ((k - i : ℤ) : ℝ)) *
        ((3 : ℝ) ^ (-(γ * k)) *
          ((3 : ℝ) ^ k * sSup ((fun y ↦ matrixDerivativeNorm (ShellField.deriv (ω k) y)) '' U) +
           (3 : ℝ) ^ (2 * k) *
             sSup ((fun y ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y)) '' U)))
      Z ≤ 1 + C * (1 + E + Real.sqrt γ * ψ) ^ 3 := by
  obtain ⟨_, g, _, hg, Hg⟩ := Root.sigmaBar_root_bounds d hcstar
  obtain ⟨K₀, hK₀, HK⟩ := exproj_centered_error_le d hd C₀
  let A := 2 * (Real.sqrt cstar)⁻¹
  have hA : 0 ≤ A := mul_nonneg zero_le_two (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨g, K₀ * (1 + A) ^ 3, hg, by positivity, ?_⟩
  intro γ M hM hγ i m him U hU hconv hdiam N x hx ω H Z E ψ
  obtain ⟨rfl, hcs, -⟩ := hM
  have hUb : Bornology.IsBounded U := by
    rcases U.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact h ▸ Bornology.isBounded_empty
    · refine (Metric.isBounded_iff_subset_closedBall z).2 ⟨C₀ * (3 : ℝ) ^ i, fun y hy ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_vecNorm (y - z)).trans (hdiam y hy z hz)
  let σ : ℝ := Annealed.sigmaBar M i
  have hσ : 0 < σ := (Annealed.sigmaBar M i).2
  let e (j : Fin (N + 1)) := homogErrorS (1 / 32) 1 (x j) i (coeffField M.nu i ω).toFun σ
  let b := (skewSize σ i U (shellBand ω i m)).toReal
  have hψ : 0 ≤ ψ := exproj_shellPsi_nonneg _ U i m ω
  have hbψ : b ≤ A * (Real.sqrt M.gamma * ψ) := by
    have hbnd : b ≤ σ⁻¹ * (3 : ℝ) ^ (M.gamma * i) * ψ :=
      ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) (Real.rpow_nonneg three_pos.le _)) hψ)
        (exproj_skewSize_discount_le hσ M.gamma him hU.measurableSet hUb hconv ω)
    rw [← mul_assoc]
    exact hbnd.trans (mul_le_mul_of_nonneg_right (Hg M hcs hγ i i le_rfl).1 hψ)
  have hsup : (⨆ j : Fin (N + 1), homogErrorS (1 / 32) 1 (x j) i
      (fun y ↦ coeffField M.nu m ω y - H) σ) ≤
      K₀ * (1 + A) ^ 3 * (1 + E + Real.sqrt M.gamma * ψ) ^ 3 := by
    refine ciSup_le fun j ↦ ?_
    have he₀ : 0 ≤ e j := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..
    have hb₀ : 0 ≤ b := ENNReal.toReal_nonneg
    have heE : e j ≤ E := Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j ↦ e j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    have hE₀ : 0 ≤ E := Real.sqrt_nonneg _
    have hw : 0 ≤ Real.sqrt M.gamma * ψ := mul_nonneg (Real.sqrt_nonneg _) hψ
    have hbase : 1 + e j + b ≤ (1 + A) * (1 + E + Real.sqrt M.gamma * ψ) := by
      nlinarith only [heE, hbψ, mul_nonneg hA (add_nonneg zero_le_one hE₀), hw]
    refine (HK (m := m) hU hUb hconv hdiam (hx j) (hx 0) M.nu_pos hσ ω).2.trans ?_
    change K₀ * (1 + e j + b) ^ 2 * (e j + b) ≤ _
    calc K₀ * (1 + e j + b) ^ 2 * (e j + b)
        ≤ K₀ * (1 + e j + b) ^ 2 * (1 + e j + b) :=
          mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
      _ = K₀ * (1 + e j + b) ^ 3 := by ring
      _ ≤ K₀ * ((1 + A) * (1 + E + Real.sqrt M.gamma * ψ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 3) hK₀.le
      _ = _ := by ring
  exact add_le_add le_rfl hsup

/-- The probability that the centered error on any of the small cubes,
plus one, exceeds the sixth-power threshold is exponentially small; the threshold `γ₀` does not
depend on the rate `θ`. -/
theorem exproj_tail_unif (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar C₀ : ℝ}
    (hcstar : 0 < cstar) (hC₀ : 1 ≤ C₀) (N : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ θ : ℝ, 1 ≤ θ → ∃ C : ℝ, 0 < C ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ {i m : ℤ}, i ≤ m → ∀ {U : Set (Vec d)}, IsOpen U → Convex ℝ U →
      (∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ C₀ * (3 : ℝ) ^ i) →
      ∀ x : Fin (N + 1) → Vec d, (∀ j, rotCube 1 (x j) i ⊆ U) →
      ∀ t : ℝ, 1 ≤ t →
      let K (ω : ℤ → ShellField d) := shellBand ω i m
      let H (ω : ℤ → ShellField d) := volumeAverageMat (rotCube 1 (x 0) i) (K ω)
      let Z (ω : ℤ → ShellField d) := 1 + ⨆ j : Fin (N + 1),
        homogErrorS (1 / 32) 1 (x j) i (fun y ↦ coeffField M.nu m ω y - H ω)
          (Annealed.sigmaBar M i)
      M.P.toMeasure {ω | C * (1 + t) ^ 6 < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(θ * t))) := by
  obtain ⟨A₁, ga, hA₁, hga, HA₁⟩ := exproj_matching_error_tail d hcstar (θ := 1) le_rfl
  obtain ⟨gd, K₀, hgd, hK₀, HK⟩ := exproj_le_decomp d hd hcstar C₀
  refine ⟨min ga (min gd (1 / 4)), lt_min hga (lt_min hgd (by norm_num)), fun θ hθ ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := exproj_shell_sum_tail d (zero_le_one.trans hC₀) hθ
  let A := A₁ * θ ^ 2
  have hA : 0 < A := by have := zero_lt_one.trans_le hθ; positivity
  have HA : ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ ga →
      ∀ (i : ℤ) (x : Vec d) (t : ℝ), 1 ≤ t →
      M.P.toMeasure {ω | A * (1 + t) ^ 2 <
        homogErrorS (1 / 32) 1 x i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i)} ≤
      ENNReal.ofReal (2 * Real.exp (-(θ * t))) := fun γ M hM hrot hγ i x t ht ↦ by
    have hθt : 1 ≤ θ * t := one_le_mul_of_one_le_of_one_le hθ ht
    refine (measure_mono fun ω (hω : A * (1 + t) ^ 2 < _) ↦ ?_).trans ((HA₁ γ M hM hrot hγ i x (θ * t) hθt).trans_eq
      (by rw [one_mul]))
    refine lt_of_le_of_lt ?_ hω
    have h1 : 1 + θ * t ≤ θ * (1 + t) := by nlinarith only [hθ, ht]
    calc A₁ * (1 + θ * t) ^ 2 ≤ A₁ * (θ * (1 + t)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hA₁.le
      _ = _ := by ring
  let S := 1 + (N + 1 : ℝ) * A + B
  let D := 1 + K₀ * S ^ 3
  let C := max D (2 * (N + 1 : ℝ) + 2)
  have hS : 0 ≤ S := by positivity
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < D) (le_max_left _ _), ?_⟩
  intro γ M hM hrot hγ i m him U hU hconv hdiam x hx t ht K H Z
  obtain rfl : M.gamma = γ := hM.1
  have hγd : M.gamma ≤ gd := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 : M.gamma ≤ 1 / 4 := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let σ : ℝ := Annealed.sigmaBar M i
  let e (j : Fin (N + 1)) (ω : ℤ → ShellField d) :=
    homogErrorS (1 / 32) 1 (x j) i (coeffField M.nu i ω).toFun σ
  let ψ := exprojShellPsi M.gamma U i m
  let W := (1 + t) ^ 2
  have hW : 1 ≤ W := one_le_pow₀ (by linarith only [ht])
  let E (j : Fin (N + 1)) := {ω | A * W < e j ω}
  let F := {ω | B * W < ψ ω}
  have he j : M.P.toMeasure (E j) ≤ ENNReal.ofReal (2 * Real.exp (-(θ * t))) :=
    HA _ M hM hrot (hγ.trans (min_le_left _ _)) i (x j) t ht
  have hb : M.P.toMeasure F ≤ ENNReal.ofReal (2 * Real.exp (-(θ * t))) := by
    refine (measure_mono ?_).trans (HB M hγ4 i m U hdiam t ht)
    intro ω hω
    have hs : Real.sqrt (1 + t) ≤ W := by
      rw [Real.sqrt_le_left (zero_le_one.trans hW)]
      have ht₁ : 1 ≤ 1 + t := by linarith only [ht]
      exact (le_self_pow₀ ht₁ two_ne_zero).trans (le_self_pow₀ hW two_ne_zero)
    exact (mul_le_mul_of_nonneg_left hs hB.le).trans_lt hω
  have hsub : {ω | C * (1 + t) ^ 6 < Z ω} ⊆ (⋃ j, E j) ∪ F := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    have hE (j : Fin (N + 1)) : e j ω ≤ A * W := le_of_not_gt (hn.1 j)
    have hF : ψ ω ≤ B * W := le_of_not_gt hn.2
    have hW₀ := zero_le_one.trans hW
    have hT : (1 + t) ^ 6 = W ^ 3 := by dsimp only [W]; ring
    have he₀ (j : Fin (N + 1)) : 0 ≤ e j ω :=
      homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) ..
    have hsq : Real.sqrt (∑ j, e j ω ^ 2) ≤ (N + 1 : ℝ) * (A * W) := by
      rw [Real.sqrt_le_left (by positivity)]
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ he₀ j).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ he₀ j) ?_ 2)
      exact (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hE j).trans_eq (by simp)
    have hψ : Real.sqrt M.gamma * ψ ω ≤ B * W :=
      (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)).trans
        (mul_le_of_le_one_left (mul_nonneg hB.le hW₀)
          (Real.sqrt_le_one.mpr (hγ4.trans (by norm_num))))
    have hbase : 1 + Real.sqrt (∑ j, e j ω ^ 2) + Real.sqrt M.gamma * ψ ω ≤ S * W := by
      dsimp only [S]
      rw [add_mul, add_mul, one_mul, mul_assoc]
      exact add_le_add (add_le_add hW hsq) hψ
    have hW3 : 1 ≤ W ^ 3 := one_le_pow₀ hW
    have hZ : Z ω ≤ D * W ^ 3 := by
      refine (HK _ M hM hγd him hU hconv hdiam x hx ω).trans ?_
      dsimp only [D]
      rw [add_mul, one_mul, mul_assoc, ← mul_pow]
      exact add_le_add hW3 (mul_le_mul_of_nonneg_left
        ((show Odd 3 by decide).pow_le_pow.mpr hbase) hK₀.le)
    exact (not_lt_of_ge (hZ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
      (hT ▸ hω)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have hf := (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum he)
  refine (add_le_add hf hb).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  calc
    _ = (2 * (N + 1 : ℝ) + 2) * Real.exp (-(θ * t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end IntermittentField
