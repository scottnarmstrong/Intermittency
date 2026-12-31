module

public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Root.Moments.Levels
import AnomalousScaling.Root.Moments.Subdivision
import AnomalousScaling.Root.Moments.Weights
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Error moments when the cutoff is below the observation scale

This is the squared-error estimate in AZ 07:249–257. The depth of the cutoff
below the observation scale is a natural number, and the moment order reserves
room for the largest maximum in the proof.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

variable {d : ℕ}

private theorem ofReal_level_sup {i l : ℤ} (hl : l ≤ i)
    (R : Mat d) (x : Vec d) (J : Set (Vec d) → ℝ) :
    ENNReal.ofReal (sSup (J '' triadicSubcubes R x i l)) =
      ⨆ z : cellIndex d l i, ENNReal.ofReal (J (rotCube R
        (x + (3 : ℝ) ^ l • fun a ↦ ((z.1 a : ℤ) : ℝ)) l)) := by
  let Q (z : Fin d → ℤ) := rotCube R (x + (3 : ℝ) ^ l • fun a ↦ (z a : ℝ)) l
  have he : triadicSubcubes R x i l = Q '' (cellIndex d l i) := by
    ext P
    simp only [triadicSubcubes, Q, Set.mem_ofPred_eq, Set.mem_image, eq_comm]
  set B := ⨆ z : cellIndex d l i, ENNReal.ofReal (J (Q z))
  have hB (z : cellIndex d l i) : ENNReal.ofReal (J (Q z)) ≤ B := le_iSup (fun z : cellIndex d l i ↦ ENNReal.ofReal (J (Q z))) z
  rw [he, Set.image_image]
  refine le_antisymm ?_ (iSup_le fun z ↦ ENNReal.ofReal_le_ofReal (le_csSup
    ((finite_cellIndex_of_le hl).image _).bddAbove ⟨z, z.2, rfl⟩))
  by_cases hBt : B = ∞
  · rw [hBt]; exact le_top
  · apply ENNReal.ofReal_le_of_le_toReal
    refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro b ⟨z, hz, heq⟩
    rw [← heq]
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
      ((hB ⟨z, hz⟩).trans_eq (ENNReal.ofReal_toReal hBt).symm)



private theorem rootMoment_series_tail {s s₀ cH : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s)
    (t : ℕ) {J : ℕ → ℝ} (Z : ℝ≥0∞)
    (hlevels : ∀ n, ENNReal.ofReal (J n) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s₀ * max 0 ((n : ℝ) - t))) * Z) :
    (∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * ((n + t : ℕ) : ℝ))) *
      ENNReal.ofReal (J (n + t))) ≤
        ENNReal.ofReal ((1 - (3 : ℝ) ^ (-s₀))⁻¹ * (3 : ℝ) ^ (-2 * min s cH * t)) * Z := by
  let f (n : ℕ) := (3 : ℝ) ^ (-(2 * s) * n)
  let D := (3 : ℝ) ^ (-2 * min s cH * t)
  let θ := (3 : ℝ) ^ (-s₀)
  let G := (1 - θ)⁻¹
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs₀)
  have hf n : 0 ≤ f n := Real.rpow_nonneg three_pos.le _
  have hD : 0 < D := Real.rpow_pos_of_pos three_pos _
  have htail (n : ℕ) :
      ENNReal.ofReal (f (n + t)) * ENNReal.ofReal (J (n + t)) ≤
        ENNReal.ofReal D * ENNReal.ofReal (θ ^ n) * Z := by
    refine (mul_le_mul_right (hlevels (n + t)) _).trans ?_
    have hnt : ((n + t : ℕ) : ℝ) - t = n := by push_cast; ring
    rw [hnt, max_eq_right (Nat.cast_nonneg _), ← mul_assoc,
      ← ENNReal.ofReal_mul (hf _), ← ENNReal.ofReal_mul hD.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    dsimp only [f, D, θ]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos,
      ← Real.rpow_add three_pos]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
    have ht := mul_le_mul_of_nonneg_right (min_le_left s cH) (Nat.cast_nonneg (α := ℝ) t)
    push_cast
    linarith only [hn, ht]
  change (∑' n, ENNReal.ofReal (f (n + t)) * ENNReal.ofReal (J (n + t))) ≤ _
  refine (ENNReal.tsum_le_tsum (fun n ↦ htail n)).trans_eq ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one hθ0 hθ1),
      tsum_geometric_of_lt_one hθ0 hθ1, ← ENNReal.ofReal_mul hD.le, mul_comm D G]


private theorem rootMoment_weighted_series_le {J f : ℕ → ℝ} {Y c : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hJ : ∀ n, 0 ≤ J n) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hS : HasSum (fun n ↦ c * f n * J n) Y) :
    ENNReal.ofReal Y ≤ ∑' n, ENNReal.ofReal (f n) * ENNReal.ofReal (J n) := by
  calc
    _ = ENNReal.ofReal (∑' n, c * f n * J n) := congrArg ENNReal.ofReal hS.tsum_eq.symm
    _ = ∑' n, ENNReal.ofReal (c * f n * J n) :=
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (mul_nonneg hc (hf n)) (hJ n)) hS.summable
    _ ≤ _ := ENNReal.tsum_le_tsum fun n ↦ by
      rw [← ENNReal.ofReal_mul (hf n)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (hf n) hc₁) (hJ n))

private theorem rootMoment_tsum_split_le (S : ℕ → ℝ≥0∞) (t : ℕ) :
    (∑' n, S n) ≤ (∑ n ∈ Finset.range t, S n) + (∑' n, S (n + t)) := by
  calc
    (∑' n, S n) = ⨆ j : ℕ, ∑ n ∈ Finset.range j, S n := ENNReal.tsum_eq_iSup_nat
    _ ≤ _ := iSup_le fun n ↦ by
      calc
        _ ≤ ∑ j ∈ Finset.range (t + n), S j :=
          Finset.sum_mono_set_of_nonneg (fun _ ↦ zero_le) (Finset.range_mono (Nat.le_add_left n t))
        _ = (∑ j ∈ Finset.range t, S j) + ∑ j ∈ Finset.range n, S (j + t) :=
          by simpa only [Nat.add_comm t] using Finset.sum_range_add S t n
        _ ≤ _ := add_le_add_right (ENNReal.sum_le_tsum (Finset.range n)) _

private theorem rootMoment_series_bound {s s₀ cH : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s)
    (t : ℕ) {J : ℕ → ℝ} {Y : ℝ} (hJ0 : ∀ n, 0 ≤ J n)
    (hS : HasSum (fun n : ℕ ↦ (1 - (3 : ℝ) ^ (-(2 * s))) *
      (3 : ℝ) ^ (-(2 * s) * n) * J n) Y)
    (Z : ℝ≥0∞) (far : ℕ → Prop) [DecidablePred far]
    (hlevels : ∀ n, ENNReal.ofReal (J n) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s₀ * max 0 ((n : ℝ) - t))) * Z) :
    ENNReal.ofReal Y ≤
      (∑ n ∈ Finset.range t, ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s) * n)) *
        if far n then ENNReal.ofReal (J n) else Z) +
      ENNReal.ofReal ((1 - (3 : ℝ) ^ (-s₀))⁻¹ * (3 : ℝ) ^ (-2 * min s cH * t)) * Z := by
  let f (n : ℕ) := (3 : ℝ) ^ (-(2 * s) * n)
  have hspos := hs₀.trans_le hs
  have hf n : 0 ≤ f n := Real.rpow_nonneg three_pos.le _
  let S (n : ℕ) := ENNReal.ofReal (f n) * ENNReal.ofReal (J n)
  have hY : ENNReal.ofReal Y ≤ ∑' n, S n := by
    exact rootMoment_weighted_series_le
      (J := J) (f := f) (c := 1 - (3 : ℝ) ^ (-(2 * s))) hf hJ0
      (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hspos])))
      (sub_le_self _ (Real.rpow_nonneg three_pos.le _)) hS
  have hsplit : (∑' n, S n) ≤ (∑ n ∈ Finset.range t, S n) + (∑' n, S (n + t)) :=
    rootMoment_tsum_split_le S t
  have hfinite : ∑ n ∈ Finset.range t, S n ≤
      ∑ n ∈ Finset.range t, ENNReal.ofReal (f n) *
        if far n then ENNReal.ofReal (J n) else Z := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    dsimp only [S]
    by_cases hnf : far n
    · rw [ite_eq_left hnf]
    · rw [ite_eq_right hnf]
      have hnt : (n : ℝ) ≤ t := Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.1 hn))
      have h := hlevels n
      rw [max_eq_left (sub_nonpos.mpr hnt), mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
      exact mul_le_mul_right h _
  calc
    _ ≤ ∑' n, S n := hY
    _ ≤ _ := hsplit
    _ ≤ _ := add_le_add hfinite (rootMoment_series_tail (cH := cH) hs₀ hs t Z hlevels)

/-- The decay estimate for the squared error at observation scale i and cutoff i-t. -/
theorem rootMoment_infrared_sq (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Chom A γ₀ : ℝ, 8 ≤ Chom ∧ 1 ≤ A ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ 1 / 32 → ∃ C : ℝ, 1 ≤ C ∧
        ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
          γ ≤ γ₀ → 16 * γ ≤ s₀ → A * γ ≤ 1 / 2 →
          ∀ (i : ℤ) (t : ℕ) (s : ℝ), s ∈ Set.Icc s₀ (1 / 4) →
            ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (q : ℝ),
              1 ≤ q → 2 * (q + d * t) ≤ (A * γ)⁻¹ →
              let L := i - (t : ℤ)
              let cH := (2 * Chom * Real.log 3)⁻¹
              eLpNorm (fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
                (coeffField M.nu L ω).toFun (Annealed.sigmaBar M L)) ^ 2)
                (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * q * γ * (((1 + (t : ℝ)) ^ 2) *
                  (3 : ℝ) ^ (-2 * min s cH * t) + γ)) := by
  obtain ⟨CJ, AJ, Chom, γJ, hCJ, hAJ, hChom, hγJ, hJ⟩ :=
    rootCoarseJ_level_moment d cstar hcstar
  obtain ⟨CE, γE, hCE, hγE, hE⟩ := rootHomogError_level_moment d cstar hcstar
  let A := max AJ CE
  have hA := hAJ.trans (le_max_left AJ CE)
  have hA0 := zero_lt_one.trans_le hA
  have hChom0 : 0 < Chom := (by norm_num : (0 : ℝ) < 8).trans_le hChom
  have hCJ0 := zero_lt_one.trans_le hCJ
  have hCE0 := zero_lt_one.trans_le hCE
  let cH := (2 * Chom * Real.log 3)⁻¹
  refine ⟨Chom, A, min γJ γE, hChom, hA,
    ⟨lt_min hγJ.1 hγE.1, (min_le_left _ _).trans hγJ.2⟩, fun s₀ hs₀ hs₀' ↦ ?_⟩
  let θ := (3 : ℝ) ^ (-s₀)
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs₀)
  let G := (1 - θ)⁻¹
  have hG : 0 ≤ G := inv_nonneg.mpr (sub_nonneg.mpr hθ1.le)
  let K := (3 : ℝ) ^ (Chom * Real.log 2 / 2)
  have hK : 0 ≤ K := Real.rpow_nonneg three_pos.le _
  let C₀ := CE * (s₀ / 2)⁻¹ ^ 2
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  let C₁ := CJ + K * C₀
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  obtain ⟨B, hB, hsumW⟩ := rootMoment_weight_sum_le d hs₀
  let C := 1 + (G * C₀ + C₁) * (d + 1) + CJ * AJ * B
  have hC : 1 ≤ C :=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C, hC, fun γ M hM hrot hγ₀ hγs hγA i t s hs R hR x q hq hqA ↦ ?_⟩
  let L := i - (t : ℤ)
  let σ : ℝ := Annealed.sigmaBar M L
  let a (ω : Cutoff.ShellSeq d) : CoeffField d := (coeffField M.nu L ω).toFun
  let f (n : ℕ) := (3 : ℝ) ^ (-(2 * s) * n)
  let D := (3 : ℝ) ^ (-2 * min s cH * t)
  let J (n : ℕ) (ω : Cutoff.ShellSeq d) :=
    sSup ((fun P ↦ coarseJ P (a ω) σ) '' triadicSubcubes R x i (i - (n : ℤ)))
  let Z (ω : Cutoff.ShellSeq d) := ⨆ z : cellIndex d L i,
    ENNReal.ofReal (homogErrorS (s₀ / 2) R (x + (3 : ℝ) ^ L •
      fun b ↦ ((z.1 b : ℤ) : ℝ)) L (a ω) σ) ^ 2
  let X (ω : Cutoff.ShellSeq d) := ENNReal.ofReal (homogErrorS s R x i (a ω) σ) ^ 2
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hspos := hs₀.trans_le hs.1
  have hsHalf : 0 < s₀ / 2 := by positivity
  have hσ : 0 < σ := Provider.Orlicz.sigmaBar_pos M L
  have hq0 := zero_lt_one.trans_le hq
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hf n : 0 ≤ f n := Real.rpow_nonneg three_pos.le _
  have hD : 0 < D := Real.rpow_pos_of_pos three_pos _
  have hJ0 n ω : 0 ≤ J n ω := Real.sSup_nonneg fun _ ⟨P, _, hP⟩ ↦ hP ▸ coarseJ_nonneg ..
  have hJ_eq (n : ℕ) (ω : Cutoff.ShellSeq d) :
      ENNReal.ofReal (J n ω) = ⨆ z : cellIndex d (i - (n : ℤ)) i,
        ENNReal.ofReal (coarseJ (rotCube R (x + (3 : ℝ) ^ (i - (n : ℤ)) •
          fun b ↦ ((z.1 b : ℤ) : ℝ)) (i - (n : ℤ))) (a ω) σ) :=
    ofReal_level_sup (show i - (n : ℤ) ≤ i by omega) R x (fun P ↦ coarseJ P (a ω) σ)
  have hJm n : Measurable fun ω ↦ ENNReal.ofReal (J n ω) := by
    simp_rw [hJ_eq n]
    have := (finite_cellIndex_of_le (d := d) (k := i - (n : ℤ)) (l := i) (by omega)).fintype
    exact Measurable.iSup fun z ↦ ENNReal.measurable_ofReal.comp
      (measurable_rootCoarseJ M hR _ _ L σ)
  have hZm : Measurable Z := by
    have := (finite_cellIndex_of_le (d := d) (k := L) (l := i) (by dsimp only [L]; omega)).fintype
    exact Measurable.iSup fun z ↦ (ENNReal.measurable_ofReal.comp
      (measurable_rootHomogError M hR _ _ _ hsHalf hσ)).pow_const _
  have hXm : Measurable X :=
    (ENNReal.measurable_ofReal.comp (measurable_rootHomogError M hR _ _ _ hspos hσ)).pow_const _
  have hZLp : eLpNorm Z (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (C₀ * (q + d * t) * γ) :=
    hE γ M hM hrot (hγ₀.trans (min_le_right _ _)) i t (s₀ / 2)
      ⟨by linarith only [hγs], by linarith only [hs₀']⟩ R hR x q hq
      (hqA.trans (inv_anti₀ (mul_pos hCE0 hγ)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le)))
  have ha ω : IsUniformlyElliptic (rotCube R x i) (a ω) :=
    coeffField_isUniformlyElliptic M.nu_pos L ω (rotCube_isDomain hR x i).2.1
  have hlevels n ω : ENNReal.ofReal (J n ω) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s₀ * max 0 ((n : ℝ) - t))) * Z ω := by
    by_cases hzt : Z ω = ∞
    · have hpos := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos three_pos
          (s₀ * max 0 ((n : ℝ) - t)))).ne'
      rw [hzt, ENNReal.mul_top hpos]
      exact le_top
    have hz (z) (hz : z ∈ cellIndex d L i) :
        homogErrorS (s₀ / 2) R (x + (3 : ℝ) ^ L • fun b ↦ (z b : ℝ)) L (a ω) σ ^ 2 ≤
          (Z ω).toReal := by
      have hh := le_iSup (fun z : cellIndex d L i ↦ ENNReal.ofReal (homogErrorS (s₀ / 2) R
        (x + (3 : ℝ) ^ L • fun b ↦ ((z.1 b : ℤ) : ℝ)) L (a ω) σ) ^ 2) ⟨z, hz⟩
      rw [← ENNReal.rpow_natCast _ 2, ENNReal.ofReal_rpow_of_nonneg
        (homogErrorS_nonneg hsHalf ..) (by norm_num), Real.rpow_natCast] at hh
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        (hh.trans_eq (ENNReal.ofReal_toReal hzt).symm)
    have h := rootCoarseJ_level_le_matching hR
      (show L ≤ i by dsimp only [L]; omega) (show i - (n : ℤ) ≤ i by omega)
      (ha ω) hsHalf hσ ENNReal.toReal_nonneg hz
    have he : (L : ℝ) - ((i - (n : ℤ) : ℤ) : ℝ) = (n : ℝ) - t := by
      dsimp only [L]
      push_cast
      ring
    rw [he, show 2 * (s₀ / 2) = s₀ by ring] at h
    rw [← ENNReal.ofReal_toReal hzt, ← ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _)]
    exact ENNReal.ofReal_le_ofReal h
  let far (n : ℕ) : Prop := Chom * Real.log 2 ≤ (t : ℝ) - n
  classical
  let V (n : ℕ) (ω : Cutoff.ShellSeq d) :=
    ENNReal.ofReal (f n) * if far n then ENNReal.ofReal (J n ω) else Z ω
  have hnear (n : ℕ) (hn : ¬far n) : f n ≤ K * D := by
    rw [show K * D = (3 : ℝ) ^ (Chom * Real.log 2 / 2 + -2 * min s cH * t) by
      dsimp only [K, D]
      rw [Real.rpow_add three_pos]]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left s cH) (Nat.cast_nonneg (α := ℝ) t)
    have hn' := le_of_lt (lt_of_not_ge hn)
    by_cases hn₁ : (n : ℝ) ≤ t
    · have h₂ := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr hn₁)
      linarith only [h₁, h₂, hn']
    · have h₂ := mul_le_mul_of_nonneg_left (le_of_not_ge hn₁) hspos.le
      have h₃ : 0 ≤ Chom * Real.log 2 := mul_nonneg hChom0.le (Real.log_nonneg (by norm_num))
      linarith only [h₁, h₂, h₃]

  let W (ω : Cutoff.ShellSeq d) := ∑ n ∈ Finset.range t, V n ω
  have hXW ω : X ω ≤ W ω + ENNReal.ofReal (G * D) * Z ω := by
    have h := rootMoment_series_bound (cH := cH) hs₀ hs.1 t (fun n ↦ hJ0 n ω)
      (hasSum_homogErrorS_sq hR (ha ω) hspos hσ) (Z ω) far (fun n ↦ hlevels n ω)
    dsimp only [X]
    rw [← ENNReal.rpow_natCast _ 2, ENNReal.ofReal_rpow_of_nonneg
      (homogErrorS_nonneg hspos ..) (by norm_num), Real.rpow_natCast]
    exact h
  have hqnt (n : ℕ) (hn : n ≤ t) : (q + (d : ℝ) * n) ≤ q + d * t := by
    gcongr
  have hVlp n (hn : n < t) :
      eLpNorm (V n) (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal
        (C₁ * (q + d * t) * γ * D + CJ * AJ * γ ^ 2 * (f n * (q + d * n))) := by
    by_cases hnf : far n
    · let ε := max ((3 : ℝ) ^ (-2 * cH * ((t : ℝ) - n))) (AJ * γ)
      have hAJγ := (mul_le_mul_of_nonneg_right (le_max_left AJ CE) hγ.le).trans hγA
      obtain ⟨hε, hγε, hgap⟩ := rootMoment_far_accuracy hChom0
        (zero_lt_one.trans_le hAJ) hAJγ hnf
      have hgap' : (L : ℝ) ≤ (i : ℝ) - n - Chom * |Real.log ε| := by
        dsimp only [L]
        push_cast
        linarith only [hgap]
      have hqr : q + d * n ≤ γ⁻¹ := by
        refine (hqnt n hn.le).trans ?_
        have hcap := hqA.trans (inv_anti₀ hγ (le_mul_of_one_le_left hγ.le hA))
        have hnon : 0 ≤ q + (d : ℝ) * t := by positivity
        linarith only [hcap, hnon]
      have hbound := hJ γ M hM hrot (hγ₀.trans (min_le_left _ _)) i L n ε hε hγε hgap'
        R hR x q hq hqr
      have hdisc : f n * ((3 : ℝ) ^ (-2 * cH * ((t : ℝ) - n))) ≤ D :=
        rootMoment_far_discount hn.le
      have hεle : f n * ε ≤ D + f n * (AJ * γ) := by
        dsimp only [ε]
        refine (mul_le_mul_of_nonneg_left (max_le
          (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))) (hf n)).trans ?_
        rw [mul_add]
        exact add_le_add_left hdisc _
      simp_rw [V, ite_eq_left hnf]
      rw [rootMoment_const_mul (hJm n) hq0]
      have hboundJ : eLpNorm (fun ω ↦ ENNReal.ofReal (J n ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (CJ * (q + d * n) * ε * γ) := by
        simp_rw [hJ_eq n]
        exact hbound
      refine (mul_le_mul_right hboundJ _).trans ?_
      rw [← ENNReal.ofReal_mul (hf n)]
      apply ENNReal.ofReal_le_ofReal
      have hleft := mul_le_mul_of_nonneg_left hεle
        (show 0 ≤ CJ * (q + (d : ℝ) * n) * γ by positivity)
      have hCJt : CJ * (q + (d : ℝ) * n) * γ ≤ C₁ * (q + d * t) * γ := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
      have hbound' := mul_le_mul_of_nonneg_right hCJt hD.le
      linear_combination hleft + hbound'
    · simp_rw [V, ite_eq_right hnf]
      rw [rootMoment_const_mul hZm hq0]
      refine (mul_le_mul_right hZLp _).trans ?_
      rw [← ENNReal.ofReal_mul (hf n)]
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right (hnear n hnf)
        (show 0 ≤ C₀ * (q + (d : ℝ) * t) * γ by positivity)
      have ha' : 0 ≤ CJ * AJ * γ ^ 2 * (f n * (q + (d : ℝ) * n)) :=
        mul_nonneg (by positivity) (mul_nonneg (hf n) (by positivity))
      have hb' : 0 ≤ CJ * (q + (d : ℝ) * t) * γ * D := by positivity
      dsimp only [C₁]
      linear_combination h + ha' + hb'
  have hWlp : eLpNorm W (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal
      (t * (C₁ * (q + d * t) * γ * D) + CJ * AJ * γ ^ 2 * (B * q)) := by
    have he : W = ∑ n ∈ Finset.range t, V n := funext fun ω ↦ by
      exact (Finset.sum_apply ω _ _).symm
    rw [he]
    refine (eLpNorm_sum_le hq1).trans ?_
    refine (Finset.sum_le_sum fun n hn ↦ hVlp n (Finset.mem_range.1 hn)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by have := hf n; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← Finset.mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hsumW hs.1 hq t) (by positivity)) _
  have hXZ := eLpNorm_mono_enorm (μ := M.P.toMeasure) (p := ENNReal.ofReal q)
    (g := W + (fun ω ↦ ENNReal.ofReal (G * D) * Z ω))
    hXm.aestronglyMeasurable (fun ω ↦ by
    simpa only [enorm_eq_self, Pi.add_apply] using hXW ω)
  refine hXZ.trans ((eLpNorm_add_le hq1).trans ?_)
  rw [rootMoment_const_mul hZm hq0]
  refine (add_le_add hWlp (mul_le_mul_right hZLp _)).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hG hD.le), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hqt : q + (d : ℝ) * t ≤ (d + 1) * (1 + (t : ℝ)) * q := by
    have h1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ (d : ℝ) * t by positivity)
    have h2 : 0 ≤ (d : ℝ) * q := by positivity
    have h3 : 0 ≤ (t : ℝ) * q := by positivity
    nlinarith only [h1, h2, h3]
  have hGq := mul_le_mul_of_nonneg_left hqt (show 0 ≤ G * D * C₀ * γ by positivity)
  have hCq := mul_le_mul_of_nonneg_left hqt (show 0 ≤ (t : ℝ) * C₁ * γ * D by positivity)
  have hlarge := mul_le_mul_of_nonneg_right
    (show G * C₀ + (t : ℝ) * C₁ ≤ (G * C₀ + C₁) * (1 + t) by
      have h : 0 ≤ G * C₀ * (t : ℝ) := by positivity
      nlinarith only [h, hC₁])
    (show 0 ≤ (d + 1 : ℝ) * (1 + (t : ℝ)) * q * γ * D by positivity)
  have hplus : 0 ≤ (1 + (CJ * AJ * B)) * q * γ * ((1 + (t : ℝ)) ^ 2 * D) +
      (1 + (G * C₀ + C₁) * (d + 1)) * q * γ ^ 2 := by positivity
  dsimp only [C]
  linear_combination hGq + hCq + hlarge + hplus

end AnomalousScaling.Root
