module

public import IntermittentField.Exponents.Projections.Continuous
import IntermittentField.Exponents.Oscillation.Sum.Mono
import IntermittentField.Exponents.Oscillation.Sum.Bridge
import IntermittentField.Exponents.Oscillation.Sum.Holder

/-!
# Step 2 of Lemma 8.5, for one cube and one realization (08:190-194)

For `u` continuous: `M(z + □_i; u)^p ≤ C ∑_{j ≥ 0} 3^{-(p+1)j/2} A_{max(j, j₀)}`, where `A_n` is the
average over the depth-`n` cells `R` of `z + □_i` of `|P_n∇u|^p` (the face gradient on `R`; for `u = u⁰_0[ξ]` it is `𝔹_R ξ`). It combines `exproj_poincare_inviscid`, the
monotonicity of the face moments in the depth (Jensen), and the weighted Hölder inequality over the depths.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `A_n`: the average over the depth-`n` cells `R` of `z + □_i` of `|P_n∇u|^p`. -/
@[expose] noncomputable def exoscMoment (u : Vec d → ℝ) (z : Vec d) (i : ℤ) (p : ℝ) (n : ℕ) : ℝ :=
  descendantsAverage (originCube d i) n fun R ↦
    vecNorm (cubeFaceGrad (z + latticePt R.scale R.index) R.scale u) ^ p

theorem exosc_moment_mono {u : Vec d → ℝ} (hu : Continuous u) (z : Vec d) (i : ℤ) {p : ℝ} (hp : 1 ≤ p)
    {j j' : ℕ} (h : j ≤ j') : exoscMoment u z i p j ≤ exoscMoment u z i p j' := by
  have := exosc_faceMoment_mono i (φ := fun y ↦ u (z + y)) (hu.comp (by fun_prop)) hp h
  unfold exoscMoment
  simpa only [cubeFaceGrad_translate] using this

omit [NeZero d] in
/-- Power-mean inequality over the depth-`n` cells: `(⨍ |G|²)^{p/2} ≤ ⨍ |G|^p`. -/
theorem exosc_sqrt_moment_le (u : Vec d → ℝ) (z : Vec d) (i : ℤ) {p : ℝ} (hp : 2 ≤ p) (n : ℕ) :
    (√(descendantsAverage (originCube d i) n fun R ↦
      vecNormSq (cubeFaceGrad (z + latticePt R.scale R.index) R.scale u))) ^ p ≤
      exoscMoment u z i p n := by
  set s := descendantsAtDepth (originCube d i) n
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 (descendantsAtDepth_nonempty _ n).card_pos
  set v : TriadicCube d → ℝ :=
    fun R ↦ vecNorm (cubeFaceGrad (z + latticePt R.scale R.index) R.scale u)
  have hv0 : ∀ R, 0 ≤ v R := fun R ↦ by simp [v, vecNorm]
  have hsq : ∀ R, vecNormSq (cubeFaceGrad (z + latticePt R.scale R.index) R.scale u) = v R ^ 2 :=
    fun R ↦ (vecNorm_sq_eq_vecNormSq _).symm
  have h := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ ↦ (s.card : ℝ)⁻¹) (fun R ↦ v R ^ 2)
    (fun _ _ ↦ (inv_pos.2 hc).le) (by simp [Finset.sum_const, hc.ne']) (fun R _ ↦ by positivity)
    (p := p / 2) (by linarith)
  have e : ∀ R, (v R ^ 2) ^ (p / 2) = v R ^ p := fun R ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hv0 R)]; congr 1; push_cast; ring
  simp only [e] at h
  have hA : descendantsAverage (originCube d i) n (fun R ↦
      vecNormSq (cubeFaceGrad (z + latticePt R.scale R.index) R.scale u)) =
        ∑ R ∈ s, (s.card : ℝ)⁻¹ * v R ^ 2 := by
    simp only [descendantsAverage, hsq, Finset.mul_sum]; rfl
  have hX : 0 ≤ ∑ R ∈ s, (s.card : ℝ)⁻¹ * v R ^ 2 :=
    Finset.sum_nonneg fun R _ ↦ mul_nonneg (inv_pos.2 hc).le (sq_nonneg _)
  rw [hA, Real.sqrt_eq_rpow, ← Real.rpow_mul hX, show 1 / 2 * p = p / 2 by ring]
  refine h.trans_eq ?_
  simp only [exoscMoment, descendantsAverage, Finset.mul_sum]
  rfl

/-- `M(z + □_i; u)^p ≤ C ∑_{n ≥ 0} ρ^n A_{max(n, j₀)}`, `ρ = 3^{-(p+1)/2}` (Step 2 of Lemma 8.5). -/
theorem exosc_osc_pow_le (d : ℕ) [NeZero d] :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p : ℝ, 2 ≤ p → ∀ (i : ℤ) (z : Vec d) (u : Vec d → ℝ), Continuous u → ∀ j₀ : ℕ,
      ENNReal.ofReal (cubeOscillation (cube z i) i u) ^ p ≤
        ENNReal.ofReal (C₁ ^ p * ((1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ (p - 1)) *
          ∑' n : ℕ, ENNReal.ofReal (((3 : ℝ) ^ (-((p + 1) / 2))) ^ n * exoscMoment u z i p (max n j₀)) := by
  obtain ⟨C₁, hC₁, H⟩ := exproj_poincare_cont d
  refine ⟨C₁, hC₁, fun p hp i z u hu j₀ ↦ ?_⟩
  set r : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set Q := originCube d i with hQ
  set β : ℕ → ℝ := fun n ↦ √(descendantsAverage Q n fun R ↦
    vecNormSq (cubeFaceGrad (z + latticePt R.scale R.index) R.scale u)) with hβ
  have h3 : ∀ n : ℕ, (3 : ℝ) ^ (-(n : ℝ)) = r ^ n * r ^ n := fun n ↦ by
    rw [← mul_pow, hr, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have key : ENNReal.ofReal (cubeOscillation (cube z i) i u) ≤
      ENNReal.ofReal C₁ * ∑' n : ℕ, ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r ^ n * β n) := by
    rw [exosc_cubeOscillation_eq i z hu, ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]
    have h := H z i u hu 0
    dsimp only at h
    simp only [zero_add, cubeFaceDepthSeminorm, cubeFaceGrad_translate, Real.rpow_eq_pow] at h
    have hs : cubeScaleFactor Q = (3 : ℝ) ^ i := rfl
    have e1 : (3 : ℝ) ^ (-i) * (C₁ * (3 : ℝ) ^ i) = C₁ := by
      rw [zpow_neg]; field_simp
    calc ENNReal.ofReal ((3 : ℝ) ^ (-i)) * ENNReal.ofReal
          ((cubeBesovDepthAverage Q 2 (fun y ↦ u (z + y)) 0) ^ (1 / 2 : ℝ))
        ≤ ENNReal.ofReal ((3 : ℝ) ^ (-i)) * (ENNReal.ofReal (C₁ * cubeScaleFactor Q) * ∑' n : ℕ,
            ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ)) * β n)) := by
          gcongr
      _ = ENNReal.ofReal C₁ * ∑' n : ℕ, ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r ^ n * β n) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _), hs, e1]
          congr 1
          refine tsum_congr fun n ↦ ?_
          rw [h3, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hτ : ∑' n : ℕ, ENNReal.ofReal (r ^ n) ≤ ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (summable_geometric_of_lt_one hr0.le hr1),
      tsum_geometric_of_lt_one hr0.le hr1]
  have hp1 : 1 < p := by linarith
  have h2 := exosc_tsum_rpow_le hp1 (fun n ↦ ENNReal.ofReal (r ^ n)) (fun n ↦ ENNReal.ofReal (r ^ n * β n)) hτ
  have hterm : ∀ n : ℕ, ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r ^ n * β n) ^ p ≤
      ENNReal.ofReal (((3 : ℝ) ^ (-((p + 1) / 2))) ^ n * exoscMoment u z i p (max n j₀)) := fun n ↦ by
    have hb0 : 0 ≤ β n := Real.sqrt_nonneg _
    have hβp : β n ^ p ≤ exoscMoment u z i p (max n j₀) :=
      (exosc_sqrt_moment_le u z i hp n).trans (exosc_moment_mono hu z i (by linarith) (le_max_left _ _))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : r ^ n * (r ^ n) ^ p = ((3 : ℝ) ^ (-((p + 1) / 2))) ^ n := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [Real.mul_rpow (by positivity) hb0, ← mul_assoc, e]
    exact mul_le_mul_of_nonneg_left hβp (by positivity)
  have hC : ENNReal.ofReal C₁ ^ p = ENNReal.ofReal (C₁ ^ p) := ENNReal.ofReal_rpow_of_nonneg hC₁.le (by linarith)
  have hT : ENNReal.ofReal (1 - r)⁻¹ ^ (p - 1) = ENNReal.ofReal (((1 - r)⁻¹) ^ (p - 1)) :=
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (by linarith)) (by linarith)
  calc ENNReal.ofReal (cubeOscillation (cube z i) i u) ^ p
      ≤ (ENNReal.ofReal C₁ * ∑' n : ℕ, ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r ^ n * β n)) ^ p :=
        ENNReal.rpow_le_rpow key (by linarith)
    _ = ENNReal.ofReal C₁ ^ p * (∑' n : ℕ, ENNReal.ofReal (r ^ n) * ENNReal.ofReal (r ^ n * β n)) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
    _ ≤ ENNReal.ofReal C₁ ^ p * (ENNReal.ofReal (1 - r)⁻¹ ^ (p - 1) * ∑' n : ℕ, ENNReal.ofReal (r ^ n) *
          ENNReal.ofReal (r ^ n * β n) ^ p) := by gcongr
    _ ≤ ENNReal.ofReal C₁ ^ p * (ENNReal.ofReal (1 - r)⁻¹ ^ (p - 1) * ∑' n : ℕ, ENNReal.ofReal
          (((3 : ℝ) ^ (-((p + 1) / 2))) ^ n * exoscMoment u z i p (max n j₀))) := by
        gcongr with n
        exact hterm n
    _ = _ := by rw [hC, hT, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end IntermittentField
