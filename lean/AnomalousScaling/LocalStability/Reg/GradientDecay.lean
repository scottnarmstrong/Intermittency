module

public import AnomalousScaling.LocalStability.Reg.GradientStep
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction

/-!
# Gradient energy and oscillation on shrinking balls

The comparison error at step (n) is proportional to the radius of that ball. The
energy remains bounded by summability, and the oscillation contracts at the square
root of the radius ratio.
-/

public section

namespace AnomalousScaling.LocalStability.Reg

open Homogenization MeasureTheory
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem reg_energy_recursion {M : ℕ → ℝ} {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1 / 2)
    (hstep : ∀ n, M (n + 1) + a ≤ (1 + (1 / 8) * q ^ n) * (M n + a))
    (hM : 0 ≤ M 0) :
    ∀ n, M n + a ≤ (1 + (1 - q ^ n) / 2) * (M 0 + a) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    refine (hstep n).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    rw [pow_succ]
    have hqn : 0 ≤ q ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right hq₁ hqn
    have hsq := sq_nonneg (q ^ n)
    have hcoef : (1 + 1 / 8 * q ^ n) * (1 + (1 - q ^ n) / 2) ≤
        1 + (1 - q ^ n * q) / 2 := by nlinarith only [hmul, hsq, hqn]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (add_nonneg hM ha)

/-- Decay on the concentric balls of radii (	heta^n R), when the coefficient
contrast from freezing at the centre grows at most linearly with the radius. -/
theorem exists_gradientDecay_frozen [NeZero d] :
    ∃ η t C : ℝ, 0 < η ∧ 0 < t ∧ t < 1 ∧ 0 ≤ C ∧
      ∀ (z : Vec d) {R : ℝ}, 0 < R →
        ∀ {a : CoeffField d} {u : H1Function (euclideanBall z R)}
          {f : Vec d → ℝ} {s L : ℝ},
        0 < s → symmPart (a z) = s • (1 : Mat d) →
        ContinuousOn a (euclideanBall z R) →
        0 ≤ L → L * R ≤ η →
        (∀ r : ℝ, 0 < r → r ≤ R →
          CoefficientIdentityDistanceLE (euclideanBall z r) (normalizedFrozenCoeff s a z) (L * r)) →
        IsScalarForcedWeakSolution a (euclideanBall z R) f u →
        MemScalarLInfOn (euclideanBall z R) f →
        let G := vectorNormalizedL2On (euclideanBall z R) u.grad +
          R * (s⁻¹ * scalarLInfSizeOn (euclideanBall z R) f)
        ∀ n : ℕ,
          vectorNormalizedL2On (euclideanBall z ((t ^ 2) ^ n * R)) u.grad ≤ C * G ∧
          ∃ p : Vec d,
            vectorNormalizedL2On (euclideanBall z ((t ^ 2) ^ n * R)) (fun x ↦ u.grad x - p) ≤
              C * t ^ n * G := by
  obtain ⟨C₀, hC₀, hstep⟩ := exists_gradientStep_frozen (d := d)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  let t : ℝ := min (16 * (d : ℝ))⁻¹ (2 * (C₀ + 1))⁻¹
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht₁ : t ≤ 1 / 2 := (min_le_left _ _).trans (inv_le_comm₀ (by positivity) (by norm_num) |>.2
    (by linarith))
  have htlt : t < 1 := by linarith
  let θ := t ^ 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθt : θ ≤ t := by dsimp [θ]; nlinarith
  have hθmax : θ ≤ (16 * (d : ℝ))⁻¹ := hθt.trans (min_le_left _ _)
  have hθ₁ : θ ≤ 1 / 2 := hθt.trans ht₁
  have hc : C₀ * θ ≤ t / 2 := by
    have h := min_le_right ((16 * (d : ℝ))⁻¹) ((2 * (C₀ + 1))⁻¹)
    change t ≤ _ at h
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 2 * (C₀ + 1))] at h
    have h' := mul_le_mul_of_nonneg_left h ht.le
    dsimp [θ]
    nlinarith
  let P := Real.sqrt ((θ⁻¹) ^ d)
  let A := P + 1
  let D := 4 * unitCubeDirichletPoincareExplicit d * (d : ℝ)
  let K := max 1 (A * D)
  let η := min (smallContrastThreshold d (1 / 2)) ((16 * A)⁻¹)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by
    have := unitCubeDirichletPoincareExplicit_nonneg d
    dsimp [D]
    positivity
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hη : 0 < η := by
    apply lt_min _ (by positivity)
    unfold smallContrastThreshold
    positivity
  have hηA : A * (2 * η) ≤ 1 / 8 := by
    have hh := min_le_right (smallContrastThreshold d (1 / 2)) ((16 * A)⁻¹)
    change η ≤ _ at hh
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 16 * A)] at hh
    linarith
  let M₀ := 16 * K + 2
  let B := 2 * η * M₀ + D
  let Q := max 1 (2 * (P + C₀ * θ) * B / t)
  let C := max M₀ Q
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 1 ≤ Q := le_max_left _ _
  have hC : 0 ≤ C := hM₀.trans (le_max_left _ _)
  have hBQ : (P + C₀ * θ) * B ≤ Q * t / 2 := by
    have hh := le_max_right (1 : ℝ) (2 * (P + C₀ * θ) * B / t)
    change _ ≤ Q at hh
    rw [div_le_iff₀ ht] at hh
    linarith
  refine ⟨η, t, C, hη, ht, htlt, hC, ?_⟩
  intro z R hR a u f s L hs hk ha hL hLR hcontrast hu hf G
  let r (n : ℕ) := θ ^ n * R
  let W (n : ℕ) := euclideanBall z (r n)
  let M (n : ℕ) := vectorNormalizedL2On (W n) u.grad
  let J := R * (s⁻¹ * scalarLInfSizeOn (euclideanBall z R) f)
  have hJ : 0 ≤ J := by
    have : 0 ≤ scalarLInfSizeOn (euclideanBall z R) f := ENNReal.toReal_nonneg
    dsimp [J]
    positivity
  have hM : ∀ n, 0 ≤ M n := fun n ↦ normalizedL2On_nonneg _ _
  have hG : 0 ≤ G := add_nonneg (normalizedL2On_nonneg _ _) hJ
  have hGdef : G = M 0 + J := by simp [G, M, W, r, J]
  have hr : ∀ n, 0 < r n := fun n ↦ mul_pos (pow_pos hθ n) hR
  have hrR : ∀ n, r n ≤ R := fun n ↦
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le (hθ₁.trans (by norm_num)))
  have hrsucc : ∀ n, r (n + 1) = θ * r n := fun n ↦ by
    simp only [r, pow_succ]
    ring
  have hsub : ∀ n, W n ⊆ euclideanBall z R := fun n _ hx ↦
    lt_of_lt_of_le hx (pow_le_pow_left₀ (hr n).le (hrR n) 2)
  have hLR' : ∀ n, L * r n ≤ η := fun n ↦
    (mul_le_mul_of_nonneg_left (hrR n) hL).trans hLR
  have hlip : ∀ n, scalarLInfSizeOn (W n) f ≤ scalarLInfSizeOn (euclideanBall z R) f := by
    intro n
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hsub n) le_rfl))
  have hmoves : ∀ n, let E := θ ^ n * (2 * η * M n + D * J)
      M (n + 1) ≤ M n + A * E ∧
        ∃ p' : Vec d, ∀ p : Vec d,
          vectorNormalizedL2On (W (n + 1)) (fun x ↦ u.grad x - p') ≤
            C₀ * θ * vectorNormalizedL2On (W n) (fun x ↦ u.grad x - p) +
              (P + C₀ * θ) * E := by
    intro n E
    have hop := isOpen_euclideanBall z (r n)
    have hbud := hstep z (hr n) hθ hθmax hs hk (ha.mono (hsub n)) (mul_nonneg hL (hr n).le)
      ((hLR' n).trans (min_le_left _ _)) (hcontrast _ (hr n) (hrR n))
      (hu.restrictSubset hop (hsub n)) (hf.mono_measure (Measure.restrict_mono (hsub n) le_rfl))
    have hgrad : (u.restrict hop (hsub n)).grad = u.grad := rfl
    simp only [hgrad, ← hrsucc n] at hbud
    have hE : 2 * (L * r n) * M n + D * r n * (s⁻¹ * scalarLInfSizeOn (W n) f) ≤ E := by
      have hfirst : 2 * (L * r n) * M n ≤ θ ^ n * (2 * η * M n) := by
        have hh := mul_le_mul_of_nonneg_left hLR (pow_nonneg hθ.le n)
        have hprod := mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hM n))
        dsimp only [r]
        nlinarith only [hprod]
      have hsecond := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hlip n) (inv_nonneg.mpr hs.le))
        (mul_nonneg hD (hr n).le)
      exact (add_le_add hfirst hsecond).trans_eq (by dsimp only [E, r, J]; ring)
    refine ⟨hbud.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hA.le)), ?_⟩
    obtain ⟨p', hp'⟩ := hbud.2
    exact ⟨p', fun p ↦ (hp' p).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity)))⟩
  have hrec : ∀ n, M (n + 1) + 8 * K * J ≤
      (1 + 1 / 8 * θ ^ n) * (M n + 8 * K * J) := by
    intro n
    have ha := mul_le_mul_of_nonneg_right hηA (hM n)
    have hb := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (A * D)) hJ
    have h := mul_le_mul_of_nonneg_left (add_le_add ha hb) (pow_nonneg hθ.le n)
    have hmove := (hmoves n).1
    nlinarith only [h, hmove]
  have hMa : ∀ n, M n ≤ M₀ * G := by
    intro n
    have hbound := reg_energy_recursion (by positivity : 0 ≤ 8 * K * J)
      hθ.le hθ₁ hrec (hM 0) n
    have h₁ : M n ≤ 2 * (M 0 + 8 * K * J) := calc
      _ ≤ M n + 8 * K * J := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := hbound
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hθ.le n])
        (add_nonneg (hM 0) (by positivity))
    rw [hGdef]
    dsimp only [M₀]
    nlinarith only [h₁, mul_nonneg (show 0 ≤ 16 * K by positivity) (hM 0), hJ]
  have hGJ : J ≤ G := by rw [hGdef]; exact le_add_of_nonneg_left (hM 0)
  have hosc : ∀ n, ∃ p : Vec d,
      vectorNormalizedL2On (W n) (fun x ↦ u.grad x - p) ≤ Q * t ^ n * G := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [sub_zero, pow_zero, mul_one]
      calc
        M 0 ≤ G := by rw [hGdef]; exact le_add_of_nonneg_right hJ
        _ ≤ Q * G := le_mul_of_one_le_left hG hQ
    | succ n ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨p', hp'⟩ := (hmoves n).2
      refine ⟨p', (hp' p).trans ?_⟩
      have hterm₁ := mul_le_mul_of_nonneg_left hp (mul_nonneg hC₀ hθ.le)
      have hterm₂ : 2 * η * M n + D * J ≤ B * G := by
        exact (add_le_add (mul_le_mul_of_nonneg_left (hMa n) (by positivity))
          (mul_le_mul_of_nonneg_left hGJ hD)).trans_eq (by dsimp only [B]; ring)
      have hterm₃ : θ ^ n * (2 * η * M n + D * J) ≤ t ^ n * (B * G) :=
        mul_le_mul (pow_le_pow_left₀ hθ.le hθt _) hterm₂
          (add_nonneg (mul_nonneg (by positivity) (hM n)) (mul_nonneg hD hJ)) (by positivity)
      have hdata := add_le_add hterm₁ (mul_le_mul_of_nonneg_left hterm₃
        (add_nonneg hP (mul_nonneg hC₀ hθ.le)))
      have hc₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ Q * t ^ n * G by positivity)
      have hc₂ := mul_le_mul_of_nonneg_right hBQ (show 0 ≤ t ^ n * G by positivity)
      rw [pow_succ]
      nlinarith only [hdata, hc₁, hc₂]
  intro n
  obtain ⟨p, hp⟩ := hosc n
  exact ⟨(hMa n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG),
    p, hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.le n)) hG)⟩

end

end AnomalousScaling.LocalStability.Reg
