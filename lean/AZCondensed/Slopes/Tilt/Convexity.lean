module

public import AZCondensed.Slopes.Tilt.Envelope
public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.MeasureTheory.Measure.WithDensity
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Slopes.Tilt.TerminalMoment
import AZCondensed.Slopes.Real.SumPower
import Mathlib.Tactic.Linarith

/-! # The envelope moment under the fine observation weight. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Slopes

noncomputable section

private theorem tilt_absorb_weighted_defect {D p γ C₀ : ℝ} (hD : 0 < D)
    (hp : 2 ≤ p) (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hC₀ : (4 * D) ^ 2 ≤ C₀)
    (hrange : p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹) :
    (4 / Real.sqrt γ) ^ p * (D * p * γ) ^ p ≤ 1 := by
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    have hh' : 0 < blockLength γ := Int.ceil_pos.2
      (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hc : 0 < C₀ := (show 0 < (4 * D) ^ 2 by positivity).trans_le hC₀
  have hpγ : p ^ 2 * γ ≤ C₀⁻¹ :=
    (le_mul_of_one_le_right (by positivity) hh).trans hrange
  have hs : (4 * D) ^ 2 * (p ^ 2 * γ) ≤ 1 := by
    exact (mul_le_mul hC₀ hpγ (by positivity) hc.le).trans_eq (mul_inv_cancel₀ hc.ne')
  have hs' : 4 * D * p * Real.sqrt γ ≤ 1 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le, mul_assoc]
    simpa only [one_pow] using hs
  have he : (4 / Real.sqrt γ) * (D * p * γ) = 4 * D * p * Real.sqrt γ := by
    rw [show (4 / Real.sqrt γ) * (D * p * γ) = (4 * (D * p * γ)) / Real.sqrt γ by ring]
    apply (div_eq_iff (Real.sqrt_ne_zero'.2 hγ)).2
    rw [show 4 * D * p * Real.sqrt γ * Real.sqrt γ = 4 * D * p * (Real.sqrt γ) ^ 2 by ring,
      Real.sq_sqrt hγ.le]
    ring
  rw [← Real.mul_rpow (by positivity) (by positivity), he]
  simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hs' (by linarith : 0 ≤ p)

/-- Equation (8.22). The tilted envelope excess and the weighted defect moment give the bound for
the p-moment of B in each fine cell. -/
theorem envelope_power_moment_of_inputs {d : ℕ} (K D : ℝ) (hK : 0 ≤ K) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
    ∀ C₀ : ℝ, max 256 ((4 * D) ^ 2) ≤ C₀ →
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (p γ : ℝ), 2 ≤ p → 0 < γ → γ ≤ C₀⁻¹ →
      p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
    ∀ (m L c L' : ℤ), n + 2 ≤ c → ∀ z z' : Vec d,
    let μ := M.P.toMeasure
    let A := tiltEnvelopeA M p γ m L c z z'
    let Z := observationTilt M n e' obs p z' c
    let μZ := μ.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))
    let S := fun j ↦ observationMoment M n e' obs p j 0
    let ρ := fun ω y ↦ defectObservation M n e' obs m L c z z' y ω
    0 < S c → S c < ⊤ → S c ≤ 2 * S L' →
    AEMeasurable Z μ → (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1 →
    AEMeasurable (fun ω ↦ A ω - 1) μZ →
    (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal |A ω - 1|) ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (K * Real.sqrt q / p)) →
    (∀ i ∈ cellIndex d n (c - 2),
      AEMeasurable (fun ω ↦ ρ ω (z' + (3 : ℝ) ^ n • fun j ↦ (i j : ℝ))) μ) →
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦ vecNorm (ρ ω y) ^ p) ∂μ) ≤
      ENNReal.ofReal ((D * p * γ) ^ p) * S c →
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦
      tiltEnvelopeB M n e' obs p γ m L c z z' y ω ^ p) ∂μ) ≤ ENNReal.ofReal C * S L' := by
  obtain ⟨B, hB, H⟩ := tilt_inflation_moment K hK
  let C := Real.exp 1 * B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * C, by positivity, ?_⟩
  intro C₀ hC₀ M n e' obs p γ hp hγ hγC₀ hrange m L c L' hnc z z' μ A Z μZ S ρ
    hS hSfin hcompare hmZ hZ hA hmom hρ hdefect
  have hp₀ : 0 < p := by linarith
  have hC₀₁ : 256 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hγ₁ : γ < 1 := by
    have hi : C₀⁻¹ ≤ (256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hC₀₁
    linarith only [hγC₀, hi]
  have hs : 0 < (S c).toReal := ENNReal.toReal_pos hS.ne' hSfin.ne
  let η := fun ω y ↦ vecNorm (observationVector M n e' obs z' c y ω)
  let N := fun ω ↦ latticeAverage z' n (c - 2) (fun y ↦ η ω y ^ p)
  let G := fun ω ↦ latticeAverage z' n (c - 2) (fun y ↦ vecNorm (ρ ω y) ^ p)
  let V := (4 / Real.sqrt γ) ^ p
  have hA₁ (ω) : 1 ≤ A ω := by
    unfold A tiltEnvelopeA
    have ht := matrixOperatorNorm_nonneg (freshPairMatrix M z z' L c ω - 1)
    have hf := matrixOperatorNorm_nonneg (freshPairMatrix M 0 z m L ω - 1)
    have hσ := matrixOperatorNorm_nonneg (twoLevelSigma M m L c z z' ω)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply one_le_mul_of_one_le_of_one_le <;> linarith
  have he (ω) : 1 + |A ω - 1| = A ω := by rw [abs_of_nonneg (sub_nonneg.2 (hA₁ ω))]; ring
  have hA' : AEMeasurable A μZ := by
    have heq : A = fun ω ↦ (A ω - 1) + 1 := funext fun _ ↦ by ring
    rw [heq]
    exact hA.add_const _
  have hprob : IsProbabilityMeasure μZ := ⟨by
    simp only [μZ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hZ]⟩
  have hAabs : AEMeasurable (fun ω ↦ |A ω - 1|) μZ := by
    simpa only [Real.norm_eq_abs] using hA.norm
  have hZAp : (∫⁻ ω, ENNReal.ofReal (Z ω) * ENNReal.ofReal (A ω ^ p) ∂μ) ≤ ENNReal.ofReal B := by
    have H' := H μZ p hp (fun ω ↦ A ω - 1) hA fun q hq hqp ↦ by
      rw [lintegral_withDensity_eq_lintegral_mul₀' hmZ.ennreal_ofReal
        (hAabs.ennreal_ofReal.pow_const q)]
      exact hmom q hq hqp
    simp only [he] at H'
    simpa only [lintegral_withDensity_eq_lintegral_mul₀' hmZ.ennreal_ofReal
      (hA'.pow_const p).ennreal_ofReal, Pi.mul_apply, μZ] using H'
  have hn : n ≤ c - 2 := by omega
  have hG : AEMeasurable G μ := by
    apply tilt_latticeAverage_aemeasurable hn
    intro i hi
    have hc : Continuous (vecNorm : Vec d → ℝ) :=
      continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
    exact (hc.measurable.comp_aemeasurable (hρ i hi)).pow_const _
  have hG₀ (ω) : 0 ≤ G ω :=
    tilt_latticeAverage_nonneg hn z' fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hpoint (ω) : latticeAverage z' n (c - 2) (fun y ↦ tiltEnvelopeB M n e' obs p γ m L c z z' y ω ^ p) ≤
      (Real.exp 1 * A ω ^ p) * N ω + V * G ω := by
    dsimp only [N, G]
    rw [← tilt_latticeAverage_const_mul, ← tilt_latticeAverage_const_mul, ← tilt_latticeAverage_add hn]
    apply tilt_latticeAverage_mono hn
    intro y
    have hη : 0 ≤ η ω y := vecNorm_nonneg _
    have hρ' : 0 ≤ vecNorm (ρ ω y) := vecNorm_nonneg _
    have hA₀ : 0 ≤ A ω := zero_le_one.trans (hA₁ ω)
    have hsmall : 0 < p * Real.sqrt γ := by positivity
    have h := add_rpow_le_exp_mul_rpow_add_scaled_rpow
      (mul_nonneg hA₀ hη) (div_nonneg (by positivity : 0 ≤ 2 * vecNorm (ρ ω y)) hsmall.le) hp
    rw [Real.mul_rpow hA₀ hη, ← mul_assoc,
      show 2 * p * (2 * vecNorm (ρ ω y) / (p * Real.sqrt γ)) =
        (4 / Real.sqrt γ) * vecNorm (ρ ω y) by field_simp; ring,
      Real.mul_rpow (by positivity) hρ'] at h
    exact h
  have hnormalize (ω) : ENNReal.ofReal (N ω) = S c * ENNReal.ofReal (Z ω) := by
    change ENNReal.ofReal (N ω) = S c * ENNReal.ofReal (N ω / (S c).toReal)
    calc
      _ = ENNReal.ofReal ((S c).toReal * (N ω / (S c).toReal)) := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs.ne']
      _ = _ := by rw [ENNReal.ofReal_mul hs.le, ENNReal.ofReal_toReal hSfin.ne]
  have hN₀ (ω) : 0 ≤ N ω :=
    tilt_latticeAverage_nonneg hn z' fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hsum (ω) : ENNReal.ofReal ((Real.exp 1 * A ω ^ p) * N ω + V * G ω) =
      (ENNReal.ofReal (Real.exp 1) * S c) *
        (ENNReal.ofReal (Z ω) * ENNReal.ofReal (A ω ^ p)) + ENNReal.ofReal V * ENNReal.ofReal (G ω) := by
    have ha : 0 ≤ A ω ^ p := Real.rpow_nonneg (zero_le_one.trans (hA₁ ω)) _
    have hv : 0 ≤ V := by dsimp [V]; positivity
    rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Real.exp_nonneg _) ha) (hN₀ ω))
      (mul_nonneg hv (hG₀ ω)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp 1 * A ω ^ p), ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_mul hv, hnormalize]
    ac_rfl
  have hV : ENNReal.ofReal V * ENNReal.ofReal ((D * p * γ) ^ p) ≤ 1 := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ V by dsimp [V]; positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (tilt_absorb_weighted_defect hD hp hγ hγ₁
      ((le_max_right _ _).trans hC₀) hrange)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((Real.exp 1 * A ω ^ p) * N ω + V * G ω) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpoint ω)
    _ = (ENNReal.ofReal (Real.exp 1) * S c) *
        (∫⁻ ω, ENNReal.ofReal (Z ω) * ENNReal.ofReal (A ω ^ p) ∂μ) +
        ENNReal.ofReal V * (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) := by
      simp only [hsum]
      rw [lintegral_add_right' _ (hG.ennreal_ofReal.const_mul _),
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfin.ne),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal (Real.exp 1) * S c) * ENNReal.ofReal B +
        ENNReal.ofReal V * (ENNReal.ofReal ((D * p * γ) ^ p) * S c) :=
      add_le_add (by gcongr) (by gcongr)
    _ ≤ ENNReal.ofReal C * S c := by
      rw [show ENNReal.ofReal C = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal B + 1 by
        dsimp only [C]
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_one], add_mul, one_mul, ← mul_assoc]
      exact add_le_add (le_of_eq (by ac_rfl))
        (by simpa only [one_mul] using mul_le_mul_left hV (S c))
    _ ≤ ENNReal.ofReal C * (2 * S L') := by gcongr
    _ = _ := by
      rw [mul_comm (2 : ℝ) C, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_ofNat, mul_assoc]

end

end AZCondensed.Slopes
