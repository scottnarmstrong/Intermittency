module

public import SpontaneousStochasticity.LocalBlock.CrudeChild
public import SpontaneousStochasticity.LocalBlock.GroupMultiplicity
import SpontaneousStochasticity.LocalBlock.FinePartition
import all SpontaneousStochasticity.LocalBlock.CrudeScore
import SpontaneousStochasticity.LocalBlock.GaugeComparison

/-! # The uniform per-parent crude estimate -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open Interfaces.Dirmean Interfaces.Blocksetup Pairing PairingScaling
open scoped ENNReal Matrix.Norms.Elementwise

private theorem localBlock_groupGauge_le {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h : ℤ) (y : Vec d) (ω : ShellSequence d) (C : ℝ) (hC : 0 ≤ C)
    (hD : Blocks.blockDerivativeSize (m + 1) y (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ 2) :
    let U := openCube y ((3 : ℝ) ^ (m + 1))
    let σ := (effectiveDiffusivity P hP m ν).1
    let H : CoeffField d := finiteShellIncrement ω m (m + h)
    (3 + ENNReal.ofReal C * forcingHolderGauge m σ U H).toReal ≤ 3 + 2 * C ∧
    (3 + ENNReal.ofReal C * forcingHolderGauge m σ U (-H)).toReal ≤ 3 + 2 * C := by
  intro U σ H
  have hH : ContDiff ℝ 2 H := localBlock_upperIncrement_contDiff m h ω
  have hG := localBlock_forcingGauge_le_derivativeSize H hH m (m + 1) (by omega) y
    (effectiveDiffusivity P hP m ν).2
  have hN : σ⁻¹ • H = Blocks.normalizedUpperBlock P hP ν m h 0 ω := by
    unfold Blocks.normalizedUpperBlock H σ
    rw [add_zero]
    rfl
  rw [hN] at hG
  have hG' := hG.trans (ENNReal.ofReal_le_ofReal hD)
  have han : (3 : ℝ≥0∞) + ENNReal.ofReal C * forcingHolderGauge m σ U H ≤ ENNReal.ofReal (3 + 2 * C) := by
    refine (add_le_add le_rfl (mul_le_mul_right hG' _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC, add_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_add (by positivity)
      (by norm_num)]
    congr 1
    ring
  have h := (ENNReal.toReal_mono ENNReal.ofReal_ne_top han).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  exact ⟨h, by rw [localBlock_forcingGauge_neg]; exact h⟩

/-- The signed child integrals in a parent group are bounded by one
full-carrier score average. The test size is kept as a factor, permitting
the same estimate for the discarded outer layer and for the error from
freezing the top test at the parent center. -/
theorem localBlock_groupCrude_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (_hγ : 0 < γ) (ν : {v : ℝ // 0 < v}) (ω : OmegaReg d γ)
      (Creg : ℝ) (m h k k1 : ℤ) (_hh : 0 ≤ h) (_hk : 0 ≤ k) (_hk1 : 0 ≤ k1)
      (Z : Finset (Fin d → ℤ)),
      let b := (3 : ℝ) ^ (m + k - 1)
      let y (l : Fin d → ℤ) : Vec d := b • fun i => (l i : ℝ)
      let x (i : Fin d → ℤ) : Vec d := (3 : ℝ) ^ (m - 1) • fun j => (i j : ℝ)
      let Q (l : Fin d → ℤ) := openCube (y l) ((3 : ℝ) ^ (m + k))
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1))
      let W := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + k1))
      let σ := (effectiveDiffusivity P hP m ν).1
      let st := (effectiveDiffusivity P hP (m + h) ν).1
      let β := Creg * Real.sqrt γ
      let K := pairingLocalCutoffField (m + h) 0 ω.1
      0 ≤ β → β ≤ 1 / 4 → β + γ ≤ 1 →
      (3 : ℝ) ^ (β * (h : ℝ)) ≤ 2 →
      3 / 5 * σ ≤ st → st ≤ 5 / 3 * (3 : ℝ) ^ (γ * (h : ℝ)) * σ →
      (Z.card : ℝ) ≤ ((3 : ℝ) ^ (k1 + 1)) ^ d →
      (∀ a, openCube a ((3 : ℝ) ^ (m + 1)) ⊆ V →
        Blocks.blockDerivativeSize (m + 1) a (Blocks.normalizedUpperBlock P hP ν m h 0 ω.1) ≤ 2) →
      ∀ (u v : H1Function V) (F G : Vec d → Vec d),
        IsLocalPairingSolution (m + h) β ν st K u F →
        IsLocalPairingSolution (m + h) β ν st (pairingAdjoint K) v G →
      ∀ (t : (Fin d → ℤ) → Vec d → ℝ) (Δ : ℝ), 0 ≤ Δ →
        (∀ l ∈ Z, ContDiff ℝ 1 (t l) ∧ HasCompactSupport (t l) ∧
          tsupport (t l) ⊆ Q l ∧ tsupport (t l) ⊆ V ∧ pairingTestSize m (t l) ≤ ENNReal.ofReal Δ) →
        (∀ l ∈ Z, ∀ i ∈ localBlock_fineNeighbors m k (y l),
          (openCube (x i) ((3 : ℝ) ^ m) ∩ tsupport (t l)).Nonempty →
          openCube (x i) ((3 : ℝ) ^ (m + 1)) ⊆ V) →
        |(ν.1 / st) * (volume W).toReal⁻¹ * ∑ l ∈ Z,
          ∫ a in Q l, t l a * vecDot (u.grad a) (v.grad a)| ≤
          C * Δ * localBlock_scoreAverage hP Creg m ν (localBlock_groupNeighbors m k (Z.image y)) ω.1 := by
  classical
  obtain ⟨C₀, hC₀, HC⟩ := localBlock_crudeChild_le d
  obtain ⟨Cχ, hCχ, Hχ⟩ := localBlock_finePartition d hd
  let B := 3 + 2 * C₀
  let C := (5 / 3) * Cχ * B ^ 2 * (7 : ℝ) ^ d * (21 : ℝ) ^ d
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro γ cstar P hP hγ ν ω Creg m h k k1 hh hk hk1 Z b y x Q V W σ st β K
    hβ hβ₁ hβγ hscale hst₀ hst hZ hUpper u v F G hu hv t Δ hΔ ht hwin
  obtain ⟨χ, hχ, _⟩ := Hχ m
  have hs : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hst' : 0 < st := (effectiveDiffusivity P hP (m + h) ν).2
  let a := (3 : ℝ) ^ m
  let q := (volume (openCube (0 : Vec d) a)).toReal
  let qc := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (m + k)))).toReal
  let qW := (volume W).toReal
  have hvolScale (r : ℤ) (a : Vec d) : (volume (openCube a ((3 : ℝ) ^ r))).toReal = ((3 : ℝ) ^ r) ^ d := by
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hq : 0 < q := by dsimp only [q, a]; rw [hvolScale]; positivity
  have hqc : 0 < qc := by dsimp only [qc]; rw [hvolScale]; positivity
  have hqW : 0 < qW := by dsimp only [qW, W]; rw [hvolScale]; positivity
  let f (z : Vec d) := (localPairingRandomScore hP Creg m ν z ω.1).toReal
  let Y := localBlock_groupNeighbors m k (Z.image y)
  let J (l : Fin d → ℤ) := ∫ a in Q l, t l a * vecDot (u.grad a) (v.grad a)
  have hJ (l : Fin d → ℤ) (hl : l ∈ Z) : |(ν.1 / σ) * (qc⁻¹ * J l)| ≤
      q / qc * Cχ * Δ * B ^ 2 * ∑ i ∈ localBlock_fineNeighbors m k (y l), f (x i) := by
    obtain ⟨htD, htc, hQ, hV, htS⟩ := ht l hl
    have hh' := HC hP hγ ν ω Creg m h k hh (y l) Cχ χ (t l) hχ htD htc
      hQ hV hβ hβ₁ hβγ hscale hst B hB (fun i hi hmeet => by
        have hsub := hwin l hl i hi hmeet
        exact ⟨hsub, localBlock_groupGauge_le hP ν m h (x i) ω.1 C₀ hC₀.le (hUpper _ hsub)⟩)
      u v F G hu hv
    have hvol : (volume (Q l)).toReal = qc := by dsimp only [Q, qc]; rw [hvolScale, hvolScale]
    change |(ν.1 / σ) * ((volume (Q l)).toReal⁻¹ * J l)| ≤ _ at hh'
    rw [hvol, max_eq_left hCχ.le] at hh'
    have hT := (ENNReal.toReal_mono ENNReal.ofReal_ne_top htS).trans_eq (ENNReal.toReal_ofReal hΔ)
    refine hh'.trans ?_
    change q / qc * Cχ * (pairingTestSize m (t l)).toReal * B ^ 2 *
      (∑ i ∈ localBlock_fineNeighbors m k (y l), f (x i)) ≤ _
    gcongr
  have hsum : ∑ l ∈ Z, ∑ i ∈ localBlock_fineNeighbors m k (y l), f (x i) ≤
      (7 : ℝ) ^ d * ∑ z ∈ Y, f z :=
    localBlock_groupNeighbor_sum_le m k hk Z f (fun _ => ENNReal.toReal_nonneg)
  have hcard : q / qW * (Y.card : ℝ) ≤ (21 : ℝ) ^ d :=
    localBlock_groupNeighbor_volume_card_le m k k1 hk hk1 Z hZ
  let Yv := localBlock_scoreAverage hP Creg m ν Y ω.1
  have hY₀ : 0 ≤ Yv := by
    unfold Yv localBlock_scoreAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hsumY : ∑ z ∈ Y, f z = (Y.card : ℝ) * Yv := by
    by_cases hz : Y.card = 0
    · simp [Finset.card_eq_zero.mp hz]
    · have hY : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hz
      change _ = (Y.card : ℝ) * ((Y.card : ℝ)⁻¹ * ∑ z ∈ Y, f z)
      rw [← mul_assoc, mul_inv_cancel₀ hY, one_mul]
  have hR : σ / st ≤ (5 / 3 : ℝ) := (div_le_iff₀ hst').2 (by linarith only [hst₀])
  change |(ν.1 / st) * qW⁻¹ * ∑ l ∈ Z, J l| ≤ C * Δ * Yv
  calc
    _ = (σ / st * (qc / qW)) * |∑ l ∈ Z, (ν.1 / σ) * (qc⁻¹ * J l)| := by
      simp only [← Finset.mul_sum]
      simp only [abs_mul, abs_of_nonneg (div_nonneg ν.2.le hst'.le),
        abs_of_nonneg (inv_nonneg.mpr hqW.le), abs_of_nonneg (div_nonneg ν.2.le hs.le),
        abs_of_nonneg (inv_nonneg.mpr hqc.le)]
      field_simp
    _ ≤ (σ / st * (qc / qW)) * ∑ l ∈ Z, |(ν.1 / σ) * (qc⁻¹ * J l)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (σ / st * (qc / qW)) * ∑ l ∈ Z,
        (q / qc * Cχ * Δ * B ^ 2) * ∑ i ∈ localBlock_fineNeighbors m k (y l), f (x i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJ) (by positivity)
    _ ≤ (σ / st * (qc / qW)) * ((q / qc * Cχ * Δ * B ^ 2) * ((7 : ℝ) ^ d * ∑ z ∈ Y, f z)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = (σ / st) * (q / qW * (Y.card : ℝ)) * (Cχ * Δ * B ^ 2 * (7 : ℝ) ^ d * Yv) := by
      rw [hsumY]
      field_simp
    _ ≤ _ := by
      have hh := mul_le_mul hR hcard (by positivity) (by norm_num)
      exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by dsimp only [C]; ring)

end SpontaneousStochasticity.LocalBlock
