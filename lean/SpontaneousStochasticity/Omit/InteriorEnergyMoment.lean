module

public import SpontaneousStochasticity.Omit.InteriorRemainder
import SpontaneousStochasticity.Omit.HarmonicMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Integrating the signed interior energy estimate -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Homogenization.Book.Ch02 MeasureTheory Algsuperdiff.Section4.Support
open Interfaces.Energy Pairing
open scoped ENNReal

/-- On the common oscillation and load event, the energy of the sum
of the harmonic and zero-trace responses is bounded by an order-four
majorant. The factor δ controls both the large-cube load and oscillation. -/
theorem exists_omission_interior_energy_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] (j : ℤ) (a : Ω → Homogenization.Book.Ch03.CoeffFamily d) (ν σ β δ A E B₀ X₀ : ℝ),
      0 < ν → 0 < σ → 0 < β → β ≤ 1 / 4 → 0 ≤ δ → 0 ≤ A → 0 ≤ E → 0 ≤ B₀ → 0 ≤ X₀ →
      let Q := originCube d j
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (j - 1))
      let K := fun ω => ((a ω).coeffOn Q).toCoeffField
      let L := fun ω => σ * (lambdaSq Q (1 / 4) (.finite 2) (a ω))⁻¹
      let G := fun ω => LambdaS Q (1 / 4) (a ω) / σ + σ / lambdaS Q (1 / 4) (a ω)
      MemLp L 12 μ → eLpNorm L 12 μ ≤ ENNReal.ofReal A →
      ∀ (Z B X : Ω → ℝ),
      MemLp Z 24 μ → eLpNorm Z 24 μ ≤ ENNReal.ofReal E → (∀ ω, G ω ≤ Z ω) →
      MemLp B 12 μ → eLpNorm B 12 μ ≤ ENNReal.ofReal (B₀ * δ) →
      MemLp X 6 μ → eLpNorm X 6 μ ≤ ENNReal.ofReal (X₀ * δ) →
      ∃ D W : Ω → ℝ, MemLp D 4 μ ∧
        eLpNorm D 4 μ ≤ ENNReal.ofReal (C * (E ^ 2 * (X₀ + (1 + A) * B₀) + (1 + A) * B₀) * δ) ∧
        MemLp W 6 μ ∧ eLpNorm W 6 μ ≤ ENNReal.ofReal (C * (1 + A) * B₀ * δ) ∧
        ∀ ω (F : Vec d → Vec d) (w : H10Function U) (η : H1Function U),
          (∀ᵐ x ∂volume.restrict U, symmPart (K ω x) = ν • (1 : Mat d)) →
          IsZeroTraceDirichletRhsWeakSolution (K ω) U w (-F) →
          IsDivFormWeakSolutionOn (K ω) U η 0 → ContinuousOn F (closure U) →
          ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
            pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal (B ω) →
          (3 : ℝ) ^ (-j) * normalizedL2On U (fun x =>
            (η + w.toH1Function).toFun x - volumeAverage U (η + w.toH1Function).toFun) ≤ X ω →
          blockNormalizedEnergy ν σ V (η + w.toH1Function).grad ≤ D ω ∧
          blockNormalizedEnergy ν σ V η.grad ≤ D ω ∧
          blockNormalizedEnergy ν σ U w.toH1Function.grad ≤ W ω ∧
          (3 : ℝ) ^ (-j) * normalizedL2On U w.toH1Function.toFun ≤ W ω := by
  obtain ⟨c, hc, H⟩ := exists_omission_interior_remainder d
  let k := 1 + c
  have hk : 0 < k := by dsimp only [k]; linarith
  refine ⟨c * k, mul_pos hc hk, ?_⟩
  intro Ω _ μ _ j a ν σ β δ A E B₀ X₀ hν hσ hβ hβq hδ hA hE hB₀ hX₀ Q U V K L G
    hL hLn Z B X hZ hZn hZpt hB hBn hX hXn
  have hL₀ (ω : Ω) : 0 ≤ L ω := mul_nonneg hσ.le
    (inv_nonneg.mpr (lambdaSq_finite_nonneg Q (a ω) (by norm_num) (by norm_num)))
  have hb (ω : Ω) : 0 ≤ |B ω| := abs_nonneg _
  have hx (ω : Ω) : 0 ≤ |X ω| := abs_nonneg _
  have hBabs : MemLp (fun ω => |B ω|) 12 μ := hB.abs
  have hXabs : MemLp (fun ω => |X ω|) 6 μ := hX.abs
  have hBabsn : eLpNorm (fun ω => |B ω|) 12 μ ≤ ENNReal.ofReal (B₀ * δ) := by
    calc
      _ = eLpNorm B 12 μ := by simpa only [Real.norm_eq_abs] using eLpNorm_norm B hB.aestronglyMeasurable
      _ ≤ _ := hBn
  have hXabsn : eLpNorm (fun ω => |X ω|) 6 μ ≤ ENNReal.ofReal (X₀ * δ) := by
    calc
      _ = eLpNorm X 6 μ := by simpa only [Real.norm_eq_abs] using eLpNorm_norm X hX.aestronglyMeasurable
      _ ≤ _ := hXn
  let J := (fun _ : Ω => (1 : ℝ)) + L
  have hJ : MemLp J 12 μ := (memLp_const (1 : ℝ)).add hL
  have hJn : eLpNorm J 12 μ ≤ ENNReal.ofReal (1 + A) := by
    apply (eLpNorm_add_le (f := fun _ : Ω => (1 : ℝ)) (g := L) (by norm_num)).trans
    have hconst : eLpNorm (fun _ : Ω => (1 : ℝ)) 12 μ = 1 := by
      rw [eLpNorm_const (1 : ℝ) (by norm_num) (by exact NeZero.ne _)]
      simp
    rw [hconst, ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
    exact add_le_add le_rfl hLn
  let : ENNReal.HolderTriple 12 12 6 := by
    have htriple : (12 : ℝ).HolderTriple 12 6 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using htriple.ennrealOfReal
  let W := c • (J * fun ω => |B ω|)
  have hW : MemLp W 6 μ := (hJ.smul hBabs).const_smul c
  let wsize := c * (1 + A) * B₀
  have hWn : eLpNorm W 6 μ ≤ ENNReal.ofReal (wsize * δ) := by
    change eLpNorm (c • (J * fun ω => |B ω|)) 6 μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le]
    refine (mul_le_mul' le_rfl ((eLpNorm_smul_le_mul_eLpNorm hJ.aestronglyMeasurable
      hBabs.aestronglyMeasurable).trans (mul_le_mul' hJn hBabsn))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (add_nonneg zero_le_one hA), ← ENNReal.ofReal_mul hc.le]
    congr 1
    dsimp only [wsize]
    ring
  let S := (fun ω => |X ω|) + W
  have hS : MemLp S 6 μ := hXabs.add hW
  have hSn : eLpNorm S 6 μ ≤ ENNReal.ofReal ((X₀ + wsize) * δ) := by
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add hXabsn hWn).trans_eq ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hX₀ hδ) (mul_nonneg (by dsimp only [wsize]; positivity) hδ), add_mul]
  let R := fun ω => c * Z ω ^ 2 * S ω
  have Hm := omission_harmonic_majorant hZ hS hE hc.le hZn hSn
  have hR : MemLp R 4 μ := Hm.1
  have hRn : eLpNorm R 4 μ ≤ ENNReal.ofReal (c * E ^ 2 * ((X₀ + wsize) * δ)) := Hm.2
  let D := R + c • W
  have hW4n : eLpNorm W 4 μ ≤ ENNReal.ofReal (wsize * δ) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ 6)).trans hWn
  have hWn' : eLpNorm W 6 μ ≤ ENNReal.ofReal (c * k * (1 + A) * B₀ * δ) := by
    refine hWn.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [wsize]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right hc.le))
        (add_nonneg zero_le_one hA)) hB₀) hδ
  refine ⟨D, W, hR.add ((hW.mono_exponent (by norm_num)).const_smul c), ?_, hW, hWn', ?_⟩
  · have Hch : eLpNorm (c • W) 4 μ ≤ ENNReal.ofReal (c * (wsize * δ)) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le, ENNReal.ofReal_mul hc.le]
      exact mul_le_mul' le_rfl hW4n
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add hRn Hch).trans ?_)
    have hw₀ : 0 ≤ wsize := by dsimp only [wsize]; positivity
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : 0 ≤ c * E ^ 2 * X₀ * c * δ := by positivity
    have h₂ : 0 ≤ c * E ^ 2 * ((1 + A) * B₀) * δ := by positivity
    have h₃ : 0 ≤ c * ((1 + A) * B₀) * δ := by positivity
    dsimp only [wsize, k] at *
    linarith only [h₁, h₂, h₃]
  intro ω F w η hs hw hη hF hload hx'
  have hWpt : 0 ≤ W ω := mul_nonneg hc.le (mul_nonneg (add_nonneg zero_le_one (hL₀ ω)) (hb ω))
  have hG₀ : 0 ≤ G ω := by
    apply add_nonneg
    · exact div_nonneg (LambdaSq_finite_nonneg Q (a ω) (by norm_num) (by norm_num)) hσ.le
    · exact div_nonneg hσ.le (lambdaSq_finite_nonneg Q (a ω) (by norm_num) (by norm_num))
  have HE := H j (a ω) F ν σ β |B ω| |X ω| (W ω) hν hσ hβ hβq (hb ω)
    w η hs hw hη hF (hload.trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) (hx'.trans (le_abs_self _)) (by
      change c * (1 + L ω) * |B ω| ≤ c * ((1 + L ω) * |B ω|)
      rw [mul_assoc])
  have hRpt : c * G ω ^ 2 * (|X ω| + W ω) ≤ R ω :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG₀ (hZpt ω) _) hc.le) (add_nonneg (hx ω) hWpt)
  exact ⟨HE.1.trans (add_le_add hRpt le_rfl), HE.2.1.trans
    (hRpt.trans (le_add_of_nonneg_right (mul_nonneg hc.le hWpt))), HE.2.2⟩

end SpontaneousStochasticity.Omit
