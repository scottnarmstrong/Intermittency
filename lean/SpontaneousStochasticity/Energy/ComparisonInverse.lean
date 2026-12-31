module

public import SpontaneousStochasticity.Interfaces.Compare
import SpontaneousStochasticity.Compare.InterfaceGradient
import SpontaneousStochasticity.Compare.InterfaceInverse
import SpontaneousStochasticity.Compare.Radius
import SpontaneousStochasticity.Riesz.EuclideanNormComparison

/-! # The order-64 comparison inverse on the stationary potential space -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Interfaces.Compare
open scoped ENNReal

/-- The order-64 Euclidean operator norm is an admissible common bound.
The Euclidean estimates are applied on spatial L² intersected with Lᵖ. -/
theorem block_comparison_cz (d : ℕ) (hd : 2 ≤ d) :
    IsComparisonCZ d hd (fun _ => ‖EuclideanProjection.euclideanGradientProjection64 hd‖) := by
  refine ⟨rfl, ?_⟩
  intro p hp hp64
  refine ⟨Compare.comparison_euclideanProjection64_norm_pos hd, le_rfl, ?_⟩
  intro f hf
  have hp' : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact (by norm_num : (1 : ℝ) < 2).trans_le hp
  obtain ⟨hmem, hnorm⟩ :=
    Riesz.euclideanGradientProjection_memLp_eLpNorm_le_LpNorm hd hp' ENNReal.ofReal_lt_top f hf
  refine ⟨hmem, hnorm.trans ?_⟩
  rw [ofReal_norm]
  exact mul_le_mul_left (Riesz.euclideanGradientProjectionLpNorm_le_norm64 hd hp hp64) _

/-- Apply the inverse to the stationary gradient difference with load
`R + S`, where `R` is the flux residual and `S` the clipping error.
This is the readout in sections/06-rate.tex:207–212. -/
theorem block_mollified_inverse (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ (cstar : ℝ), 0 < cstar →
      ∀ ψ, IsComparisonBump ψ →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
        ∀ {γ c1 : ℝ}, 0 < γ → γ ≤ γ₀ →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
        IsComparisonBlock γ c1 h0 →
        let h := Blocks.blockWidth c1 γ
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let Btr := clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
        ∀ (adjoint : Bool) (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
        ∀ (F V R S : Lp (HilbertVec d) 2 P.toMeasure),
        Grad.IsShellStationaryGradient P (fun ω =>
          σ • (1 : Mat d) + σ • comparisonOrient adjoint (Btr ω 0)) e F →
        isComparisonStationarySolution P Btr 1 adjoint (R + S) V →
        MemLp (R : ShellSequence d → HilbertVec d) 64 P.toMeasure →
        MemLp (S : ShellSequence d → HilbertVec d) 64 P.toMeasure →
        let G := fun ω => HilbertVec.ofVec e + F ω + V ω
        MemLp G 64 P.toMeasure ∧
          eLpNorm G 64 P.toMeasure ≤ ENNReal.ofReal Cd *
            (1 + eLpNorm R 64 P.toMeasure + eLpNorm S 64 P.toMeasure) := by
  let C := (4 / 3) * ‖EuclideanProjection.euclideanGradientProjection64 hd‖
  let Cd := max (4 / 3) C
  have hCd : 0 < Cd := (by norm_num : (0 : ℝ) < 4 / 3).trans_le (le_max_left _ _)
  refine ⟨Cd, hCd, ?_⟩
  intro cstar hcstar ψ hψ
  obtain ⟨_, γ₀, _, hg0, hg32, Hgrad⟩ := Compare.comparisonFieldIIStmt_holds ψ hψ d cstar hd hcstar
  refine ⟨γ₀, hg0, hg32, ?_⟩
  intro γ c1 hγ hsmall P hP ν m h0 hblock h σ Btr adjoint e he F V R S hF hV hR hS G
  have ⟨hF64, hFn, _⟩ := Hgrad γ c1 hγ hsmall P hP ν m h0 hblock e he adjoint F hF
  have hRS : MemLp (fun ω => R ω + S ω) 64 P.toMeasure := hR.add hS
  have hrs := Lp.coeFn_add R S
  have hH : MemLp (⇑(R + S)) (ENNReal.ofReal (64 : ℝ)) P.toMeasure := by
    rw [show ENNReal.ofReal (64 : ℝ) = 64 by norm_num]
    exact hRS.ae_eq hrs.symm
  have hInv := Compare.comparisonFieldIStmt_holds d γ cstar c1 P hP ν m h0 hblock _ (block_comparison_cz d _) ψ hψ
  obtain ⟨hV64, hVn, _⟩ := (hInv adjoint 64 (by norm_num) le_rfl (R + S) hH).2 V hV
  rw [show ENNReal.ofReal (64 : ℝ) = 64 by norm_num] at hV64 hVn
  have hVn' : eLpNorm V 64 P.toMeasure ≤ ENNReal.ofReal C *
      (eLpNorm R 64 P.toMeasure + eLpNorm S 64 P.toMeasure) := by
    refine hVn.trans (mul_le_mul_right ?_ _)
    rw [eLpNorm_congr_ae hrs]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 64)
  have he64 : MemLp (fun _ : ShellSequence d => HilbertVec.ofVec e) 64 P.toMeasure := memLp_const _
  have hen : eLpNorm (fun _ : ShellSequence d => HilbertVec.ofVec e) 64 P.toMeasure = 1 := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, he, ENNReal.ofReal_one]
  refine ⟨(he64.add hF64).add hV64, ?_⟩
  have hadd (f g : ShellSequence d → HilbertVec d) :
      eLpNorm (fun ω => f ω + g ω) 64 P.toMeasure ≤
        eLpNorm f 64 P.toMeasure + eLpNorm g 64 P.toMeasure :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 64)
  calc
    _ ≤ (1 + ENNReal.ofReal (1 / 3)) + ENNReal.ofReal C *
        (eLpNorm R 64 P.toMeasure + eLpNorm S 64 P.toMeasure) := by
      exact (hadd _ _).trans (add_le_add
        ((hadd _ _).trans (add_le_add hen.le hFn)) hVn')
    _ ≤ _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num),
        ENNReal.ofReal_one]
      rw [show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num, add_assoc]
      calc
        _ ≤ ENNReal.ofReal Cd + ENNReal.ofReal Cd *
            (eLpNorm R 64 P.toMeasure + eLpNorm S 64 P.toMeasure) :=
          add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
        _ = _ := by simp only [mul_add, mul_one]

end SpontaneousStochasticity.Energy
