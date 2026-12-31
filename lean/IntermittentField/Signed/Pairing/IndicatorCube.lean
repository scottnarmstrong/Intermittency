module

public import IntermittentField.Signed.Pairing.Cube
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# `𝟙_{A}` lies in `H^s` for a cube `A` and `s < 1/2`

`sections/07-inviscid.tex:183`: the squared Gagliardo seminorm of `𝟙_{A_*}` is finite for `s < 1/2`. Order
`0 < s < 1/2` is the Gagliardo–Bessel comparison of SS together with the finiteness of the energy of a box
(`sgpair_energy_box_ne_top`); `s ≤ 0` follows by monotonicity in the order.
-/

public section

namespace IntermittentField

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Fractional Homogenization
open scoped ENNReal

variable {d : ℕ}

/-- `𝟙_{□}` is in `H^s`, `0 < s < 1/2`: the Gagliardo seminorm is finite. -/
private theorem sgpair_indicator_cube_pos {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 2) (c : Vec d) (n : ℤ) :
    ∃ C, HasSobolevNormLE s ((AnomalousScaling.cube c n).indicator fun _ ↦ (1 : ℝ)) C := by
  have hr : 0 < (3 : ℝ) ^ n / 2 := by positivity
  have hcube : AnomalousScaling.cube c n = Metric.ball c ((3 : ℝ) ^ n / 2) := by
    ext y
    rw [AnomalousScaling.mem_cube_iff_norm_sub_lt, Metric.mem_ball, dist_eq_norm]
  have hg : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (AnomalousScaling.cube c n).indicator (fun _ ↦ (1 : ℝ)) (WithLp.ofLp x)) =
      (sgpairBox c ((3 : ℝ) ^ n / 2)).indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    rw [hcube]
    simp [sgpairBox, Set.indicator]
  have hmem : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      (AnomalousScaling.cube c n).indicator (fun _ ↦ (1 : ℝ)) (WithLp.ofLp x)) 2 volume := by
    rw [hg]
    refine memLp_indicator_const 2 (sgpair_measurableSet_box _ _) 1 (Or.inr ?_)
    rw [sgpair_volume_box c hr]
    exact ENNReal.ofReal_ne_top
  obtain ⟨K, hK0, hKt, -, hback⟩ := exists_hasSobolevNormLE_fractional_comparison d hs0 (by linarith)
  set f := (AnomalousScaling.cube c n).indicator fun _ ↦ (1 : ℝ) with hf
  have hX : fractionalNormSq s f ≠ ⊤ := by
    unfold fractionalNormSq
    refine (ENNReal.add_lt_top.2 ⟨?_, ?_⟩).ne
    · exact ENNReal.pow_lt_top hmem.eLpNorm_lt_top
    · show fractionalEnergy s volume (fun x : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp x)) < ⊤
      rw [hf, hg]
      exact (sgpair_energy_box_ne_top hs0 hs c hr).lt_top
  have hmem' : MemLp f 2 volume := by
    have := hmem.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))
    simpa [Function.comp_def] using this
  refine ⟨_, hback f (Real.sqrt (fractionalNormSq s f).toReal) (Real.sqrt_nonneg _) hmem' ?_⟩
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hX]

/-- **`𝟙_{A} ∈ H^s(ℝ^d)` for a cube `A` and `s < 1/2`** (07:183, in SS's Bessel carrier). -/
theorem sgpair_indicator_cube {s : ℝ} (hs : s < 1 / 2) (c : Vec d) (n : ℤ) :
    ∃ C, HasSobolevNormLE s ((AnomalousScaling.cube c n).indicator fun _ ↦ (1 : ℝ)) C := by
  by_cases h : s ≤ 1 / 4
  · obtain ⟨C, hC⟩ := sgpair_indicator_cube_pos (s := 1 / 4) (by norm_num) (by norm_num) c n
    exact ivreg_hasSobolevNormLE_mono h hC
  · exact sgpair_indicator_cube_pos (by linarith) hs c n

end IntermittentField
