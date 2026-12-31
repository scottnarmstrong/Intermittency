module

public import IntermittentField.Signed.Pairing.IndicatorCube
public import IntermittentField.Signed.Pairing.FunPairing
public import IntermittentField.Signed.Rep.Linear
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.IsSobolevPairing
import AnomalousScaling.Model.Core.Facts
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Inviscid.Negative.Reg.Carrier

/-!
# The pairing of `𝟙_{A_*} E_{ik}` with the viscous representation is `|A_*| 𝔹^{(0,ν)}_{A_*}`

`sections/07-inviscid.tex:183-184`. For `ν > 0` and `s < 1/2` (`A_* = □_{-2}`), the `H^{-s}`–`H^s` pairing of
`Φ ↦ ⟨Φ, 𝟙_D J^ν_0⟩` with `𝟙_{A_*} E_{ik}` exists and equals `|A_*| (𝔹^{(0,ν)}_{A_*})_{ik}`
(`sgmean_isSobolevPairing_visc`).
-/

public section

open MeasureTheory Homogenization Filter Topology SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix

namespace IntermittentField

variable {d : ℕ}

/-- The entries of `𝟙_{A_*} E_{ik}` lie in `H^s` for `s < 1/2`, and it has compact support. -/
theorem sgmean_entries {s : ℝ} (hs : s < 1 / 2) (i k : Fin d) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
      (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator (fun _ ↦ Matrix.single i k (1 : ℝ)) x) ∧
    ∀ i' k', ∃ C, HasSobolevNormLE s (fun y : Vec d ↦
      (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator (fun _ ↦ Matrix.single i k (1 : ℝ))
        (WithLp.toLp 2 y) i' k') C := by
  refine ⟨?_, fun i' k' ↦ ?_⟩
  · have hK : IsCompact (WithLp.toLp 2 '' closure (cube (0 : Vec d) (-2))) :=
      (((cube_isDomain (0 : Vec d) (-2)).2.1).isCompact_closure).image (PiLp.continuous_toLp 2 _)
    refine HasCompactSupport.intro hK fun x hx ↦ Set.indicator_of_notMem (fun hxA ↦ hx ?_) _
    exact ⟨WithLp.ofLp x, subset_closure hxA, rfl⟩
  · obtain ⟨C, hC⟩ := sgpair_indicator_cube hs (0 : Vec d) (-2)
    have h := ivreg_hasSobolevNormLE_lin (Matrix.single i k (1 : ℝ) i' k') 0 hC hC
    refine ⟨|Matrix.single i k (1 : ℝ) i' k'| * C + |(0 : ℝ)| * C, ?_⟩
    have e : (fun y : Vec d ↦ (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator
        (fun _ ↦ Matrix.single i k (1 : ℝ)) (WithLp.toLp 2 y) i' k') = fun x ↦
        Matrix.single i k (1 : ℝ) i' k' * (cube (0 : Vec d) (-2)).indicator (fun _ ↦ (1 : ℝ)) x +
        0 * (cube (0 : Vec d) (-2)).indicator (fun _ ↦ (1 : ℝ)) x := by
      funext y
      by_cases hy : y ∈ cube (0 : Vec d) (-2) <;> simp [Set.indicator, hy]
    rw [e]
    exact h

/-- The entries of `𝟙_D J^ν_0` are `L²`. -/
theorem sgmean_memLp [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (i k : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) i k) 2 := by
  choose u w hw using fun k : Fin d ↦ ivneg_affine_solution (d := d) ⟨ν, hν⟩ ω (Pi.single k 1)
  have h1 : MemLp ((cube (0 : Vec d) 0).indicator (fun y ↦ gradMatrix hν 0 ω y i k)) 2 volume :=
    (memLp_indicator_iff_restrict (cube_isDomain (d := d) 0 0).1.measurableSet).2
      (sgrep_memLp_gradMatrix hν ω k i (hw k).2.2.1 (hw k).2.2.2.2)
  convert h1.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d)) using 1
  funext x
  by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) 0 <;> simp [Set.indicator, hx]

/-- `⟨𝟙_{A_*} E_{ik}, 𝟙_D J^ν_0⟩ = |A_*| (𝔹^{(0,ν)}_{A_*})_{ik}` (`A_* = □_{-2}`). -/
theorem sgmean_funPairing_eq [NeZero d] {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d) (i k : Fin d) :
    funPairing (fun x : EuclideanSpace ℝ (Fin d) ↦
      (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) =
    (volume (cube (0 : Vec d) (-2))).toReal * cubeMatrix hν 0 0 (cube (0 : Vec d) (-2)) ω i k := by
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := by simpa using cube_sub_two_subset (0 : Vec d) 0
  have hA := (cube_isDomain (d := d) 0 (-2)).1.measurableSet
  have h1 : ∀ x : EuclideanSpace ℝ (Fin d), frob
      ((WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
      ((cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)) =
      (cube (0 : Vec d) (-2)).indicator (fun y ↦ gradMatrix hν 0 ω y i k) (WithLp.ofLp x) := by
    intro x
    by_cases hx : WithLp.ofLp x ∈ cube (0 : Vec d) (-2)
    · simp [frob_eq_sum_entries, Set.indicator, hx, hAD hx, Matrix.single_apply, ite_and]
    · simp [frob_eq_sum_entries, Set.indicator, hx]
  have hpos := ENNReal.toReal_pos (volume_cube_pos (0 : Vec d) (-2)).ne' (volume_cube_lt_top 0 (-2)).ne
  unfold funPairing
  simp only [h1]
  rw [sgrep_integral_ofLp (fun y ↦ (cube (0 : Vec d) (-2)).indicator (fun y ↦ gradMatrix hν 0 ω y i k) y),
    integral_indicator hA]
  change _ = _ * ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ * ∫ y in cube (0 : Vec d) (-2),
    gradMatrix hν 0 ω y i k)
  field_simp

/-- **The pairing at `ν > 0`**: for `0 ≤ s < 1/2`, `⟨𝟙_D J^ν_0, 𝟙_{A_*} E_{ik}⟩_{H^{-s},H^s} =
|A_*| (𝔹^{(0,ν)}_{A_*})_{ik}`. -/
theorem sgmean_isSobolevPairing_visc [NeZero d] {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 2) {ν : ℝ}
    (hν : 0 < ν) (ω : ℤ → ShellField d) (i k : Fin d) :
    IsSobolevPairing s (fun Φ ↦ funPairing (testMatrix Φ)
      (fun x ↦ (cube (0 : Vec d) 0).indicator (gradMatrix hν 0 ω) (WithLp.ofLp x)))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (WithLp.ofLp ⁻¹' cube (0 : Vec d) (-2)).indicator (fun _ ↦ Matrix.single i k (1 : ℝ)) x)
      ((volume (cube (0 : Vec d) (-2))).toReal * cubeMatrix hν 0 0 (cube (0 : Vec d) (-2)) ω i k) := by
  rw [← sgmean_funPairing_eq hν ω i k]
  exact sgpair_funPairing hs0 (sgmean_entries hs i k).1 (sgmean_memLp hν ω) (sgmean_entries hs i k).2

end IntermittentField
