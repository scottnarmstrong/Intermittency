module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import Mathlib.Analysis.Convex.Function
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Quenched.Prob

/-!
# Almost sure rates of the cell averages from their means

`sections/14-forced.tex:115`: Markov's inequality and the Borel--Cantelli lemma at countably many
orders, then Jensen's inequality and the convexity of the exponent for all real orders at once. The
random function `u` is arbitrary.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The cell averages of the mean gradients of a measurable family of continuous functions are
measurable. -/
theorem measurable_cellAvg_faceGrad {u : Ω → Vec d → ℝ} (hu : Measurable (Function.uncurry u))
    (n m : ℤ) (p : ℝ) :
    Measurable fun ω ↦ cellAvg (cellIndex d n m) fun y ↦
      vecNorm (cubeFaceGrad (latticePt n y) n (u ω)) ^ p := by
  have hface (c : Vec d) (a : Fin d) (s : ℝ) : Measurable fun ω ↦ cubeFaceAvg c n a s (u ω) := by
    have h : Measurable fun q : Ω × Vec d ↦ u q.1 (Function.update q.2 a s) :=
      hu.comp (measurable_fst.prodMk (measurable_update_left.comp measurable_snd))
    exact (h.stronglyMeasurable.integral_prod_right' (ν :=
      volume.restrict (cube c n))).measurable.const_mul _
  have hgrad (c : Vec d) : Measurable fun ω ↦ cubeFaceGrad c n (u ω) :=
    measurable_pi_iff.2 fun a ↦ ((hface c a _).sub (hface c a _)).const_mul _
  have := (finite_cellIndex d n m).fintype
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  exact (Finset.measurable_fun_sum _ fun y _ ↦ (((PiLp.continuous_toLp 2 _).norm.measurable.comp
    (hgrad _)).pow_const p)).div_const _

/-- **Almost sure rates for all orders at once.** If the means of the cell averages of `|(∇u)_Q|^p`
have the rates `ξ_p`, `p ∈ [2, P]`, with `ξ ≥ 0` convex, then almost surely the cell averages have
these rates for all real `p ∈ [2, P]`. -/
theorem ae_forall_eventually_cellAvg_le {u : Ω → Vec d → ℝ} (hu : Measurable (Function.uncurry u))
    {P : ℝ} {ξ : ℝ → ℝ}
    (hξ : ConvexOn ℝ (Set.Icc 2 P) ξ) (hξ0 : ∀ p ∈ Set.Icc 2 P, 0 ≤ ξ p)
    (hmean : ∀ p ∈ Set.Icc 2 P, ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) m) fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (u ω)) ^ p) ∂μ ≤ 3 ^ ((ξ p + ε) * N)) :
    ∀ᵐ ω ∂μ, ∀ p ∈ Set.Icc 2 P, ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop,
      cellAvg (cellIndex d (-N) m)
      (fun y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (u ω)) ^ p) ≤
        (3 : ℝ) ^ ((N : ℝ) * (ξ p + ε)) := by
  rcases lt_or_ge P 2 with hP | hP
  · exact .of_forall fun ω p hp ↦ absurd (hp.1.trans hp.2) (not_le.2 hP)
  have key (m : ℤ) := quenched_interp_ae (μ := μ) (S := fun N : ℕ ↦ cellIndex d (-N) m) (c := 1)
    (x := fun ω N y ↦ vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (u ω)))
    (fun N ↦ finite_cellIndex d (-N) m)
    (.of_forall fun ω N y ↦ vecNorm_nonneg _) two_pos hP one_pos hξ hξ0 fun r hr ε hε ↦ by
      simp only [div_one]
      refine quenched_ae_eventually_le μ (.of_forall fun N ↦
        (measurable_cellAvg_faceGrad hu (-N) m r).aemeasurable) (ξ r) hε ?_
      filter_upwards [hmean r hr m (ε / 2) (half_pos hε)] with N hN
      rwa [mul_comm (N : ℝ), ← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  filter_upwards [ae_all_iff.2 key] with ω h p hp m ε hε
  rw [← Nat.map_cast_int_atTop, eventually_map]
  simpa only [div_one, Int.cast_natCast] using h m p hp ε hε

end ScalarMultifractal.Forced
