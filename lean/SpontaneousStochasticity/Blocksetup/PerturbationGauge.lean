module

public import SpontaneousStochasticity.Interfaces.Perturb
public import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Blocks.DerivativeTails
import SpontaneousStochasticity.Blocks.MomentTools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Pointwise

/-! # The perturbation gauge of a smooth shell band -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open Homogenization Homogenization.IndependentSums MeasureTheory
open Interfaces.Perturb
open scoped NNReal ENNReal Matrix.Norms.Elementwise

private theorem blocksetup_shell_fderivWithin {d : ℕ} (f : ShellField d)
    (Q : Set (Vec d)) (hQ : UniqueDiffOn ℝ Q) {x : Vec d} (hx : x ∈ Q) :
    fderivWithin ℝ f Q x = f.deriv x :=
  (f.hasFDerivAt x).hasFDerivWithinAt.fderivWithin (hQ x hx)

/-- The shell derivative is Lipschitz on the closed parent cube. -/
theorem blocksetup_shell_derivative_lipschitz {d : ℕ} (f : ShellField d)
    (z : Vec d) (r : ℝ) (hr : 0 < r) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fderivWithin ℝ f (closure (openCube z r)))
      (closure (openCube z r)) := by
  let Q := closure (openCube z r)
  have he : Q = Metric.closedBall z (r / 2) := Classical.closure_openCube_eq_supClosedBall z hr
  have hc : Convex ℝ Q := he ▸ convex_closedBall _ _
  have hK : IsCompact Q := he ▸ isCompact_closedBall _ _
  have hint : (interior Q).Nonempty := by
    refine ⟨z, ?_⟩
    rw [he]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (half_pos hr))
  have hQ := uniqueDiffOn_convex hc hint
  have hb : BddAbove (Set.range fun x : Q => ‖f.secondDeriv x.1‖) :=
    (hK.image f.secondDeriv.continuous.norm).bddAbove.mono
      (by rintro _ ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩)
  obtain ⟨M, hM⟩ := hb
  let L : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  refine ⟨L, ?_⟩
  have hD : LipschitzOnWith L f.deriv Q := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (f.deriv_hasFDerivAt x).differentiableAt) _ hc
    intro x hx
    change ‖fderiv ℝ (f.deriv : Vec d → ShellField.MatrixDerivative d) x‖ ≤ max 0 M
    erw [(f.deriv_hasFDerivAt x).fderiv]
    exact (hM ⟨⟨x, hx⟩, rfl⟩).trans (le_max_right _ _)
  intro x hx y hy
  rw [blocksetup_shell_fderivWithin f Q hQ hx, blocksetup_shell_fderivWithin f Q hQ hy]
  exact hD hx hy

/-- At scale at least m, the perturbation gauge is bounded by the Lipschitz
gauge of the normalized shell. The latter uses both derivatives at the
observation scale. -/
theorem blocksetup_skewPerturbationGauge_le {d : ℕ} (f : ShellField d)
    (z : Vec d) {m j : ℤ} (hm : m ≤ j) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ skewPerturbationDerivativeSize m (openCube z ((3 : ℝ) ^ j)) σ f ∧
    skewPerturbationDerivativeSize m (openCube z ((3 : ℝ) ^ j)) σ f ≤
      Blocks.blockDerivativeLipschitzSize j z (ShellField.scale σ⁻¹ f) := by
  let Q := openCube z ((3 : ℝ) ^ j)
  let c := σ⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hσ.le
  have ho : IsOpen Q := by
    change IsOpen (openCube z ((3 : ℝ) ^ j))
    rw [Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.isOpen_ball
  have hIn (x : Q) : fderivWithin ℝ f (closure Q) x.1 = f.deriv x.1 :=
    (fderivWithin_of_mem_nhds (Filter.mem_of_superset (ho.mem_nhds x.2) subset_closure)).trans
      ((f.hasFDerivAt x.1).fderiv)
  have hD (x : Q) : fderiv ℝ (ShellField.scale c f : Vec d → Mat d) x.1 =
      c • f.deriv x.1 :=
    ((ShellField.scale c f).hasFDerivAt x.1).fderiv.trans (ShellField.scale_deriv c f x.1)
  let D := ⨆ x : Q, ShellField.matrixDerivativeNorm (f.deriv x.1)
  let E := ⨆ p : {p : Q × Q // p.1 ≠ p.2}, ShellField.matrixDerivativeNorm
        (f.deriv p.1.1.1 - f.deriv p.1.2.1) / euclideanDist p.1.1.1 p.1.2.1
  have hD0 : 0 ≤ D := Real.iSup_nonneg fun _ => ShellField.matrixDerivativeNorm_nonneg _
  have hE0 : 0 ≤ E := Real.iSup_nonneg fun _ =>
    div_nonneg (ShellField.matrixDerivativeNorm_nonneg _) (euclideanDist_nonneg _ _)
  have he (x y : Vec d) : euclideanDist x y = Book.Ch02.vecNorm (x - y) :=
    euclideanNorm_eq_norm_ofVec _
  have hScale : Blocks.blockDerivativeLipschitzSize j z (ShellField.scale c f) =
      (3 : ℝ) ^ j * (c * D) + (3 : ℝ) ^ (2 * j) * (c * E) := by
    unfold Blocks.blockDerivativeLipschitzSize
    have hs (x y : Q) : c • f.deriv x.1 - c • f.deriv y.1 =
        c • (f.deriv x.1 - f.deriv y.1) := (smul_sub c _ _).symm
    simp only [hD, hs, matrixDerivativeNorm_smul_of_nonneg hc, mul_div_assoc,
      ← he, ← Real.mul_iSup_of_nonneg hc]
    rfl
  have hGauge : skewPerturbationDerivativeSize m Q σ f =
      c * ((3 : ℝ) ^ m * D + (3 : ℝ) ^ (2 * m) * E) := by
    unfold skewPerturbationDerivativeSize
    simp only [hIn]
    rfl
  rw [hGauge, hScale]
  refine ⟨mul_nonneg hc (add_nonneg (mul_nonneg (by positivity) hD0)
    (mul_nonneg (by positivity) hE0)), ?_⟩
  rw [mul_add, mul_left_comm c, mul_left_comm c]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hm) (mul_nonneg hc hD0))
    (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
      (mul_nonneg hc hE0))

/-- The order-p bound for the Lipschitz gauge of a normalized shell band
on the enlarged range of observation scales. -/
theorem blocksetup_band_lipschitz_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m a b j : ℤ),
      0 ≤ a → a < b → (b : ℝ) ≤ γ⁻¹ → j ≤ m + a + 3 →
      ∀ z : Vec d, eLpNorm (fun ω => Blocks.blockDerivativeLipschitzSize j z
        (Blocks.normalizedUpperBlock P hP ν m b a ω)) (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal C := by
  obtain ⟨γ₀, D, hγ₀, h32, hD, htail⟩ := Blocks.normalized_upperBlock_derivative_tail d cstar hcstar
  let B := max 1 ((d : ℝ) ^ 3)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨γ₀, hγ₀, h32, fun p hp => ?_⟩
  have hC : 0 < gammaMomentConst 2 * Real.sqrt p * (27 * (B * D)) :=
    mul_pos (mul_pos (gammaMomentConst_pos (by norm_num)) (Real.sqrt_pos.2 (zero_lt_one.trans_le hp)))
      (mul_pos (by norm_num) (mul_pos hB hD))
  refine ⟨_, hC, ?_⟩
  intro γ hγ hsmall P hP ν m a b j ha hab hb hj z
  let H := fun ω => Blocks.blockDerivativeLipschitzSize j z (Blocks.normalizedUpperBlock P hP ν m b a ω)
  have hH : Measurable H := Blocks.normalizedUpperBlock_derivativeLipschitzSize_measurable P hP ν m b a j z
  have hH0 (ω) : 0 ≤ H ω := Blocks.blockDerivativeLipschitzSize_nonneg j z _
  have hbound (ω : ShellSequence d) : H ω ≤ B *
      Blocks.blockDerivativeSize j z (Blocks.normalizedUpperBlock P hP ν m b a ω) := by
    unfold H
    rw [Blocks.normalizedUpperBlock_eq_shellField]
    exact Blocks.blockDerivativeLipschitzSize_le _ _ _
  have htail' := IsBigOWith.const_mul hB.le (htail γ hγ hsmall P hP ν m a b j ha hab hb hj z)
  have hγ1 : γ ≤ 1 := hsmall.trans (h32.trans (by norm_num))
  have hsqrt := Real.sqrt_le_one.mpr hγ1
  have hp3 : (3 : ℝ) ^ (j - m - a) ≤ 27 := by
    have H := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show j - m - a ≤ 3 by omega)
    norm_num at H
    exact H
  have hscale : B * (D * Real.sqrt γ * (3 : ℝ) ^ (j - m - a)) ≤ 27 * (B * D) := by
    calc
      _ ≤ B * (D * 1 * 27) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hD.le) hp3 (by positivity) (by positivity)) hB.le
      _ = _ := by ring
  exact Blocks.eLpNorm_le_of_gammaTwo hH hH0 (by positivity) hp
    ((htail'.of_le hbound).mono_scale hscale)

end SpontaneousStochasticity.Blocksetup
