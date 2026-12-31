module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Multiscale.NormalizedNorms
public import Homogenization.Sobolev.W1p.Definitions
import AnomalousScaling.Ext.Statements.CubeSobolev
import AnomalousScaling.Ext.Statements.GradientDiagonal
import AnomalousScaling.Ext.Statements.GradientEmbedding
import AnomalousScaling.Ext.Statements.NegativeBesov
import Homogenization.Sobolev.Foundations.PoincareW1p.ConvexApproxTendsto
import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import Homogenization.Sobolev.Fractional.GagliardoLeBesov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The Sobolev-Poincaré inequality on cubes, for `1 ≤ p < d`

Display (C.5) of ABK26 at `s = 1`: for `1 ≤ p < d` and `f ∈ W^{1,p}(□_m)`,
`‖f - (f)‖_{L^{pd/(d-p)}} ≤ C(p, d) 3^m ‖∇f‖_{L^p}`, in the normalized norms. The exponent `p = 1`
is included. ABK26 writes `s ∈ (0, 1]` with the Gagliardo seminorm; for `s = 1` the seminorm
`[f]_{W^{1,p}}` is the norm of the gradient. The case `s < 1` is in `FractionalSobolev`.

The proof applies the Sobolev inequality of Gagliardo and Nirenberg to smooth approximations of
`f - (f)`, and bounds `‖f - (f)‖_{L^p}` by the diagonal estimate with the negative Besov norm of the
gradient, whose means are at most `‖∇f‖_{L^p}`.
-/

public section

open MeasureTheory Homogenization Filter
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal Topology

namespace AnomalousScaling

variable {d : ℕ}

private instance (Q : TriadicCube d) : IsProbabilityMeasure (normalizedCubeMeasure Q) :=
  ⟨normalizedCubeMeasure_apply_univ Q⟩

/-! ### The Poincaré inequality -/

private theorem enorm_vecNorm_cubeAverageVec_le (R : TriadicCube d) {F : Vec d → Vec d}
    (hF : Integrable F (normalizedCubeMeasure R)) :
    ‖vecNorm (cubeAverageVec R F)‖ₑ ≤ ∫⁻ x, ‖vecNorm (F x)‖ₑ ∂normalizedCubeMeasure R := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm
  have h : (WithLp.toLp 2 (cubeAverageVec R F) : EuclideanSpace ℝ (Fin d)) =
      ∫ y, e (F y) ∂normalizedCubeMeasure R := by
    rw [e.integral_comp_comm]
    refine congrArg e (funext fun i ↦ ?_)
    rw [cubeAverageVec, cubeAverage_eq_integral_normalizedCubeMeasure,
      eval_integral fun i ↦ Integrable.eval hF i]
  have h1 : ∀ v : Vec d, ‖vecNorm v‖ₑ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ₑ :=
    fun v ↦ enorm_norm _
  simp only [h1, h]
  exact enorm_integral_le_lintegral_enorm _

private theorem ofReal_cubeMeansNorm_le (Q : TriadicCube d) {p : ℝ} (hp : 1 ≤ p)
    {F : Vec d → Vec d} (hF : ∀ i, IntegrableOn (fun x ↦ F x i) (cubeSet Q))
    (hm : AEStronglyMeasurable (fun x ↦ vecNorm (F x)) (normalizedCubeMeasure Q)) (k : ℕ) :
    ENNReal.ofReal (cubeMeansNorm Q p F k) ≤
      eLpNorm (fun x ↦ vecNorm (F x)) (ENNReal.ofReal p) (normalizedCubeMeasure Q) := by
  have hp0 : 0 < p := by linarith
  have hF' : IntegrableOn F (cubeSet Q) := Integrable.of_eval hF
  have hm' : AEStronglyMeasurable (fun x ↦ vecNorm (F x)) (volume.restrict (cubeSet Q)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous.norm
      |>.comp_aestronglyMeasurable hF'.aestronglyMeasurable
  have hone : ∀ R ∈ descendantsAtDepth Q k,
      ENNReal.ofReal (vecNorm (cubeAverageVec R F) ^ p) ≤
        ∫⁻ x, ‖vecNorm (F x)‖ₑ ^ p ∂normalizedCubeMeasure R := by
    intro R hR
    have hsub := cubeSet_subset_of_mem_descendantsAtDepth hR
    have hFR : Integrable F (normalizedCubeMeasure R) :=
      Integrable.smul_measure (hF'.mono_set hsub) ENNReal.ofReal_ne_top
    have hmR : AEStronglyMeasurable (fun x ↦ vecNorm (F x)) (normalizedCubeMeasure R) :=
      (hm'.mono_measure (Measure.restrict_mono hsub le_rfl)).smul_measure _
    have h1 : ‖vecNorm (cubeAverageVec R F)‖ₑ ≤
        eLpNorm (fun x ↦ vecNorm (F x)) (ENNReal.ofReal p) (normalizedCubeMeasure R) :=
      ((enorm_vecNorm_cubeAverageVec_le R hFR).trans
        (eLpNorm_one_eq_lintegral_enorm hmR).ge).trans
        (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.2 hp))
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hmR,
      ENNReal.toReal_ofReal hp0.le] at h1
    rw [← ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp0.le,
      ← Real.enorm_of_nonneg (vecNorm_nonneg _)]
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h2
  have hsum : ENNReal.ofReal (cubeMeansNorm Q p F k ^ p) ≤
      ∫⁻ x, ‖vecNorm (F x)‖ₑ ^ p ∂normalizedCubeMeasure Q := by
    rw [← descendantsENNAverage_lintegral_normalizedCubeMeasure_eq Q k, cubeMeansNorm_rpow Q hp0]
    have hcard : (0 : ℝ) < (descendantsAtDepth Q k).card :=
      Nat.cast_pos.2 (descendantsAtDepth_nonempty Q k).card_pos
    change ENNReal.ofReal (((descendantsAtDepth Q k).card : ℝ)⁻¹ *
      ∑ R ∈ descendantsAtDepth Q k, vecNorm (cubeAverageVec R F) ^ p) ≤ _
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Real.rpow_nonneg (vecNorm_nonneg _) _]
    unfold descendantsENNAverage
    gcongr with R hR
    exact hone R hR
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le]
  have h := ENNReal.rpow_le_rpow hsum (one_div_nonneg.2 hp0.le)
  rwa [← ENNReal.ofReal_rpow_of_nonneg (cubeMeansNorm_nonneg Q p F k) hp0.le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h

private theorem integrableOn_grad {Q : TriadicCube d} {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p)) (i : Fin d) :
    IntegrableOn (fun x ↦ u.grad x i) (cubeSet Q) := by
  have : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := by
    rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top Q).ne
  rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  exact (u.gradMemLp i).integrable (ENNReal.one_le_ofReal.2 hp)

private theorem aestronglyMeasurable_vecNorm_grad {Q : TriadicCube d} {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p)) :
    AEStronglyMeasurable (fun x ↦ vecNorm (u.grad x)) (normalizedCubeMeasure Q) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.continuous.norm
    |>.comp_aestronglyMeasurable
      (Integrable.of_eval (integrableOn_grad hp u)).aestronglyMeasurable).smul_measure _

/-- The Poincaré inequality in `L^p`, `1 ≤ p < ∞`, on every triadic cube. -/
private theorem exists_poincare (d : ℕ) [NeZero d] {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d)
      (u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p)),
      eLpNorm (cubeFluctuation Q u) (ENNReal.ofReal p) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * cubeScaleFactor Q) *
          eLpNorm (fun x ↦ vecNorm (u.grad x)) (ENNReal.ofReal p) (normalizedCubeMeasure Q) := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fluctuation_le_negBesov_diagonal d
  have hp0 : 0 < p := by linarith
  set ρ : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hS : 1 ≤ (1 - ρ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith)
  refine ⟨C * p / (1 / 2) * (1 - ρ)⁻¹, by positivity, fun Q u ↦ ?_⟩
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  set L := cubeScaleFactor Q
  set N := eLpNorm (fun x ↦ vecNorm (u.grad x)) (ENNReal.ofReal p) (normalizedCubeMeasure Q)
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((L / 3 ^ k) ^ (1 - 1 / 2 : ℝ) *
      cubeMeansNorm Q p u.grad k) ^ p ≤
        ENNReal.ofReal ρ ^ k * (ENNReal.ofReal (L ^ (1 / 2 : ℝ)) * N) ^ p := by
    intro k
    have he : (L / 3 ^ k) ^ (1 - 1 / 2 : ℝ) = ρ ^ k * L ^ (1 / 2 : ℝ) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.div_rpow hQ.le (by positivity), hρ,
        Real.rpow_neg (by norm_num), inv_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num),
        mul_comm (k : ℝ)]
      ring
    rw [he, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ0.le]
    gcongr
    · have h1 : ENNReal.ofReal ρ ^ k ≤ 1 :=
        pow_le_one' (ENNReal.ofReal_le_one.2 hρ1.le) k
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge h1 hp
    · exact ofReal_cubeMeansNorm_le Q hp (integrableOn_grad hp u)
        (aestronglyMeasurable_vecNorm_grad hp u) k
  have hB : negBesovESeminorm Q (1 - 1 / 2) p p u.grad ≤
      ENNReal.ofReal ((1 - ρ)⁻¹) * (ENNReal.ofReal (L ^ (1 / 2 : ℝ)) * N) := by
    have hsum := ENNReal.tsum_le_tsum hterm
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ hρ0.le, ← ENNReal.ofReal_inv_of_pos (by linarith)] at hsum
    refine (ENNReal.rpow_le_rpow hsum (one_div_nonneg.2 hp0.le)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    gcongr
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hS)
      ((div_le_one hp0).2 hp)
  refine (h Q (1 / 2) p (by norm_num) (by norm_num) hp u).trans ((mul_le_mul' le_rfl hB).trans ?_)
  have hs : 0 ≤ (1 - ρ)⁻¹ := by linarith
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl
  calc C * p / (1 / 2) * L ^ (1 / 2 : ℝ) * (1 - ρ)⁻¹ * L ^ (1 / 2 : ℝ)
      = C * p / (1 / 2) * (1 - ρ)⁻¹ * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hQ, add_halves, Real.rpow_one]

/-! ### The Sobolev inequality -/

/-- The Sobolev inequality for a `C¹` function, with the partial derivatives. -/
private theorem eLpNorm_sobolev_le (Q : TriadicCube d) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) :
    eLpNorm g (ENNReal.ofReal (p * d / (d - p))) (normalizedCubeMeasure Q) ≤
      eLpNorm g (ENNReal.ofReal p) (normalizedCubeMeasure Q) +
        ∑ i, ENNReal.ofReal (p * (d - 1) / (d - p) * cubeScaleFactor Q) *
          eLpNorm (fun x ↦ fderiv ℝ g x (basisVec i)) (ENNReal.ofReal p)
            (normalizedCubeMeasure Q) := by
  have hp0 : 0 < p := by linarith
  have hd1 : (1 : ℝ) < d := hp.trans_lt hpd
  have hq0 : 0 < p * d / (d - p) := div_pos (by positivity) (by linarith)
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  set K : ℝ := p * (d - 1) / (d - p) * cubeScaleFactor Q with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ p * (d - 1) / (d - p) :=
      div_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
    positivity
  set D : Fin d → Vec d → ℝ := fun i x ↦ fderiv ℝ g x (basisVec i) with hD
  have hDc : ∀ i, Continuous (D i) := fun i ↦
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let G : Vec d → ℝ := fun x ↦ ‖g x‖ + ∑ i, K * ‖D i x‖
  have hGc : Continuous G := hg.continuous.norm.add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hDc i).norm)
  have hop : ∀ x, ‖fderiv ℝ g x‖ ≤ ∑ i, ‖D i x‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      fun v ↦ ?_
    have hv : v = ∑ i, v i • basisVec i := by
      ext j
      simp [basisVec, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
  have hmain := lintegral_enorm_rpow_sobolev_le Q hp hpd hg
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  calc eLpNorm g (ENNReal.ofReal (p * d / (d - p))) (normalizedCubeMeasure Q)
      ≤ eLpNorm G (ENNReal.ofReal p) (normalizedCubeMeasure Q) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
            hg.continuous.aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
            hGc.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le]
        refine hmain.trans ?_
        gcongr with x
        have hs : 0 ≤ ∑ i, K * ‖D i x‖ :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg hK0 (norm_nonneg _)
        rw [Real.enorm_of_nonneg (add_nonneg (norm_nonneg _) hs),
          ENNReal.ofReal_add (norm_nonneg _) hs, ofReal_norm, ← ofReal_norm (fderiv ℝ g x),
          ← ENNReal.ofReal_mul hK0, ← Finset.mul_sum]
        gcongr
        exact hop x
    _ ≤ eLpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (normalizedCubeMeasure Q) +
        ∑ i, eLpNorm (fun x ↦ K * ‖D i x‖) (ENNReal.ofReal p) (normalizedCubeMeasure Q) := by
        refine (eLpNorm_add_le hp1).trans ?_
        gcongr
        have := eLpNorm_sum_le (μ := normalizedCubeMeasure Q) (p := ENNReal.ofReal p)
          (s := Finset.univ) (f := fun i x ↦ K * ‖D i x‖)
          hp1
        refine le_trans (le_of_eq (congrArg (eLpNorm · _ _) ?_)) this
        ext x
        rw [Finset.sum_apply]
    _ = _ := by
        congr 1
        · exact eLpNorm_norm g hg.continuous.aestronglyMeasurable
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          have := eLpNorm_const_smul K (fun x ↦ ‖D i x‖) (ENNReal.ofReal p)
            (normalizedCubeMeasure Q)
          rw [← eLpNorm_norm (D i) (hDc i).aestronglyMeasurable, ← Real.enorm_of_nonneg hK0]
          exact this

/-- **ABK26, (C.5) at `s = 1`**: for `1 ≤ p < d` there is `C = C(p, d)` such that for every triadic
cube `Q` of side `3^m` and every `u ∈ W^{1,p}(Q)`,
`‖u - (u)_Q‖_{L^{pd/(d-p)}(Q)} ≤ C 3^m ‖∇u‖_{L^p(Q)}`, in the normalized norms. -/
theorem exists_eLpNorm_sub_cubeAverage_le_grad (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d)
      (u : W1pFunction (openCubeSet Q) (ENNReal.ofReal p)),
      eLpNorm (fun x ↦ u x - cubeAverage Q u) (ENNReal.ofReal (p * d / (d - p)))
          (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * cubeScaleFactor Q) *
          eLpNorm (fun x ↦ vecNorm (u.grad x)) (ENNReal.ofReal p) (normalizedCubeMeasure Q) := by
  have hp0 : 0 < p := by linarith
  have hd1 : (1 : ℝ) < d := hp.trans_lt hpd
  have : NeZero d := ⟨by rintro rfl; norm_num at hd1⟩
  obtain ⟨C, hC, hP⟩ := exists_poincare d hp
  have hγ : 0 ≤ p * (d - 1) / (d - p) :=
    div_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
  set P := ENNReal.ofReal p with hPdef
  have hp1 : 1 ≤ P := ENNReal.one_le_ofReal.2 hp
  have hPtop : P ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨C + d * (p * (d - 1) / (d - p)), by positivity, fun Q u ↦ ?_⟩
  have hQ := Gagliardo.cubeScaleFactor_pos' Q
  set K : ℝ := p * (d - 1) / (d - p) * cubeScaleFactor Q with hK
  set μ := normalizedCubeMeasure Q with hμ
  set c := cubeAverage Q u
  set N := eLpNorm (fun x ↦ vecNorm (u.grad x)) P μ
  have hμeq : μ = ENNReal.ofReal (cubeVolume Q)⁻¹ • volumeMeasureOn (openCubeSet Q) := by
    rw [hμ, normalizedCubeMeasure, cubeMeasure,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  -- convergence in the normalized measure
  have hconv : ∀ f : ℕ → Vec d → ℝ,
      (∀ n, AEStronglyMeasurable (f n) (volumeMeasureOn (openCubeSet Q))) →
      Tendsto (fun n ↦ eLpNorm (f n) P (volumeMeasureOn (openCubeSet Q))) atTop (𝓝 0) →
      Tendsto (fun n ↦ eLpNorm (f n) P μ) atTop (𝓝 0) := by
    intro f hf h
    have hc : ENNReal.ofReal (cubeVolume Q)⁻¹ ^ (1 / P).toReal ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have := ENNReal.Tendsto.const_mul h (Or.inr hc)
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    rw [hμeq, eLpNorm_smul_measure_of_ne_top hPtop _ _ (hf n), smul_eq_mul]
  have hU := isOpenBoundedConvexDomain_openCubeSet Q
  have hne : (openCubeSet Q).Nonempty := by
    refine ⟨fun i ↦ (Q.index i : ℝ) * cubeScaleFactor Q, fun i ↦ ⟨?_, ?_⟩⟩ <;> nlinarith
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.isOpen.mem_nhds hx0)
  let v : ℕ → W1pFunction (openCubeSet Q) P := W1pFunction.convexApproxSmoothW1p hU hp1 u x0 hr
  have hvs : ∀ n, ContDiff ℝ 1 (v n).toFun := fun n ↦
    (contDiff_convexApproxSmoothRepresentative (U := openCubeSet Q)
      (ρ := unitConvexApproxKernel (d := d)) (u := u.toFun) (p := P) (x0 := x0) (r := r)
      (ε := unitConvexApproxScale n) hU.isOpen.measurableSet
      (isConvexApproxKernel_unitConvexApproxKernel (d := d)) hp1 u.memLp hr
      (W1pFunction.unitConvexApproxScale_pos n)).of_le (by simp)
  have hvg : ∀ n x i, (v n).grad x i = fderiv ℝ (v n).toFun x (basisVec i) := fun n x i ↦ rfl
  have hum : AEStronglyMeasurable u.toFun μ := by
    rw [hμeq]
    exact u.memLp.aestronglyMeasurable.smul_measure _
  have hgm : ∀ i, AEStronglyMeasurable (fun x ↦ u.grad x i) μ := by
    intro i
    rw [hμeq]
    exact (u.gradMemLp i).aestronglyMeasurable.smul_measure _
  have ha : Tendsto (fun n ↦ eLpNorm (fun x ↦ (v n).toFun x - u.toFun x) P μ) atTop (𝓝 0) :=
    hconv _ (fun n ↦ (v n).memLp.aestronglyMeasurable.sub u.memLp.aestronglyMeasurable)
      (W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hU hp1 hPtop u hball hr)
  have hb : ∀ i, Tendsto (fun n ↦ eLpNorm (fun x ↦ (v n).grad x i - u.grad x i) P μ) atTop
      (𝓝 0) := fun i ↦
    hconv _ (fun n ↦ ((v n).gradMemLp i).aestronglyMeasurable.sub
        (u.gradMemLp i).aestronglyMeasurable)
      (W1pFunction.tendsto_convexApproxSmoothW1p_grad_eLpNorm_sub hU hp1 hPtop u hball hr i)
  -- the bound for the approximations
  set B : ℕ → ℝ≥0∞ := fun n ↦
    (eLpNorm (fun x ↦ (v n).toFun x - u.toFun x) P μ + eLpNorm (cubeFluctuation Q u) P μ) +
      ∑ i, ENNReal.ofReal K * (eLpNorm (fun x ↦ (v n).grad x i - u.grad x i) P μ + N) with hB
  have hbound : ∀ n, eLpNorm (fun x ↦ (v n).toFun x - c) (ENNReal.ofReal (p * d / (d - p))) μ ≤
      B n := by
    intro n
    have hs := (hvs n).sub (contDiff_const (c := c))
    refine (eLpNorm_sobolev_le Q hp hpd hs).trans (add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_))
    · refine le_trans (le_of_eq (congrArg (eLpNorm · _ _) ?_)) (eLpNorm_add_le
        (f := fun x ↦ (v n).toFun x - u.toFun x) (g := cubeFluctuation Q u) hp1)
      ext x
      simp only [Pi.add_apply, cubeFluctuation]
      ring
    · gcongr
      have he : (fun x ↦ fderiv ℝ (fun x ↦ (v n).toFun x - c) x (basisVec i)) =
          (fun x ↦ (v n).grad x i - u.grad x i) + fun x ↦ u.grad x i := by
        ext x
        rw [fderiv_sub_const, ← hvg, Pi.add_apply, sub_add_cancel]
      rw [he]
      refine (eLpNorm_add_le hp1).trans ?_
      gcongr
      refine eLpNorm_mono_real (hgm i) fun x ↦ ?_
      exact abs_apply_le_vecNorm (u.grad x) i
  have hBlim : Tendsto B atTop
      (𝓝 ((0 + eLpNorm (cubeFluctuation Q u) P μ) + ∑ _i : Fin d, ENNReal.ofReal K * (0 + N))) :=
    (ha.add tendsto_const_nhds).add (tendsto_finsetSum _ fun i _ ↦
      ENNReal.Tendsto.const_mul ((hb i).add tendsto_const_nhds) (Or.inr ENNReal.ofReal_ne_top))
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ (v n).toFun)
    (g := u.toFun) (zero_lt_one.trans_le hp1).ne' ha).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal (p * d / (d - p))) (μ := μ)
    (f := fun k x ↦ (v (ns k)).toFun x - c)
    (fun k ↦ (hvs _).continuous.aestronglyMeasurable.sub aestronglyMeasurable_const)
    (fun x ↦ u.toFun x - c) (hum.sub aestronglyMeasurable_const)
    (hae.mono fun x hx ↦ hx.sub tendsto_const_nhds)
  refine hfatou.trans ((liminf_le_liminf (Eventually.of_forall fun k ↦ hbound (ns k))).trans ?_)
  rw [show liminf (fun k ↦ B (ns k)) atTop = _ from (hBlim.comp hns.tendsto_atTop).liminf_eq,
    zero_add, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (add_le_add (hP Q u) le_rfl).trans (le_of_eq ?_)
  rw [add_mul C, ENNReal.ofReal_add (by positivity) (by positivity), add_mul, mul_assoc (d : ℝ),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast, mul_assoc (d : ℝ≥0∞)]

end AnomalousScaling
