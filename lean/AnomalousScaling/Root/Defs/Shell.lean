module

public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section3.Model
public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Algsuperdiff.Section3.Cutoff.Control
import Algsuperdiff.Section3.Cutoff.CubeControlTransport
import Algsuperdiff.Section3.Cutoff.Scaling
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The size of one shell on a set

AZ `sections/07-root.tex:25-31`: `M_k(S) = 3^{-γk} sup_S (|j_k| + 3^k |∇j_k| + 3^{2k} |∇²j_k|)`,
its Gaussian tail when `S` is covered by `M` cubes of scale `k`, and (e.root.shell), the moment
bound `‖M_k(S)‖_{L^q} ≤ C (√q + √log(1+M))`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- `|j(x)| + 3^k |∇j(x)| + 3^{2k} |∇²j(x)|`. -/
@[expose] noncomputable def shellWeight (k : ℤ) (j : ShellField d) (x : Vec d) : ℝ :=
  matrixOperatorNorm (j x) + (3 : ℝ) ^ k * matrixDerivativeNorm (ShellField.deriv j x) +
    (3 : ℝ) ^ (2 * k) * matrixSecondDerivativeNorm (ShellField.secondDeriv j x)

/-- `M_k(S)` as a function of the shell `j = j_k`. -/
@[expose] noncomputable def shellSize (γ : ℝ) (k : ℤ) (S : Set (Vec d)) (j : ShellField d) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (-(γ * k))) * ⨆ x ∈ S, ENNReal.ofReal (shellWeight k j x)

theorem measurable_shellSize (γ : ℝ) (k : ℤ) (S : Set (Vec d)) :
    Measurable (shellSize γ k S) := by
  refine measurable_const.mul (LowerSemicontinuous.measurable
    (lowerSemicontinuous_biSup fun x _ ↦ Continuous.lowerSemicontinuous ?_))
  refine ENNReal.continuous_ofReal.comp (Continuous.add (Continuous.add ?_ ?_) ?_)
  · exact continuous_matrixOperatorNorm.comp (ShellField.continuous_eval x)
  · exact continuous_const.mul
      (matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x))
  · exact continuous_const.mul
      (matrixSecondDerivativeNorm_continuous.comp (ShellField.continuous_eval_secondDeriv x))

theorem rootContinuous_shellWeight (k : ℤ) (j : ShellField d) :
    Continuous (shellWeight k j) := by
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact continuous_matrixOperatorNorm.comp (continuous_iff_continuousAt.2 fun y ↦
      (ShellField.hasFDerivAt j y).continuousAt)
  · exact continuous_const.mul
      (matrixDerivativeNorm_continuous.comp (ShellField.deriv j).continuous)
  · exact continuous_const.mul
      (matrixSecondDerivativeNorm_continuous.comp (ShellField.secondDeriv j).continuous)

/-- On the closure of the cube `z + □_k`, the size of the rescaled shell is bounded by ABK26's
J2 observable of a translate of the unscaled shell. -/
private theorem rootShellWeight_le [NeZero d] (γ : ℝ) (k : ℤ) (z : Vec d) (j₀ : ShellField d)
    {y : Vec d} (hy : y ∈ closure (cube z k)) :
    (3 : ℝ) ^ (-(γ * k)) * shellWeight k (ShellField.triadicScale γ k j₀) y ≤
      j2Observable d (ShellField.translate (((3 : ℝ) ^ k)⁻¹ • z) j₀) := by
  set w := ShellField.translate (((3 : ℝ) ^ k)⁻¹ • z) j₀ with hw
  set j := ShellField.triadicScale γ k j₀ with hj
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have htr : ShellField.translate z j = ShellField.triadicScale γ k w := by
    refine ShellField.ext fun u ↦ ?_
    rw [ShellField.translate_apply, hj, hw, ShellField.triadicScale_apply,
      ShellField.triadicScale_apply, ShellField.translate_apply, smul_add]
  refine le_on_closure (f := fun y ↦ (3 : ℝ) ^ (-(γ * k)) * shellWeight k j y)
    (g := fun _ ↦ j2Observable d w) (s := cube z k) (fun y hy ↦ ?_)
    (continuous_const.mul (rootContinuous_shellWeight k j)).continuousOn continuousOn_const hy
  obtain ⟨u, hu, rfl⟩ := hy
  change _ * shellWeight k j (z +ᵥ u) ≤ _
  rw [show z +ᵥ u = u + z by rw [vadd_eq_add, add_comm]]
  have hu0 : ((3 : ℝ) ^ k)⁻¹ • u ∈ openCubeSet (originCube d 0) := by
    rw [mem_openCubeSet_originCube_iff] at hu ⊢
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, zpow_zero, mul_one]
    rw [lt_inv_mul_iff₀ h3, inv_mul_lt_iff₀ h3, mul_comm ((3 : ℝ) ^ k), mul_comm ((3 : ℝ) ^ k)]
    exact hu i
  have hv : matrixOperatorNorm (j (u + z)) ≤
      (3 : ℝ) ^ (γ * k) * ShellField.unitCubeValueNorm w := by
    have h1 : matrixOperatorNorm (j (u + z)) ≤
        Cutoff.localCubeControl k (ShellField.translate z j) := by
      have h := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm
        (ShellField.spatialScale (cubeScaleFactor (originCube d k)) (ShellField.translate z j))
        ⟨((3 : ℝ) ^ k)⁻¹ • u, hu0⟩
      rw [ShellField.spatialScale_apply, cubeScaleFactor_originCube, smul_inv_smul₀ h3.ne',
        ShellField.translate_apply] at h
      unfold Cutoff.localCubeControl
      rwa [cubeScaleFactor_originCube]
    rw [htr, Cutoff.localCubeControl_triadicScale, sub_self,
      Cutoff.localCubeControl_zero_eq_unitCubeValueNorm] at h1
    exact h1
  have hD : matrixDerivativeNorm (ShellField.deriv j (u + z)) ≤
      (3 : ℝ) ^ ((γ - 1) * k) * ShellField.unitCubeDerivNorm w := by
    have h1 := Provider.Stream.matrixDerivativeNorm_deriv_le_localCubeDerivNorm k
      (ShellField.translate z j) hu
    rw [ShellField.translate_deriv, htr, Provider.Stream.localCubeDerivNorm_triadicScale,
      sub_self, Provider.Stream.localCubeDerivNorm_zero] at h1
    exact h1
  have hH : matrixSecondDerivativeNorm (ShellField.secondDeriv j (u + z)) ≤
      (3 : ℝ) ^ ((γ - 2) * k) * ShellField.unitCubeSecondDerivNorm w := by
    have h1 := Provider.Stream.matrixSecondDerivativeNorm_secondDeriv_le_localCubeSecondDerivNorm
      k (ShellField.translate z j) hu
    rw [ShellField.translate_secondDeriv, htr,
      Provider.Stream.localCubeSecondDerivNorm_triadicScale, sub_self,
      Provider.Stream.localCubeSecondDerivNorm_zero] at h1
    exact h1
  have e1 : (3 : ℝ) ^ (-(γ * k)) * (3 : ℝ) ^ (γ * k) = 1 := by
    rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]
  have e2 : (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * (3 : ℝ) ^ ((γ - 1) * k)) = 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
      show -(γ * k) + ((k : ℝ) + (γ - 1) * k) = 0 by ring, Real.rpow_zero]
  have e3 : (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ (2 * k) * (3 : ℝ) ^ ((γ - 2) * k)) = 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos,
      show -(γ * k) + (((2 * k : ℤ) : ℝ) + (γ - 2) * k) = 0 by push_cast; ring, Real.rpow_zero]
  have hsum : shellWeight k j (u + z) ≤
      (3 : ℝ) ^ (γ * k) * ShellField.unitCubeValueNorm w +
        (3 : ℝ) ^ k * ((3 : ℝ) ^ ((γ - 1) * k) * ShellField.unitCubeDerivNorm w) +
        (3 : ℝ) ^ (2 * k) * ((3 : ℝ) ^ ((γ - 2) * k) * ShellField.unitCubeSecondDerivNorm w) :=
    add_le_add (add_le_add hv (mul_le_mul_of_nonneg_left hD h3.le))
      (mul_le_mul_of_nonneg_left hH (zpow_nonneg zero_le_three _))
  refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg zero_le_three _)).trans ?_
  have heq : ∀ a b c : ℝ, (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ (γ * k) * a +
        (3 : ℝ) ^ k * ((3 : ℝ) ^ ((γ - 1) * k) * b) +
        (3 : ℝ) ^ (2 * k) * ((3 : ℝ) ^ ((γ - 2) * k) * c)) = a + b + c := fun a b c ↦ by
    linear_combination a * e1 + b * e2 + c * e3
  rw [heq]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_neZero d
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · exact le_mul_of_one_le_left (ShellField.unitCubeDerivNorm_nonneg w) (Real.one_le_sqrt.2 hd)
  · exact le_mul_of_one_le_left (ShellField.unitCubeSecondDerivNorm_nonneg w) hd

/-- **The tail of `M_k(S)`** (`07:27`): if `S` is covered by `M` cubes of scale `k`, then
`P[M_k(S) > t] ≤ M e^{-t²}` for `t ≥ 1`. -/
theorem measure_lt_shellSize_le (M : ABKModel d) (k : ℤ) {S : Set (Vec d)} {n : ℕ}
    (z : Fin n → Vec d) (hS : S ⊆ ⋃ i, closure (cube (z i) k)) {t : ℝ} (ht : 1 ≤ t) :
    M.P.toMeasure {ω | ENNReal.ofReal t < shellSize M.gamma k S (ω k)} ≤
      n * ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; lia⟩
  set A : Set (ShellField d) := {j | ENNReal.ofReal t < shellSize M.gamma k S j} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (measurable_shellSize _ _ _)
  set μ₀ : Measure (ShellField d) := (ShellField.zeroShellLaw M.P).toMeasure with hμ₀
  have hlaw : M.P.toMeasure {ω | ω k ∈ A} = μ₀ (ShellField.triadicScale M.gamma k ⁻¹' A) := by
    have h1 : (ShellField.shellMarginalLaw M.P k).toMeasure A =
        M.P.toMeasure {ω | ω k ∈ A} := by
      change Measure.map (fun F : ℤ → ShellField d ↦ F k) M.P.toMeasure A = _
      rw [Measure.map_apply (measurable_pi_apply k) hAm]
      rfl
    rw [← h1, M.shellPrefix.marginal_scaling k, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (ShellField.measurable_triadicScale _ _) hAm]
  set B : Set (ShellField d) := {j | t < j2Observable d j} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (j2Observable_measurable d)
  have hsub : ShellField.triadicScale M.gamma k ⁻¹' A ⊆
      ⋃ i, ShellField.translate (((3 : ℝ) ^ k)⁻¹ • z i) ⁻¹' B := by
    intro j₀ hj₀
    rw [Set.mem_iUnion]
    by_contra hcon
    push Not at hcon
    refine (not_le.2 (show ENNReal.ofReal t <
      shellSize M.gamma k S (ShellField.triadicScale M.gamma k j₀) from hj₀)) ?_
    unfold shellSize
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hx ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hS hx)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    exact ENNReal.ofReal_le_ofReal ((rootShellWeight_le M.gamma k (z i) j₀ hi).trans
      (not_lt.1 (hcon i)))
  change M.P.toMeasure {ω | ω k ∈ A} ≤ _
  rw [hlaw]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hterm : ∀ i, μ₀ (ShellField.translate (((3 : ℝ) ^ k)⁻¹ • z i) ⁻¹' B) ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2))) := fun i ↦ by
    rw [← Measure.map_apply (ShellField.measurable_translate _) hBm, hμ₀,
      M.J1.stationary]
    exact Provider.Stream.zeroShell_j2Observable_gaussian_tail M t ht
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **(e.root.shell)** (`07:28-31`): `‖M_k(S)‖_{L^q} ≤ C (√q + √log(1+M))` for `q ≥ 1`, with a
universal constant `C`, when `S` is covered by `M` cubes of scale `k`. -/
theorem eLpNorm_shellSize_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d) (k : ℤ) (S : Set (Vec d)) (n : ℕ)
      (z : Fin n → Vec d), S ⊆ (⋃ i, closure (cube (z i) k)) → ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun ω : ℤ → ShellField d ↦ shellSize M.gamma k S (ω k)) (ENNReal.ofReal q)
            M.P.toMeasure ≤
          ENNReal.ofReal (C * (Real.sqrt q + Real.sqrt (Real.log (1 + n)))) := by
  have hg : 0 ≤ gammaMomentConst 2 := by
    unfold gammaMomentConst
    positivity
  refine ⟨gammaMomentConst 2 + 1, le_add_of_nonneg_left hg,
    fun d M k S n z hS q hq ↦ ?_⟩
  set X : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ shellSize M.gamma k S (ω k) with hX
  have hXm : Measurable X := (measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : 0 ≤ Real.log (1 + n) := Real.log_nonneg (by linarith only [hn])
  set t₀ : ℝ := max 1 (Real.sqrt (Real.log (1 + n))) with ht₀
  have ht1 : 1 ≤ t₀ := le_max_left _ _
  have ht0 : 0 ≤ t₀ := zero_le_one.trans ht1
  have htail : ∀ t : ℝ, 1 ≤ t → M.P.toMeasure.real {ω | ENNReal.ofReal t < X ω} ≤
      n * Real.exp (-(t ^ 2)) := fun t ht ↦ by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast]
    exact measure_lt_shellSize_le M k z hS ht
  have hfin : ∀ᵐ ω ∂M.P.toMeasure, X ω ≠ ⊤ := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hle : ∀ m : ℕ, M.P.toMeasure.real {ω | X ω = ⊤} ≤ n * Real.exp (-(((m : ℝ) + 1) ^ 2)) :=
      fun m ↦ by
        refine (measureReal_mono fun ω (hω : X ω = ⊤) ↦ ?_).trans (htail _ (by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith only [this]))
        change ENNReal.ofReal _ < X ω
        rw [hω]
        exact ENNReal.ofReal_lt_top
    have hlim : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) * Real.exp (-(((m : ℝ) + 1) ^ 2)))
        Filter.atTop (nhds ((n : ℝ) * 0)) := by
      refine Filter.Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact (Filter.tendsto_pow_atTop two_ne_zero).comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    rw [mul_zero] at hlim
    have h0 := le_antisymm (ge_of_tendsto' hlim hle) measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0
  set Z : (ℤ → ShellField d) → ℝ := fun ω ↦ max ((X ω).toReal - t₀) 0 with hZ
  have hZm : Measurable Z := (hXm.ennreal_toReal.sub_const _).max measurable_const
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω ↦ le_max_right _ _
  have hZtail : IsBigOWith M.P.toMeasure (gammaSigma 2) Z 1 := by
    intro s hs
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have hsub : upperTailEvent Z (1 * s) ⊆ {ω | ENNReal.ofReal (s + t₀) < X ω} := by
      intro ω hω
      rw [one_mul] at hω
      have h1 : s < (X ω).toReal - t₀ := (lt_max_iff.1 hω).resolve_right (not_lt.2 hs0)
      have h2 : s + t₀ < (X ω).toReal := by linarith only [h1]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hs0 ht0)).2 h2 |>.trans_le
        ENNReal.ofReal_toReal_le
    refine (measureReal_mono hsub).trans ((htail _ (le_add_of_le_of_nonneg hs ht0)).trans ?_)
    have hn1 : (n : ℝ) * Real.exp (-(t₀ ^ 2)) ≤ 1 := by
      have h1 : Real.log (1 + n) ≤ t₀ ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (le_max_right 1 (Real.sqrt (Real.log (1 + n)))) 2
        rwa [Real.sq_sqrt hlog] at h
      have h2 : (1 : ℝ) + n ≤ Real.exp (t₀ ^ 2) :=
        (Real.log_le_iff_le_exp (by linarith only [hn])).1 h1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith only [h2]
    have hexp : Real.exp (-((s + t₀) ^ 2)) ≤ Real.exp (-(t₀ ^ 2)) * Real.exp (-(s ^ 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_nonneg hs0 ht0
      linarith only [this]
    have hΨ : (gammaSigma 2 s)⁻¹ = Real.exp (-(s ^ 2)) := by
      rw [gammaSigma, Real.rpow_two, Real.exp_neg]
    rw [hΨ]
    refine (mul_le_mul_of_nonneg_left hexp hn).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hn1
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hmom := lintegral_rpow_le_of_isBigOWith_gammaSigma_unit (μ := M.P.toMeasure) two_pos hq
    hZ0 hZm.aemeasurable hZtail
  have hZnorm : eLpNorm Z (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (gammaMomentConst 2 * Real.sqrt q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hZm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    have h1 : ∀ ω, ‖Z ω‖ₑ ^ q = ENNReal.ofReal (Z ω ^ q) := fun ω ↦ by
      rw [Real.enorm_of_nonneg (hZ0 ω), ENNReal.ofReal_rpow_of_nonneg (hZ0 ω) hq0.le]
    simp only [h1]
    refine (ENNReal.rpow_le_rpow hmom (by positivity)).trans_eq ?_
    have h2 : 0 ≤ gammaMomentConst 2 * q ^ (2 : ℝ)⁻¹ := mul_nonneg hg (Real.rpow_nonneg hq0.le _)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2 _) (by positivity), one_div,
      Real.rpow_rpow_inv h2 hq0.ne', Real.sqrt_eq_rpow, one_div]
  have hXle : eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤
      eLpNorm ((fun _ ↦ t₀) + Z) (ENNReal.ofReal q) M.P.toMeasure := by
    refine eLpNorm_mono_enorm_ae hXm.aestronglyMeasurable ?_
    filter_upwards [hfin] with ω hω
    rw [enorm_eq_self, Pi.add_apply, Real.enorm_of_nonneg (add_nonneg ht0 (hZ0 ω))]
    conv_lhs => rw [← ENNReal.ofReal_toReal hω]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := le_max_left ((X ω).toReal - t₀) 0
    simp only [hZ]
    linarith only [h]
  have hsum := eLpNorm_add_le (μ := M.P.toMeasure) (f := fun _ : ℤ → ShellField d ↦ t₀) (g := Z)
    (p := ENNReal.ofReal q) (by simpa using hq)
  have hconst : eLpNorm (fun _ : ℤ → ShellField d ↦ t₀) (ENNReal.ofReal q) M.P.toMeasure =
      ENNReal.ofReal t₀ := by
    rw [eLpNorm_const t₀ (by simpa using hq0) (IsProbabilityMeasure.ne_zero _), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg ht0]
  refine hXle.trans (hsum.trans ((add_le_add hconst.le hZnorm).trans ?_))
  rw [← ENNReal.ofReal_add ht0 (mul_nonneg hg (Real.sqrt_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 hq
  have htb : t₀ ≤ Real.sqrt q + Real.sqrt (Real.log (1 + n)) :=
    max_le (hsq.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have h := mul_nonneg hg (Real.sqrt_nonneg (Real.log (1 + n)))
  linarith only [htb, h]

end AnomalousScaling.Root
