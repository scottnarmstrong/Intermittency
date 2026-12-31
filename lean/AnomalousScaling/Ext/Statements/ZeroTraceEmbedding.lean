module

public import AnomalousScaling.Ext.Statements.NegativeBesov
public import Homogenization.Sobolev.H1.Definitions
import AnomalousScaling.Ext.Statements.GradientEmbedding
import Homogenization.Besov.Negative
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# The Sobolev embedding of `H¹₀` with a negative Besov norm of the gradient

Display (C.15) of ABK26: `‖u‖_{L^q} ≤ C(d) q [∇u]_{B^{-s}_{p,1}}` for `u ∈ H¹₀` of a triadic cube,
in the range of (C.14). The extension of `u` by zero to the parent cube is in `H¹`, and vanishes on
the other children, so that its mean is controlled by its oscillation; (C.14) on the parent cube
gives the claim.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

private theorem mem_childCubes_parentCube (Q : TriadicCube d) : Q ∈ childCubes (parentCube Q) := by
  rw [mem_childCubes_iff]
  refine ⟨fun i ↦ ⟨((Q.index i + 1) % 3).toNat, by omega⟩, ?_⟩
  obtain ⟨n, z⟩ := Q
  refine congrArg₂ TriadicCube.mk (by simp [parentCube]) (funext fun i ↦ ?_)
  simp only [parentCube]
  have h : (z i + 1).ediv 3 = (z i + 1) / 3 := rfl
  rw [h]
  omega

private theorem normalizedCubeMeasure_child_le {P R : TriadicCube d} (hR : R ∈ childCubes P) :
    normalizedCubeMeasure R ≤ (3 : ℝ≥0∞) ^ d • normalizedCubeMeasure P := by
  have hR1 : R ∈ descendantsAtDepth P 1 := by simpa [descendantsAtDepth] using hR
  have hvol : cubeVolume P = 3 ^ d * cubeVolume R := by
    have h := cubeVolume_eq_card_mul_cubeVolume_of_mem_descendantsAtDepth hR1
    rw [descendantsAtDepth_card, pow_one] at h
    simpa using h
  rw [normalizedCubeMeasure, normalizedCubeMeasure, smul_smul]
  have hc : (3 : ℝ≥0∞) ^ d * ENNReal.ofReal (cubeVolume P)⁻¹ = ENNReal.ofReal (cubeVolume R)⁻¹ := by
    have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal (3 ^ d) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [h3, ← ENNReal.ofReal_mul (by positivity), hvol, mul_inv, mul_inv_cancel_left₀ (by positivity)]
  rw [hc]
  gcongr
  exact Measure.restrict_mono (cubeSet_subset_of_mem_descendantsAtDepth hR1) le_rfl

private theorem eLpNorm_child_le {P R : TriadicCube d} (hR : R ∈ childCubes P) (f : Vec d → ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm f (ENNReal.ofReal q) (normalizedCubeMeasure R) ≤
      (3 : ℝ≥0∞) ^ d * eLpNorm f (ENNReal.ofReal q) (normalizedCubeMeasure P) := by
  refine (eLpNorm_mono_measure f (normalizedCubeMeasure_child_le hR)).trans
    ((eLpNorm_smul_measure_le (ε := ℝ) _ f _ _).trans ?_)
  rw [smul_eq_mul]
  gcongr
  have h1 : (1 : ℝ≥0∞) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  refine (ENNReal.rpow_le_rpow_of_exponent_le h1 ?_).trans_eq (ENNReal.rpow_one _)
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
  exact inv_le_one_of_one_le₀ hq

/-- A mean over the children of `P` of a function which vanishes outside the child `Q`. -/
private theorem descendantsAverage_one_le {P Q : TriadicCube d} (hQ : Q ∈ childCubes P)
    {F : TriadicCube d → ℝ} (hF : 0 ≤ F Q) (h0 : ∀ R ∈ childCubes P, R ≠ Q → F R = 0) :
    descendantsAverage P 1 F ≤ F Q := by
  have hD : descendantsAtDepth P 1 = childCubes P := by simp [descendantsAtDepth]
  rw [descendantsAverage, hD, Finset.sum_eq_single_of_mem Q hQ h0]
  refine mul_le_of_le_one_left hF (inv_le_one_of_one_le₀ ?_)
  exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨Q, hQ⟩)

private theorem cubeAverageVec_eq_zero {Q R T : TriadicCube d} {P : TriadicCube d} {k : ℕ}
    (hQ : Q ∈ childCubes P) (hR : R ∈ childCubes P) (hne : R ≠ Q)
    (hT : T ∈ descendantsAtDepth R k) (u : H10Function (openCubeSet Q)) :
    cubeAverageVec T u.zeroExtensionGrad = 0 := by
  have hD : descendantsAtDepth P 1 = childCubes P := by simp [descendantsAtDepth]
  have hdisj : Disjoint (cubeSet R) (cubeSet Q) :=
    pairwiseDisjoint_descendantsAtDepth P 1 (by simpa [hD] using hR) (by simpa [hD] using hQ) hne
  funext i
  rw [cubeAverageVec, cubeAverage_congr_on_cubeSet (v := fun _ ↦ 0), cubeAverage_const]
  · rfl
  · intro x hx
    have hxQ : x ∉ openCubeSet Q := fun h ↦ Set.disjoint_left.1 hdisj
      (cubeSet_subset_of_mem_descendantsAtDepth hT hx) (openCubeSet_subset_cubeSet Q h)
    rw [H10Function.zeroExtensionGrad_apply_of_not_mem u hxQ]
    rfl

private theorem cubeAverageVec_zeroExtensionGrad {Q T : TriadicCube d} {k : ℕ}
    (hT : T ∈ descendantsAtDepth Q k) (u : H10Function (openCubeSet Q)) :
    cubeAverageVec T u.zeroExtensionGrad = cubeAverageVec T u.toH1Function.grad := by
  funext i
  rw [cubeAverageVec, cubeAverageVec, cubeAverage, cubeAverage,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  refine congrArg _ (setIntegral_congr_fun (measurableSet_openCubeSet T) fun x hx ↦ ?_)
  rw [H10Function.zeroExtensionGrad_apply_of_mem u
    (openCubeSet_subset_of_mem_descendantsAtDepth hT hx)]

private theorem rpow_mean_nonneg (G : Vec d → Vec d) (q : ℝ) (T : TriadicCube d) :
    0 ≤ vecNorm (cubeAverageVec T G) ^ q :=
  Real.rpow_nonneg (vecNorm_nonneg _) _

/-- The means of the extension by zero at the scales below the root of the parent cube. -/
private theorem cubeMeansNorm_zeroExtension_succ_le {P Q : TriadicCube d} (hQ : Q ∈ childCubes P)
    {q : ℝ} (hq : 0 < q) (u : H10Function (openCubeSet Q)) (k : ℕ) :
    cubeMeansNorm P q u.zeroExtensionGrad (k + 1) ≤ cubeMeansNorm Q q u.toH1Function.grad k := by
  have hvz : vecNorm (0 : Vec d) = 0 := by
    rw [vecNorm, WithLp.toLp_zero, norm_zero]
  refine Real.rpow_le_rpow (descendantsAverage_nonneg P _ _ fun T _ ↦ rpow_mean_nonneg _ q T) ?_
    (by positivity)
  have hQk : descendantsAverage Q k (fun T ↦ vecNorm (cubeAverageVec T u.zeroExtensionGrad) ^ q) =
      descendantsAverage Q k fun T ↦ vecNorm (cubeAverageVec T u.toH1Function.grad) ^ q := by
    unfold descendantsAverage
    refine congrArg _ (Finset.sum_congr rfl fun T hT ↦ ?_)
    rw [cubeAverageVec_zeroExtensionGrad hT u]
  rw [add_comm k 1, descendantsAverage_add_eq_descendantsAverage_descendantsAverage, ← hQk]
  refine descendantsAverage_one_le (F := fun R ↦ descendantsAverage R k fun T ↦
    vecNorm (cubeAverageVec T u.zeroExtensionGrad) ^ q) hQ
    (descendantsAverage_nonneg Q k _ fun T _ ↦ rpow_mean_nonneg _ q T) ?_
  intro R hR hne
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun T hT ↦ ?_)
  rw [cubeAverageVec_eq_zero hQ hR hne hT u, hvz, Real.zero_rpow hq.ne']

private theorem cubeMeansNorm_zero (S : TriadicCube d) {q : ℝ} (hq : 0 < q) (F : Vec d → Vec d) :
    cubeMeansNorm S q F 0 = vecNorm (cubeAverageVec S F) := by
  have : descendantsAverage S 0 (fun R ↦ vecNorm (cubeAverageVec R F) ^ q) =
      vecNorm (cubeAverageVec S F) ^ q := by simp [descendantsAverage, descendantsAtDepth]
  rw [cubeMeansNorm, this, ← Real.rpow_mul (vecNorm_nonneg _), mul_one_div_cancel hq.ne',
    Real.rpow_one]

private theorem integrableOn_zeroExtensionGrad (P : TriadicCube d) {Q : TriadicCube d}
    (u : H10Function (openCubeSet Q)) (i : Fin d) :
    IntegrableOn (fun x ↦ u.zeroExtensionGrad x i) (cubeSet P) := by
  have h2 : MemLp (fun x ↦ u.zeroExtensionGrad x i) 2 (volume.restrict Set.univ) :=
    (u.gradMemLp_zeroExtensionGrad (measurableSet_openCubeSet Q) u.toH1Function.gradMemL2) i
  rw [Measure.restrict_univ] at h2
  have : IsFiniteMeasure (volume.restrict (cubeSet P)) :=
    isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top P).ne
  exact (h2.restrict (cubeSet P)).integrable (by norm_num)

/-- The mean of the extension by zero on the parent cube. -/
private theorem cubeMeansNorm_zeroExtension_zero_le {P Q : TriadicCube d} (hQ : Q ∈ childCubes P)
    {q : ℝ} (hq : 0 < q) (u : H10Function (openCubeSet Q)) :
    cubeMeansNorm P q u.zeroExtensionGrad 0 ≤ cubeMeansNorm Q q u.toH1Function.grad 0 := by
  have hD : descendantsAtDepth P 1 = childCubes P := by simp [descendantsAtDepth]
  have hself : Q ∈ descendantsAtDepth Q 0 := by simp [descendantsAtDepth]
  rw [cubeMeansNorm_zero P hq, cubeMeansNorm_zero Q hq, ← cubeAverageVec_zeroExtensionGrad hself u]
  have havg : cubeAverageVec P u.zeroExtensionGrad =
      ((childCubes P).card : ℝ)⁻¹ • cubeAverageVec Q u.zeroExtensionGrad := by
    funext i
    change cubeAverage P (fun x ↦ u.zeroExtensionGrad x i) = _
    rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn P 1 _
      (integrableOn_zeroExtensionGrad P u i), descendantsAverage, hD,
      Finset.sum_eq_single_of_mem Q hQ]
    · rfl
    · intro R hR hne
      exact congrFun (cubeAverageVec_eq_zero hQ hR hne (T := R) (k := 0)
        (by simp [descendantsAtDepth]) u) i
  have hc : ((childCubes P).card : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨Q, hQ⟩))
  rw [havg, vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

private theorem tsum_scales_le {L : ℝ} (hL : 0 < L) {a b : ℕ → ℝ} (h0 : a 0 ≤ b 0)
    (h : ∀ k, a (k + 1) ≤ b k) :
    ∑' k, ENNReal.ofReal (3 * L / 3 ^ k * a k) ≤ 4 * ∑' k, ENNReal.ofReal (L / 3 ^ k * b k) := by
  rw [tsum_eq_zero_add' (f := fun k : ℕ ↦ ENNReal.ofReal (3 * L / 3 ^ k * a k))
    ENNReal.summable]
  have h1 : ENNReal.ofReal (3 * L / 3 ^ 0 * a 0) ≤
      3 * ∑' k, ENNReal.ofReal (L / 3 ^ k * b k) := by
    refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum 0) 3)
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
      pow_zero, div_one, div_one, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h0 (by positivity))
  have h2 : ∑' k, ENNReal.ofReal (3 * L / 3 ^ (k + 1) * a (k + 1)) ≤
      ∑' k, ENNReal.ofReal (L / 3 ^ k * b k) := by
    refine ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
    rw [pow_succ', mul_div_mul_left _ _ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (h k) (by positivity)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-- The negative seminorm of the extension by zero on the parent cube. -/
private theorem negBesovESeminorm_zeroExtension_le {P Q : TriadicCube d} (hQ : Q ∈ childCubes P)
    (hL : cubeScaleFactor P = 3 * cubeScaleFactor Q) {q : ℝ} (hq : 0 < q)
    (u : H10Function (openCubeSet Q)) :
    negBesovESeminorm P 1 q 1 u.zeroExtensionGrad ≤
      4 * negBesovESeminorm Q 1 q 1 u.toH1Function.grad := by
  have hLQ : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  simp only [negBesovESeminorm_one, Real.rpow_one, hL]
  exact tsum_scales_le hLQ (cubeMeansNorm_zeroExtension_zero_le hQ hq u)
    (cubeMeansNorm_zeroExtension_succ_le hQ hq u)

/-- (C.15) for `s = 1` and `p = q`: `‖u‖_{L^q(Q)} ≤ C(d) q [∇u]_{B^{-1}_{q,1}(Q)}` for `u ∈ H¹₀`
and all `q ≥ 2`, on every triadic cube, with the normalized norm. -/
theorem exists_eLpNorm_zeroTrace_le_negBesov_one (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (u : H10Function (openCubeSet Q)) (q : ℝ), 2 ≤ q →
      eLpNorm (fun x ↦ u.toH1Function x) (ENNReal.ofReal q) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * q) * negBesovESeminorm Q 1 q 1 u.toH1Function.grad := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_fluctuation_le_negBesov_one d
  refine ⟨2 * 3 ^ d * C * 4, by positivity, fun Q u q hq ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hqE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using hq1
  set P := parentCube Q
  have hQ : Q ∈ childCubes P := mem_childCubes_parentCube Q
  have hD : descendantsAtDepth P 1 = childCubes P := by simp [descendantsAtDepth]
  have hQ1 : Q ∈ descendantsAtDepth P 1 := by rwa [hD]
  have hL : cubeScaleFactor P = 3 * cubeScaleFactor Q := by
    rw [cubeScaleFactor_eq_div_pow_of_mem_descendantsAtDepth hQ1, pow_one]
    ring
  set w := u.extendByZeroToOpenSuperset (measurableSet_openCubeSet Q) (isOpen_openCubeSet P)
    (openCubeSet_subset_of_mem_descendantsAtDepth hQ1) with hw
  set f : Vec d → ℝ := cubeFluctuation P u.zeroExtension with hf
  set c : ℝ := cubeAverage P u.zeroExtension with hc
  set E := eLpNorm f (ENNReal.ofReal q) (normalizedCubeMeasure P) with hE
  have hEle : E ≤ ENNReal.ofReal (C * q) *
      (4 * negBesovESeminorm Q 1 q 1 u.toH1Function.grad) :=
    (h P w.toH1Function q hq).trans
      (mul_le_mul_right (negBesovESeminorm_zeroExtension_le hQ hL hq0 u) _)
  -- the mean of the extension
  obtain ⟨R, hR, hne⟩ : ∃ R ∈ childCubes P, R ≠ Q := by
    refine Finset.exists_mem_ne ?_ Q
    rw [childCubes_card]
    exact Nat.one_lt_pow (NeZero.ne d) (by norm_num)
  have hdisj : Disjoint (cubeSet R) (cubeSet Q) :=
    pairwiseDisjoint_descendantsAtDepth P 1 (by simpa [hD] using hR) (by simpa [hD] using hQ) hne
  have hcE : ENNReal.ofReal |c| ≤ 3 ^ d * E := by
    refine le_trans (le_of_eq ?_) (eLpNorm_child_le hR f hq1)
    have hae : f =ᵐ[normalizedCubeMeasure R] fun _ ↦ -c := by
      rw [normalizedCubeMeasure]
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_restrict_mem (measurableSet_cubeSet R)] with x hx
      have hxQ : x ∉ openCubeSet Q := fun hx' ↦
        Set.disjoint_left.1 hdisj hx (openCubeSet_subset_cubeSet Q hx')
      rw [hf, cubeFluctuation, H10Function.zeroExtension_apply_of_not_mem u hxQ, zero_sub]
    have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨normalizedCubeMeasure_apply_univ R⟩
    rw [eLpNorm_congr_ae hae, eLpNorm_const _ (by simpa using hq0) (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_neg, Real.enorm_eq_ofReal_abs]
  have : IsProbabilityMeasure (normalizedCubeMeasure Q) := ⟨normalizedCubeMeasure_apply_univ Q⟩
  have hae : (fun x ↦ u.toH1Function x) =ᵐ[normalizedCubeMeasure Q] f + fun _ ↦ c := by
    rw [normalizedCubeMeasure]
    refine Measure.ae_smul_measure ?_ _
    rw [cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    filter_upwards [ae_restrict_mem (measurableSet_openCubeSet Q)] with x hx
    rw [Pi.add_apply, hf, cubeFluctuation, H10Function.zeroExtension_apply_of_mem u hx]
    ring
  calc eLpNorm (fun x ↦ u.toH1Function x) (ENNReal.ofReal q) (normalizedCubeMeasure Q)
      = eLpNorm (f + fun _ ↦ c) (ENNReal.ofReal q) (normalizedCubeMeasure Q) :=
        eLpNorm_congr_ae hae
    _ ≤ eLpNorm f (ENNReal.ofReal q) (normalizedCubeMeasure Q) +
        eLpNorm (fun _ : Vec d ↦ c) (ENNReal.ofReal q) (normalizedCubeMeasure Q) :=
        eLpNorm_add_le hqE
    _ ≤ 3 ^ d * E + 3 ^ d * E := by
        refine add_le_add (eLpNorm_child_le hQ f hq1) (le_of_eq_of_le ?_ hcE)
        rw [eLpNorm_const _ (by simpa using hq0) (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs]
    _ ≤ 2 * 3 ^ d * (ENNReal.ofReal (C * q) *
          (4 * negBesovESeminorm Q 1 q 1 u.toH1Function.grad)) := by
        rw [← two_mul, ← mul_assoc]
        gcongr
    _ = _ := by
        have h2 : ENNReal.ofReal (2 * 3 ^ d * C * 4 * q) =
            2 * 3 ^ d * ENNReal.ofReal (C * q) * 4 := by
          rw [show 2 * 3 ^ d * C * 4 * q = 2 * 3 ^ d * (C * q) * 4 by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [h2]
        ring

/-- ABK26, (C.15), in full generality and on every triadic cube `Q`: for `s ≤ 1`, `p ≥ 1` with
`p < d/(1-s)`, `2 ≤ q ≤ q* = dp/(d - (1-s)p)` and `u ∈ H¹₀(Q)`,
`‖u‖_{L^q(Q)} ≤ C(d) q 3^{(1-s)m} [∇u]_{B^{-s}_{p,1}(Q)}`, with the normalized norm and
`3^m = cubeScaleFactor Q`. For `Q = □_0` this is the printed display. -/
theorem exists_eLpNorm_zeroTrace_le_negBesov (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : TriadicCube d) (s p q : ℝ), s ≤ 1 → 1 ≤ p → (1 - s) * p < d →
      2 ≤ q → q ≤ d * p / (d - (1 - s) * p) → ∀ u : H10Function (openCubeSet Q),
      eLpNorm (fun x ↦ u.toH1Function x) (ENNReal.ofReal q) (normalizedCubeMeasure Q) ≤
        ENNReal.ofReal (C * q * cubeScaleFactor Q ^ (1 - s)) *
          negBesovESeminorm Q s p 1 u.toH1Function.grad := by
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_zeroTrace_le_negBesov_one d
  refine ⟨C, hC, fun Q s p q hs hp hps hq hqs u ↦ (h Q u q hq).trans ?_⟩
  rw [ENNReal.ofReal_mul (p := C * q) (by positivity), mul_assoc (ENNReal.ofReal (C * q))]
  exact mul_le_mul_right (negBesovESeminorm_one_le hs (by linarith) (by linarith)
    (mul_inv_sub_inv_le_of_le_conjugate (by linarith) (by linarith) hps hqs) Q
    u.toH1Function.grad) _

end AnomalousScaling
