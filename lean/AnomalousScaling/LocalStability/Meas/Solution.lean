module

public import AnomalousScaling.LocalStability.Defs.Slope
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Exact.Readout
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability and size of solutions for a measurable family of fields

The measurability convention of AZ `sections/05-preliminaries.tex:29`, for fields which are not
continuous in space (the modified fields of the graded patch, used in Lemma `l.loc.meas`,
`sections/12-local-stability.tex:55-69`): if `(x, ω) ↦ a_ω(x)` is jointly measurable and every
`a_ω` is uniformly elliptic on `U`, then `ω ↦ F(U, ξ(ω), g; a_ω)` is measurable. The solution is
the limit of the elements of a dense sequence of `H¹₀(U)` with a small residual, and the residual
is a countable supremum. Consequently the comparison slope is measurable; it is bounded by the
sizes of the two fields (the energy estimate and the Poincaré inequality).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter TopologicalSpace
open scoped Topology ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ} {U : Set (Vec d)}

/-- `h ↦ a h` is a bounded operator on `L²(U; ℝ^d)` for a bounded measurable field `a`. -/
private theorem locMeas_memLp_flux {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) :
    MemLp (fun x ↦ matVecMul (a x) (F x)) 2 (volume.restrict U) :=
  MemLp.of_eval fun i ↦ by
    have h := memLp_finsetSum (μ := volume.restrict U) (p := 2) Finset.univ
      (f := fun j x ↦ a x i j * F x j) fun j _ ↦ (ha i j).mul (hF.eval j)
    exact h

theorem locMeas_integrable_vecDot {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U)) :
    Integrable (fun x ↦ vecDot (F x) (G x)) (volume.restrict U) :=
  integrable_finsetSum _ fun i _ ↦ (hF.eval i).integrable_mul (hG.eval i)

private noncomputable abbrev locMeas_grad (w : ZeroTraceSobolev U) : Vec d → Vec d :=
  hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)

/-- **Solutions are measurable** along a jointly measurable family of uniformly elliptic fields,
with a measurable slope. -/
theorem stronglyMeasurable_solutionZeroTrace_of_prod [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : Ω → CoeffField d}
    (ham : ∀ i j, Measurable fun p : Vec d × Ω ↦ a p.2 p.1 i j)
    (ha : ∀ ω, IsUniformlyElliptic U (a ω)) {ξ : Ω → Vec d} (hξ : Measurable ξ)
    (g : VectorL2 U) :
    StronglyMeasurable fun ω ↦ solutionZeroTrace U hU (a ω) (ha ω) (ξ ω) g := by
  classical
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  obtain ⟨C, hC, hp⟩ := Model.exists_poincare_zeroTraceSobolev hU.1 hU.2.1
  set v : ℕ → ZeroTraceSobolev U := denseSeq _ with hv
  have hgrad (w : ZeroTraceSobolev U) : MemLp (locMeas_grad w) 2 (volume.restrict U) := Lp.memLp _
  have hsol (ξ : Vec d) (w : ZeroTraceSobolev U) :
      MemLp (fun x ↦ ξ + locMeas_grad w x) 2 (volume.restrict U) := (memLp_const ξ).add (hgrad w)
  -- the residual of `w` tested with `t`
  set R : Ω → ZeroTraceSobolev U → ZeroTraceSobolev U → ℝ := fun ω w t ↦
    (∫ x in U, vecDot (matVecMul (a ω x) (ξ ω + locMeas_grad w x)) (locMeas_grad t x)) +
      ∫ x in U, vecDot (g x) (locMeas_grad t x) with hR
  have hRm (w t : ZeroTraceSobolev U) : Measurable fun ω ↦ R ω w t := by
    refine Measurable.add ?_ measurable_const
    have hw : Measurable (locMeas_grad w) := (Lp.stronglyMeasurable _).measurable
    have ht : Measurable (locMeas_grad t) := (Lp.stronglyMeasurable _).measurable
    refine (StronglyMeasurable.integral_prod_left' (μ := volume.restrict U)
      (f := fun p : Vec d × Ω ↦ vecDot (matVecMul (a p.2 p.1) (ξ p.2 + locMeas_grad w p.1))
        (locMeas_grad t p.1)) (Measurable.stronglyMeasurable ?_)).measurable
    refine Finset.measurable_sum _ fun i _ ↦ (Finset.measurable_sum _ fun j _ ↦ (ham i j).mul
      ?_).mul ((measurable_pi_apply i).comp (ht.comp measurable_fst))
    exact (measurable_pi_apply j).comp ((hξ.comp measurable_snd).add (hw.comp measurable_fst))
  set N : Ω → ZeroTraceSobolev U → ℝ≥0∞ := fun ω w ↦
    ⨆ k, ENNReal.ofReal (|R ω w (v k)| / ‖v k‖) with hN
  have hNm (w : ZeroTraceSobolev U) : Measurable fun ω ↦ N ω w :=
    Measurable.iSup fun k ↦ ((hRm w (v k)).norm.div_const _).ennreal_ofReal
  set s : Ω → ZeroTraceSobolev U := fun ω ↦ solutionZeroTrace U hU (a ω) (ha ω) (ξ ω) g with hs
  -- the residual is the form of the field applied to the error
  have hform (ω : Ω) (w t : ZeroTraceSobolev U) : R ω w t =
      ∫ x in U, vecDot (matVecMul (a ω x) (locMeas_grad (w - s ω) x)) (locMeas_grad t x) := by
    have hweak : (∫ x in U, vecDot (matVecMul (a ω x) (ξ ω + locMeas_grad (s ω) x))
        (locMeas_grad t x)) = -∫ x in U, vecDot (g x) (locMeas_grad t x) :=
      (eq_solution_iff U hU (a ω) (ha ω) (ξ ω) g _).1 rfl t
    have hint (z : ZeroTraceSobolev U) := locMeas_integrable_vecDot
      (locMeas_memLp_flux (ha ω).1 (hsol (ξ ω) z)) (hgrad t)
    simp only [hR]
    rw [← neg_neg (∫ x in U, vecDot (g x) (locMeas_grad t x)), ← hweak, ← sub_eq_add_neg,
      ← integral_sub (hint w) (hint (s ω))]
    refine integral_congr_ae ?_
    have hsub : locMeas_grad (w - s ω) =ᵐ[volume.restrict U]
        fun x ↦ locMeas_grad w x - locMeas_grad (s ω) x := by
      simp only [locMeas_grad, map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub] with x hx
    rw [hx]
    simp only [vecDot, matVecMul, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul]
    ring
  -- continuity of the residual in the test function
  have hcont (ω : Ω) (w : ZeroTraceSobolev U) : Continuous (R ω w) := by
    have h (F : Vec d → Vec d) (hF : MemLp F 2 (volume.restrict U)) :
        Continuous fun t : ZeroTraceSobolev U ↦ ∫ x in U, vecDot (F x) (locMeas_grad t x) := by
      set G : HilbertVectorL2 U :=
        vectorL2ToHilbertVectorL2 (hF.toLp F) with hG
      have heq : (fun t : ZeroTraceSobolev U ↦ ∫ x in U, vecDot (F x) (locMeas_grad t x)) =
          fun t ↦ ⟪G, ZeroTraceSobolev.gradient t⟫ := by
        funext t
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_vectorL2ToHilbertVectorL2 (hF.toLp F), hF.coeFn_toLp,
          coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient t)] with x h1 h2 h3
        change G x = _ at h1
        simp only [locMeas_grad]
        rw [h1, h2, h3, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
      rw [heq]
      fun_prop
    exact (h _ (locMeas_memLp_flux (ha ω).1 (hsol (ξ ω) w))).add (h _ (Lp.memLp g))
  have hlower (ω : Ω) : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ZeroTraceSobolev U, ∀ e : ℝ, 0 ≤ e →
      N ω w ≤ ENNReal.ofReal e → ‖w - s ω‖ ≤ K * e := by
    obtain ⟨lam, hlam, hco⟩ := (ha ω).2
    refine ⟨(C ^ 2 + 1) / lam, by positivity, fun w e he hle ↦ ?_⟩
    have hall : ∀ t, |R ω w t| ≤ e * ‖t‖ := by
      refine fun t ↦ (denseRange_denseSeq (ZeroTraceSobolev U)).induction_on
        (p := fun t ↦ |R ω w t| ≤ e * ‖t‖) t
        (isClosed_le (hcont ω w).abs (continuous_const.mul continuous_norm)) fun k ↦ ?_
      have h := (le_iSup (fun k ↦ ENNReal.ofReal (|R ω w (v k)| / ‖v k‖)) k).trans hle
      rw [ENNReal.ofReal_le_ofReal_iff he] at h
      rcases eq_or_ne (v k) 0 with h0 | h0
      · have : R ω w 0 = 0 := by
          rw [hform]
          refine integral_eq_zero_of_ae ?_
          have h00 : locMeas_grad (0 : ZeroTraceSobolev U) =ᵐ[volume.restrict U] 0 := by
            simp only [locMeas_grad, map_zero]
            exact Lp.coeFn_zero _ _ _
          filter_upwards [h00] with x hx
          rw [hx]
          simp [vecDot]
        rw [← hv, h0, this, abs_zero, norm_zero, mul_zero]
      · exact (div_le_iff₀ (norm_pos_iff.2 h0)).1 h
    set z := w - s ω with hz
    have henergy : lam * ‖ZeroTraceSobolev.gradient z‖ ^ 2 ≤ R ω w z := by
      rw [hform, ← hz, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae ((L2.integrable_inner _ _).const_mul lam)
        (locMeas_integrable_vecDot (locMeas_memLp_flux (ha ω).1 (hgrad z)) (hgrad z)) ?_
      filter_upwards [hco, coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z)]
        with x hx hg
      simp only [locMeas_grad]
      rw [HilbertVec.inner_def, hg, vecDot_comm (matVecMul (a ω x) _)]
      exact hx _
    have hnorm : ‖z‖ ^ 2 ≤ (C ^ 2 + 1) * ‖ZeroTraceSobolev.gradient z‖ ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 (hp z)
      rw [ZeroTraceSobolev.norm_sq_eq]
      rw [mul_pow] at h
      linarith only [h]
    have h1 : lam * ‖z‖ * ‖z‖ ≤ (C ^ 2 + 1) * e * ‖z‖ := by
      have h2 := mul_le_mul_of_nonneg_left hnorm hlam.le
      have h3 := mul_le_mul_of_nonneg_left (henergy.trans ((le_abs_self _).trans (hall z)))
        (by positivity : 0 ≤ C ^ 2 + 1)
      nlinarith only [h2, h3]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_comm]
    rcases (norm_nonneg z).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · exact le_of_mul_le_mul_right h1 h0
  have hupper (ω : Ω) : Tendsto (N ω) (𝓝 (s ω)) (𝓝 0) := by
    have hM : MemLp (fun x ↦ a ω x) ⊤ (volume.restrict U) :=
      MemLp.of_eval fun i ↦ MemLp.of_eval ((ha ω).1 i)
    obtain ⟨K, hK, hb⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ w t, |R ω w t| ≤ K * ‖w - s ω‖ * ‖t‖ := by
      let T : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) :=
        matToHilbertOperator d
      set B := lpNorm (fun x ↦ a ω x) ⊤ (volume.restrict U) with hB
      refine ⟨‖T‖ * B, mul_nonneg T.opNorm_nonneg lpNorm_nonneg, fun w t ↦ ?_⟩
      have hae : ∀ᵐ x ∂volume.restrict U, ‖a ω x‖ ≤ B := ae_le_lpNorm_exponent_top hM
      set Dz := ZeroTraceSobolev.gradient (w - s ω) with hDz
      set Dt := ZeroTraceSobolev.gradient t with hDt
      have hint : Integrable (fun x ↦ (‖T‖ * B) * (‖Dz x‖ * ‖Dt x‖)) (volume.restrict U) :=
        ((Lp.memLp Dz).norm.integrable_mul (Lp.memLp Dt).norm).const_mul _
      have h1 : |R ω w t| ≤ (‖T‖ * B) * ∫ x in U, ‖Dz x‖ * ‖Dt x‖ := by
        rw [hform, ← integral_const_mul, ← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hint ?_
        filter_upwards [hae, coeFn_hilbertVectorL2ToVectorL2 Dz,
          coeFn_hilbertVectorL2ToVectorL2 Dt] with x hx h2 h3
        have h4 : vecDot (matVecMul (a ω x) (locMeas_grad (w - s ω) x)) (locMeas_grad t x) =
            ⟪HilbertVec.applyMat (a ω x) (Dz x), Dt x⟫ := by
          simp only [locMeas_grad, ← hDz, ← hDt, h2, h3]
          rw [HilbertVec.applyMat_apply, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
        rw [h4, ← mul_assoc]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (ContinuousLinearMap.le_opNorm (T (a ω x)) _).trans (mul_le_mul_of_nonneg_right
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx T.opNorm_nonneg)) (norm_nonneg _))
      have h5 : ∫ x in U, ‖Dz x‖ * ‖Dt x‖ ≤ ‖Dz‖ * ‖Dt‖ := by
        have h6 := real_inner_le_norm ((Lp.memLp Dz).norm.toLp _) ((Lp.memLp Dt).norm.toLp _)
        rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _),
          eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def, ← Lp.norm_def,
          L2.inner_def] at h6
        refine le_of_eq_of_le (integral_congr_ae ?_) h6
        filter_upwards [(Lp.memLp Dz).norm.coeFn_toLp, (Lp.memLp Dt).norm.coeFn_toLp] with x h7 h8
        rw [h7, h8]
        exact mul_comm _ _
      have hle (z : ZeroTraceSobolev U) : ‖ZeroTraceSobolev.gradient z‖ ≤ ‖z‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [ZeroTraceSobolev.norm_sq_eq]
        exact le_add_of_nonneg_left (sq_nonneg _)
      refine h1.trans ((mul_le_mul_of_nonneg_left h5 (mul_nonneg T.opNorm_nonneg
        lpNorm_nonneg)).trans ?_)
      rw [mul_assoc (‖T‖ * B)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hle _) (hle _) (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg T.opNorm_nonneg lpNorm_nonneg)
    have hlim : Tendsto (fun w ↦ ENNReal.ofReal (K * ‖w - s ω‖)) (𝓝 (s ω)) (𝓝 0) := by
      have h : Continuous fun w ↦ ENNReal.ofReal (K * ‖w - s ω‖) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using h.tendsto (s ω)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun w ↦ iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_
    exact div_le_of_le_mul₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) (hb w (v k))
  -- the first element of the dense sequence with a small residual
  have hex (q : ℕ) (ω : Ω) : ∃ k, N ω (v k) ≤ ENNReal.ofReal (1 / (q + 1)) := by
    have h := (hupper ω).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2
      (Nat.one_div_pos_of_nat (n := q) (α := ℝ))))
    obtain ⟨V, hV, hVo, hsV⟩ := _root_.mem_nhds_iff.1 h
    obtain ⟨k, hk⟩ := (denseRange_denseSeq (ZeroTraceSobolev U)).exists_mem_open hVo ⟨_, hsV⟩
    exact ⟨k, hV hk⟩
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun q ω ↦ v (Nat.find (hex q ω))) (fun q ↦ ?_) (tendsto_pi_nhds.2 fun ω ↦ ?_)
  · have hk : Measurable fun ω ↦ Nat.find (hex q ω) :=
      measurable_find (hex q) fun k ↦ measurableSet_le (hNm (v k)) measurable_const
    exact (StronglyMeasurable.of_discrete (f := v)).comp_measurable hk
  · obtain ⟨K, hK, h⟩ := hlower ω
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun q ↦ h _ (1 / (q + 1)) (by positivity) (Nat.find_spec (hex q ω))) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K

/-! ### The comparison slope -/

variable [NeZero d] {W : Set (Vec d)} {z' : Vec d} {L' : ℤ}

/-- The entry `(i, j)` of the comparison slope, read out by the density of `e_i`. -/
private theorem locMeas_compareSlope_entry
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) (h₁ : cube z' L' ⊆ W) (h₂ : W ⊆ U)
    {aU aW : CoeffField d} (haU : IsUniformlyElliptic U aU) (haW : IsUniformlyElliptic W aW)
    (T : Mat d) (i j : Fin d) :
    compareSlope hU hW (cube_isDomain z' L') h₁ h₂ haU haW T i j =
      ∫ x in cube z' L', readoutDensity z' L' (basisVec i) x *
        compareDifference hU hW (cube_isDomain z' L') h₁ h₂ haU haW T (basisVec j) x := by
  rw [integral_readoutDensity_mul_eq_vecDot_affineSlope (cube_isDomain z' L'),
    ← (eq_compareSlope_iff _ _ _ h₁ h₂ haU haW T _).1 rfl (basisVec j)]
  simp [vecDot, matVecMul, basisVec_apply]

/-- The read-out of the two corrections: the entry is the affine part plus two inner products. -/
private theorem locMeas_compareSlope_split
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) (h₁ : cube z' L' ⊆ W) (h₂ : W ⊆ U)
    (i : Fin d) :
    ∃ (ℓU : ScalarL2 U) (ℓW : ScalarL2 W) (b : Vec d), ∀ {aU aW : CoeffField d}
      (haU : IsUniformlyElliptic U aU) (haW : IsUniformlyElliptic W aW) (T : Mat d) (j : Fin d),
      compareSlope hU hW (cube_isDomain z' L') h₁ h₂ haU haW T i j =
        vecDot b (basisVec j - matVecMul (1 + T) (basisVec j)) +
          ⟪ℓU, ZeroTraceSobolev.toL2 (solutionZeroTrace U hU aU haU (basisVec j) 0)⟫ -
          ⟪ℓW, ZeroTraceSobolev.toL2
            (solutionZeroTrace W hW aW haW (matVecMul (1 + T) (basisVec j)) 0)⟫ := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hW.2.1.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (cube z' L')) :=
    isFiniteMeasure_restrict.2 (cube_isDomain z' L').2.1.measure_lt_top.ne
  set ρ := readoutDensity z' L' (basisVec i) with hρ
  have hm : MeasurableSet (cube z' L') := (cube_isDomain z' L').1.measurableSet
  -- pairing with `ρ` on the grandchild is an inner product on any larger set
  have hpair (V : Set (Vec d)) [IsFiniteMeasure (volume.restrict V)] (hV : cube z' L' ⊆ V) :
      ∃ ℓ : ScalarL2 V, ∀ w : ScalarL2 V,
        ⟪ℓ, w⟫ = ∫ x in cube z' L', ρ x * w x := by
    have h : MemLp ((cube z' L').indicator ρ) 2 (volume.restrict V) :=
      ((memLp_readoutDensity z' L' (basisVec i)).restrict V).indicator hm
    refine ⟨h.toLp _, fun w ↦ ?_⟩
    rw [L2.inner_def]
    have h0 : ∫ x in cube z' L', ρ x * w x =
        ∫ x in V, (cube z' L').indicator (fun x ↦ ρ x * w x) x := by
      rw [setIntegral_indicator hm, Set.inter_eq_right.2 hV]
    rw [h0]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxc : x ∈ cube z' L'
    · simp [Set.indicator_of_mem hxc, mul_comm]
    · simp [Set.indicator_of_notMem hxc]
  obtain ⟨ℓU, hℓU⟩ := hpair U (h₁.trans h₂)
  obtain ⟨ℓW, hℓW⟩ := hpair W h₁
  have hρ2 : MemLp ρ 2 (volume.restrict (cube z' L')) :=
    (memLp_readoutDensity z' L' (basisVec i)).restrict _
  have hx (k : Fin d) : MemLp (fun x : Vec d ↦ x k) 2 (volume.restrict (cube z' L')) := by
    obtain ⟨r, hr⟩ := (cube_isDomain z' L').2.1.subset_closedBall (0 : Vec d)
    refine MemLp.of_bound (measurable_pi_apply k).aestronglyMeasurable r
      (ae_restrict_of_forall_mem hm fun x hx ↦ ?_)
    exact (norm_le_pi_norm x k).trans (mem_closedBall_zero_iff.1 (hr hx))
  refine ⟨ℓU, ℓW, fun k ↦ ∫ x in cube z' L', ρ x * x k, fun {aU aW} haU haW T j ↦ ?_⟩
  set wU := ZeroTraceSobolev.toL2 (solutionZeroTrace U hU aU haU (basisVec j) 0)
  set wW := ZeroTraceSobolev.toL2
    (solutionZeroTrace W hW aW haW (matVecMul (1 + T) (basisVec j)) 0)
  set η := basisVec j - matVecMul (1 + T) (basisVec j) with hη
  have haff : Integrable (fun x ↦ ρ x * vecDot η x) (volume.restrict (cube z' L')) :=
    hρ2.integrable_mul (memLp_finsetSum _ fun k _ ↦ (hx k).const_mul (η k))
  have hUi : Integrable (fun x ↦ ρ x * wU x) (volume.restrict (cube z' L')) :=
    hρ2.integrable_mul ((Lp.memLp wU).mono_measure (Measure.restrict_mono (h₁.trans h₂) le_rfl))
  have hWi : Integrable (fun x ↦ ρ x * wW x) (volume.restrict (cube z' L')) :=
    hρ2.integrable_mul ((Lp.memLp wW).mono_measure (Measure.restrict_mono h₁ le_rfl))
  have hb : vecDot (fun k ↦ ∫ x in cube z' L', ρ x * x k) η =
      ∫ x in cube z' L', ρ x * vecDot η x := by
    simp only [vecDot, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only; ring)
    · intro k _
      exact ((hρ2.integrable_mul (hx k)).const_mul (η k)).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)
  rw [locMeas_compareSlope_entry, hℓU, hℓW, hb, ← hρ]
  have hsum : Integrable (fun x ↦ ρ x * vecDot η x + ρ x * wU x) (volume.restrict (cube z' L')) :=
    haff.add hUi
  rw [← integral_add haff hUi, ← integral_sub hsum hWi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_compareDifference hU hW (cube_isDomain z' L') h₁ h₂ haU haW T
    (basisVec j)] with x h
  rw [h, hη]
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The comparison slope is measurable along jointly measurable families of fields. -/
theorem measurable_compareSlope_of_prod {Ω : Type*} [MeasurableSpace Ω]
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) (h₁ : cube z' L' ⊆ W) (h₂ : W ⊆ U)
    {aU aW : Ω → CoeffField d}
    (hmU : ∀ i j, Measurable fun p : Vec d × Ω ↦ aU p.2 p.1 i j)
    (hmW : ∀ i j, Measurable fun p : Vec d × Ω ↦ aW p.2 p.1 i j)
    (haU : ∀ ω, IsUniformlyElliptic U (aU ω)) (haW : ∀ ω, IsUniformlyElliptic W (aW ω))
    {T : Ω → Mat d} (hT : ∀ i j, Measurable fun ω ↦ T ω i j) (i j : Fin d) :
    Measurable fun ω ↦
      compareSlope hU hW (cube_isDomain z' L') h₁ h₂ (haU ω) (haW ω) (T ω) i j := by
  obtain ⟨ℓU, ℓW, b, h⟩ := locMeas_compareSlope_split hU hW h₁ h₂ i
  simp only [h]
  have hslope : Measurable fun ω ↦ matVecMul (1 + T ω) (basisVec j) :=
    Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun l _ ↦
      ((measurable_const (a := (1 : Mat d) k l)).add (hT k l)).mul_const _
  have hsolU := stronglyMeasurable_solutionZeroTrace_of_prod hU hmU haU
    (ξ := fun _ ↦ basisVec j) measurable_const 0
  have hsolW := stronglyMeasurable_solutionZeroTrace_of_prod hW hmW haW hslope 0
  refine (Measurable.add ?_ ?_).sub ?_
  · exact Finset.measurable_sum _ fun k _ ↦ (measurable_const.sub
      ((measurable_pi_apply k).comp hslope)).const_mul _
  · exact ((continuous_const.inner ZeroTraceSobolev.toL2.continuous).comp_stronglyMeasurable
      hsolU).measurable
  · exact ((continuous_const.inner ZeroTraceSobolev.toL2.continuous).comp_stronglyMeasurable
      hsolW).measurable

/-- The energy estimate and the Poincaré inequality for `F(V, ξ, 0; a) - ℓ_ξ`. -/
private theorem locMeas_exists_norm_toL2_le {V : Set (Vec d)}
    (hV : IsOpen V ∧ Bornology.IsBounded V ∧ V.Nonempty) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoeffField d) (ha : IsUniformlyElliptic V a) (ξ : Vec d) (K : ℝ),
      0 ≤ K → (∀ᵐ x ∂volume.restrict V, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ)) →
      (∀ᵐ x ∂volume.restrict V, ∀ i j, |a x i j| ≤ K) →
      ‖ZeroTraceSobolev.toL2 (solutionZeroTrace V hV a ha ξ 0)‖ ≤ C * K * ‖ξ‖ := by
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hV.2.1.measure_lt_top.ne
  obtain ⟨CP, hCP, hp⟩ := Model.exists_poincare_zeroTraceSobolev hV.1 hV.2.1
  set m : ℝ := measureUnivNNReal (volume.restrict V) ^ (2 : ℝ≥0∞).toReal⁻¹ with hm
  have hm0 : 0 ≤ m := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  refine ⟨CP * (m * Real.sqrt d * d) / lam, by positivity, fun a ha ξ K hK hco hbd ↦ ?_⟩
  set w := solutionZeroTrace V hV a ha ξ 0 with hw
  have hflux : MemLp (fun x ↦ matVecMul (a x) ξ) 2 (volume.restrict V) :=
    locMeas_memLp_flux ha.1 (memLp_const ξ)
  set F : HilbertVectorL2 V := vectorL2ToHilbertVectorL2 (hflux.toLp _) with hF
  have hFae : ∀ᵐ x ∂volume.restrict V,
      F x = HilbertVec.ofVec (matVecMul (a x) ξ) ∧
        hilbertVectorL2ToVectorL2 F x = matVecMul (a x) ξ := by
    filter_upwards [coeFn_vectorL2ToHilbertVectorL2 (hflux.toLp _), hflux.coeFn_toLp,
      coeFn_hilbertVectorL2ToVectorL2 F] with x h1 h2 h3
    change F x = _ at h1
    rw [h3, h1, h2, HilbertVec.toVec_ofVec]
    exact ⟨rfl, rfl⟩
  have hweak : IsWeakSolution V a 0 (hilbertVectorL2ToVectorL2 F) w := by
    intro φ
    have h := (eq_solution_iff V hV a ha ξ 0 _).1 hw φ
    have h0 : ∫ x in V, vecDot ((0 : VectorL2 V) x) (locMeas_grad φ x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict V)] with x hx
      rw [hx]
      simp [vecDot]
    have hsplit : ∫ x in V, vecDot (matVecMul (a x) (ξ + locMeas_grad w x)) (locMeas_grad φ x) =
        (∫ x in V, vecDot (matVecMul (a x) ξ) (locMeas_grad φ x)) +
          ∫ x in V, vecDot (matVecMul (a x) (locMeas_grad w x)) (locMeas_grad φ x) := by
      rw [← integral_add (locMeas_integrable_vecDot (U := V) hflux (Lp.memLp _))
        (locMeas_integrable_vecDot (U := V) (locMeas_memLp_flux ha.1 (Lp.memLp _)) (Lp.memLp _))]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [vecDot, matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
    have hr : ∫ x in V, vecDot (hilbertVectorL2ToVectorL2 F x) (locMeas_grad φ x) =
        ∫ x in V, vecDot (matVecMul (a x) ξ) (locMeas_grad φ x) :=
      integral_congr_ae (hFae.mono fun x hx ↦ by simp only [hx.2])
    simp only [zero_add]
    change ∫ x in V, vecDot (matVecMul (a x) (locMeas_grad w x)) (locMeas_grad φ x) =
      -∫ x in V, vecDot (hilbertVectorL2ToVectorL2 F x) (locMeas_grad φ x)
    rw [hr]
    change ∫ x in V, vecDot (matVecMul (a x) (ξ + locMeas_grad w x)) (locMeas_grad φ x) =
      -∫ x in V, vecDot ((0 : VectorL2 V) x) (locMeas_grad φ x) at h
    rw [hsplit, h0, neg_zero] at h
    linarith only [h]
  have henergy := norm_gradient_le_of_weakSolution ha hlam hco hweak
  have hFn : ‖F‖ ≤ m * (Real.sqrt d * (d * (K * ‖ξ‖))) := by
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [hFae, hbd] with x hx hb
    rw [hx.1]
    have hcoord (i : Fin d) : |matVecMul (a x) ξ i| ≤ d * (K * ‖ξ‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [abs_mul]
      exact mul_le_mul (hb i j) (norm_le_pi_norm ξ j) (abs_nonneg _) hK
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [← real_inner_self_eq_norm_sq, HilbertVec.inner_def, HilbertVec.toVec_ofVec, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d)]
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (d * (K * ‖ξ‖)) ^ 2) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [← pow_two, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  refine (hp w).trans ((mul_le_mul_of_nonneg_left (henergy.trans
    (div_le_div_of_nonneg_right hFn hlam.le)) hCP).trans_eq ?_)
  ring

/-- The comparison slope is bounded by the sizes `K` of the two fields and by `T`, with a
constant which depends only on the three sets and the ellipticity constant `λ`. -/
theorem exists_abs_compareSlope_le
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
    (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty) (h₁ : cube z' L' ⊆ W) (h₂ : W ⊆ U)
    {lam : ℝ} (hlam : 0 < lam) (i j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (aU aW : CoeffField d) (haU : IsUniformlyElliptic U aU)
      (haW : IsUniformlyElliptic W aW) (T : Mat d) (K : ℝ), 0 ≤ K →
      (∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (aU x) ζ)) →
      (∀ᵐ x ∂volume.restrict W, ∀ ζ : Vec d,
        lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (aW x) ζ)) →
      (∀ᵐ x ∂volume.restrict U, ∀ k l, |aU x k l| ≤ K) →
      (∀ᵐ x ∂volume.restrict W, ∀ k l, |aW x k l| ≤ K) →
      |compareSlope hU hW (cube_isDomain z' L') h₁ h₂ haU haW T i j| ≤
        C * (1 + K) * (1 + ‖T‖) := by
  obtain ⟨ℓU, ℓW, b, h⟩ := locMeas_compareSlope_split hU hW h₁ h₂ i
  obtain ⟨CU, hCU, hbU⟩ := locMeas_exists_norm_toL2_le hU hlam
  obtain ⟨CW, hCW, hbW⟩ := locMeas_exists_norm_toL2_le hW hlam
  set B : ℝ := ∑ k, |b k| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B * d + ‖ℓU‖ * CU + ‖ℓW‖ * CW * (d + 1), by positivity,
    fun aU aW haU haW T K hK hcoU hcoW hKU hKW ↦ ?_⟩
  have he : ‖(basisVec j : Vec d)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ by
    rw [basisVec_apply]
    split_ifs <;> simp
  have hTe (k : Fin d) : |matVecMul T (basisVec j) k| ≤ ‖T‖ := by
    have h : matVecMul T (basisVec j) k = T k j := by simp [matVecMul, basisVec_apply]
    rw [h]
    exact Matrix.norm_entry_le_entrywise_sup_norm T
  have hsplit : matVecMul (1 + T) (basisVec j) =
      basisVec j + matVecMul T (basisVec j) := by
    change (1 + T).mulVec _ = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    rfl
  have hslope : ‖matVecMul (1 + T) (basisVec j)‖ ≤ 1 + ‖T‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add he
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hTe))
  have h1 : |vecDot b (basisVec j - matVecMul (1 + T) (basisVec j))| ≤ B * ‖T‖ := by
    rw [hsplit, sub_add_cancel_left, hB, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, Pi.neg_apply, abs_neg]
    exact mul_le_mul_of_nonneg_left (hTe k) (abs_nonneg _)
  have h2 := (abs_real_inner_le_norm ℓU _).trans (mul_le_mul_of_nonneg_left
    ((hbU aU haU (basisVec j) K hK hcoU hKU).trans
      (mul_le_of_le_one_right (mul_nonneg hCU hK) he)) (norm_nonneg ℓU))
  have h3 := (abs_real_inner_le_norm ℓW _).trans (mul_le_mul_of_nonneg_left
    ((hbW aW haW (matVecMul (1 + T) (basisVec j)) K hK hcoW hKW).trans
      (mul_le_mul_of_nonneg_left hslope (mul_nonneg hCW hK))) (norm_nonneg ℓW))
  rw [h]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
    ((add_le_add (add_le_add h1 h2) h3).trans ?_))
  have hT := norm_nonneg T
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hX : 1 ≤ (1 + K) * (1 + ‖T‖) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hK) (le_add_of_nonneg_right hT)
  have e1 : B * ‖T‖ ≤ B * d * ((1 + K) * (1 + ‖T‖)) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans hX) hd1)
    nlinarith only [mul_nonneg hK hT, hK]
  have e2 : ‖ℓU‖ * (CU * K) ≤ ‖ℓU‖ * CU * ((1 + K) * (1 + ‖T‖)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) hCU)
    nlinarith only [mul_nonneg hK hT, hT]
  have e3 : ‖ℓW‖ * (CW * K * (1 + ‖T‖)) ≤ ‖ℓW‖ * CW * (d + 1) * ((1 + K) * (1 + ‖T‖)) := by
    rw [show ‖ℓW‖ * (CW * K * (1 + ‖T‖)) = ‖ℓW‖ * CW * (K * (1 + ‖T‖)) by ring,
      mul_assoc (‖ℓW‖ * CW)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) hCW)
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (add_nonneg zero_le_one hT)) (le_mul_of_one_le_left (zero_le_one.trans hX) ?_)
    exact le_add_of_nonneg_left hd
  refine (add_le_add (add_le_add e1 e2) e3).trans_eq ?_
  ring

end AnomalousScaling.LocalStability
