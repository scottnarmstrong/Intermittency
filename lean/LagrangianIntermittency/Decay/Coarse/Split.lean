module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Prelim.Shared.SineH2
public import AnomalousScaling.Model.Core.Cubes
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.FaceGeometry
import LagrangianIntermittency.Decay.Coarse.Cells
import LagrangianIntermittency.Decay.Coarse.Dual
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import SpontaneousStochasticity.EuclideanProjection.DirichletSpaces
import SpontaneousStochasticity.Gauge.Weak
import SpontaneousStochasticity.Perturb.SkewDivergence

/-!
# Intermediate frequencies: the split into cells and drift ((e.decay.split))

`sections/12-decay.tex:44-56`. For one solution `w` of `-∇·a∇w = F` in `U` and one `p`, split
`∫ ∇p·(a−σ)∇w` into the cell terms of `a − c_y` and `h − c_y`, bounded by the cell estimate, and
the global drift term, rewritten with `b_j = Σ_i ∂_i h_ij`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- One pair `(p, w)`: the split of `∫ ∇p·(a−σ)∇w` into cells and the drift, with Young's
inequality in both pieces. -/
theorem lldec2_pair (d : ℕ) [NeZero d] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hcell : ∀ (x : Vec d) (k : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube x k) a → ∀ σ : ℝ, 0 < σ →
      ∀ (w p : H1Function (cube x k)) (H : HasWeakHessianOn (cube x k) p) (F : Vec d → ℝ),
        MemScalarL2 (cube x k) F →
        (∀ v : H10Function (cube x k),
          ∫ y in cube x k, vecDot (matVecMul (a y) (w.grad y)) (v.toH1Function.grad y) =
            ∫ y in cube x k, F y * v.toH1Function.toFun y) →
      ∀ M : Vec d → Mat d, (∀ i j, ContDiff ℝ 1 fun y ↦ M y i j) → ∀ B : ℝ, 0 ≤ B →
        (∀ y ∈ cube x k, ∀ i j, |M y i j| ≤ B) →
        (∀ y ∈ cube x k, ∀ i j l,
          |fderiv ℝ (fun z ↦ M z i j) y (basisVec l)| ≤ (3 : ℝ) ^ (-k) * B) →
        |volumeAverage (cube x k)
            (fun y ↦ vecDot (matVecMul (a y) (w.grad y) - σ • w.grad y) (p.grad y))| +
          |volumeAverage (cube x k)
            (fun y ↦ vecDot (w.grad y) (fun i ↦ ∑ j, M y j i * p.grad y j))| ≤
          C₀ * (1 + homogErrorS (1 / 8) 1 x k a σ) ^ 2 * (1 + B / σ) *
            (Real.sqrt (volumeAverage (cube x k) fun y ↦ vecNormSq (p.grad y)) +
              (3 : ℝ) ^ k * Real.sqrt (volumeAverage (cube x k)
                fun y ↦ ∑ i, ∑ j, H.hess i j y ^ 2)) *
            (Real.sqrt σ * Real.sqrt (volumeAverage (cube x k)
                fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y))) +
              (3 : ℝ) ^ k * Real.sqrt (volumeAverage (cube x k) fun y ↦ F y ^ 2)))
    {Θ : ℝ} (hΘ : 0 ≤ Θ) {x : Vec d} {k l : ℤ} (hk : k ≤ l) {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) {h : Vec d → Mat d}
    (hh : ∀ i j, ContDiff ℝ 1 fun z ↦ h z i j) (hskew : ∀ z, matTranspose (h z) = -h z)
    {c : (Fin d → ℤ) → Mat d} (hc : ∀ y, matTranspose (c y) = -c y) {σ : ℝ} (hσ : 0 < σ)
    {D : (Fin d → ℤ) → ℝ} (I : Finset (Fin d → ℤ))
    (hI : (I : Set (Fin d → ℤ)) = cellIndex d k l)
    (hD : ∀ y ∈ I, 0 ≤ D y ∧ D y ≤ Θ ∧
      homogErrorS (1 / 8) 1 (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k
        (fun z ↦ a z - c y) σ ≤ Θ)
    (hMb : ∀ y ∈ I, ∀ z ∈ cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k, ∀ i j,
      |h z i j - c y i j| ≤ σ * D y)
    (hDb : ∀ y ∈ I, ∀ z ∈ cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k, ∀ i j m,
      |fderiv ℝ (fun z ↦ h z i j) z (basisVec m)| ≤ (3 : ℝ) ^ (-k) * (σ * D y))
    (w p : H10Function (cube x l)) (H : HasWeakHessianOn (cube x l) p.toH1Function)
    {F : Vec d → ℝ} (hF : MemScalarL2 (cube x l) F)
    (heq : ∀ v : H10Function (cube x l),
      ∫ z in cube x l, vecDot (matVecMul (a z) (w.toH1Function.grad z)) (v.toH1Function.grad z) =
        ∫ z in cube x l, F z * v.toH1Function.toFun z)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    |∫ z in cube x l, vecDot (matVecMul (a z) (w.toH1Function.grad z) -
        σ • w.toH1Function.grad z) (p.toH1Function.grad z)| ≤
      C₀ * (1 + Θ) ^ 3 *
        (t * ((∫ z in cube x l, vecNormSq (p.toH1Function.grad z)) +
            ((3 : ℝ) ^ k) ^ 2 * ∫ z in cube x l, ∑ i, ∑ j, H.hess i j z ^ 2) +
          (σ * (∫ z in cube x l, vecDot (w.toH1Function.grad z)
              (matVecMul (a z) (w.toH1Function.grad z))) +
            ((3 : ℝ) ^ k) ^ 2 * ∫ z in cube x l, F z ^ 2) / t) +
      (s * (∫ z in cube x l, vecNormSq (p.toH1Function.grad z)) +
        (d : ℝ) ^ 3 * σ ^ 2 / (4 * s * ((3 : ℝ) ^ k) ^ 2) *
          ∑ y ∈ I, D y ^ 2 * ∫ z in cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k,
            w.toH1Function.toFun z ^ 2) := by
  have hU : IsOpenBoundedConvexDomain (cube x l) := (compare_cube_domain x l).1
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 hU.isBoundedDomain.isBounded.measure_lt_top.ne
  set V : (Fin d → ℤ) → Set (Vec d) := fun y ↦
    cube (x + (3 : ℝ) ^ k • fun i ↦ (y i : ℝ)) k with hV
  have hsub (y) (hy : y ∈ I) : V y ⊆ cube x l :=
    (cube_cellPartition hk x).2.1 y (hI ▸ Finset.mem_coe.2 hy)
  set τ := (3 : ℝ) ^ k with hτ
  have hτ0 : 0 < τ := zpow_pos three_pos _
  set u := w.toH1Function with hu
  let q : H1Function (cube x l) := p.toH1Function
  have hae := ha.1
  -- the integrands on `U`
  have hu2 : ∀ i, MemLp (fun z ↦ u.grad z i) 2 (volume.restrict (cube x l)) := u.grad_memL2
  have hq2 : ∀ i, MemLp (fun z ↦ q.grad z i) 2 (volume.restrict (cube x l)) := q.grad_memL2
  have iA : Integrable (fun z ↦ vecDot (matVecMul (a z) (u.grad z)) (q.grad z))
      (volume.restrict (cube x l)) := lldec2_integrable_form hae hu2 hq2
  have iσ : Integrable (fun z ↦ vecDot (σ • u.grad z) (q.grad z)) (volume.restrict (cube x l)) := by
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integrable_finsetSum _ fun i _ ↦ ((hu2 i).integrable_mul (hq2 i)).const_mul σ
  have iT : Integrable (fun z ↦ vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z))
      (volume.restrict (cube x l)) := by
    refine (iA.sub iσ).congr (ae_of_all _ fun z ↦ ?_)
    simp [vecDot, sub_mul, Finset.sum_sub_distrib]
  set W : Fin d → Fin d → W1pFunction (cube x l) ∞ := fun i j ↦
    W1pFunction.ofContDiffOnIsOpenBoundedConvexDomain hU (hh i j) with hW
  have hhL (i j : Fin d) : MemLp (fun z ↦ h z i j) ∞ (volume.restrict (cube x l)) := (W i j).memLp
  have ih : Integrable (fun z ↦ vecDot (matVecMul (h z) (u.grad z)) (q.grad z))
      (volume.restrict (cube x l)) := lldec2_integrable_form hhL hu2 hq2
  have iG : Integrable (fun z ↦ vecNormSq (q.grad z)) (volume.restrict (cube x l)) := by
    simp only [vecNormSq, vecDot]
    exact integrable_finsetSum _ fun i _ ↦ (hq2 i).integrable_mul (hq2 i)
  have iH : Integrable (fun z ↦ ∑ i, ∑ j, H.hess i j z ^ 2) (volume.restrict (cube x l)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (show MemLp (H.hess i j) 2 (volume.restrict (cube x l)) from H.hess_memL2 i j).integrable_sq
  have iE : Integrable (fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z)))
      (volume.restrict (cube x l)) := by
    refine (lldec2_integrable_form hae hu2 hu2).congr (ae_of_all _ fun z ↦ ?_)
    simp only [vecDot, mul_comm]
  have iF : Integrable (fun z ↦ F z ^ 2) (volume.restrict (cube x l)) :=
    (show MemLp F 2 (volume.restrict (cube x l)) from hF).integrable_sq
  have iw : Integrable (fun z ↦ u.toFun z ^ 2) (volume.restrict (cube x l)) :=
    (show MemLp u.toFun 2 (volume.restrict (cube x l)) from u.memL2).integrable_sq
  -- the cells
  have hbound (y) (hy : y ∈ I) :
      |(∫ z in V y, vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z)) -
          ∫ z in V y, vecDot (matVecMul (h z) (u.grad z)) (q.grad z)| ≤
        C₀ * (1 + Θ) ^ 3 *
          (t * ((∫ z in V y, vecNormSq (q.grad z)) +
              τ ^ 2 * ∫ z in V y, ∑ i, ∑ j, H.hess i j z ^ 2) +
            (σ * (∫ z in V y, vecDot (u.grad z) (matVecMul (a z) (u.grad z))) +
              τ ^ 2 * ∫ z in V y, F z ^ 2) / t) := by
    have hVo : IsOpenBoundedConvexDomain (V y) := (compare_cube_domain _ _).1
    have : IsFiniteMeasure (volume.restrict (V y)) :=
      isFiniteMeasure_restrict.2 hVo.isBoundedDomain.isBounded.measure_lt_top.ne
    have hm : volume.restrict (V y) ≤ volume.restrict (cube x l) :=
      Measure.restrict_mono_set volume (hsub y hy)
    set a' : CoeffField d := fun z ↦ a z - c y with ha'
    have ha'e : IsUniformlyElliptic (V y) a' := lldec2_sub_elliptic (hsub y hy) ha (hc y)
    set uV := u.restrict hVo.isOpen (hsub y hy) with huV
    set qV := q.restrict hVo.isOpen (hsub y hy) with hqV
    set M : Vec d → Mat d := fun z ↦ h z - c y with hM
    have hsplit (z : Vec d) (ξ : Vec d) : matVecMul (a' z) ξ = matVecMul (a z) ξ -
        matVecMul (c y) ξ := by
      funext i
      simp [ha', matVecMul, sub_mul]
    have henergy (z : Vec d) : vecDot (u.grad z) (matVecMul (a' z) (u.grad z)) =
        vecDot (u.grad z) (matVecMul (a z) (u.grad z)) := by
      have e : vecDot (u.grad z) (matVecMul (a z) (u.grad z) - matVecMul (c y) (u.grad z)) =
          vecDot (u.grad z) (matVecMul (a z) (u.grad z)) -
            vecDot (u.grad z) (matVecMul (c y) (u.grad z)) := by
        simp [vecDot, mul_sub]
      rw [hsplit, e, lldec2_skew_form (hc y), sub_zero]
    have hweak (v : H10Function (V y)) :
        ∫ z in V y, vecDot (matVecMul (a' z) (uV.grad z)) (v.toH1Function.grad z) =
          ∫ z in V y, F z * v.toH1Function.toFun z := by
      set v' := v.extendByZeroToOpenSuperset hVo.isOpen.measurableSet hU.isOpen (hsub y hy) with hv'
      have hg : ∀ z, v'.toH1Function.grad z = (V y).indicator v.toH1Function.grad z := fun _ ↦ rfl
      have hf : ∀ z, v'.toH1Function.toFun z = (V y).indicator v.toH1Function.toFun z :=
        fun _ ↦ rfl
      have h1 := heq v'
      have e1 : ∫ z in cube x l, vecDot (matVecMul (a z) (u.grad z)) (v'.toH1Function.grad z) =
          ∫ z in V y, vecDot (matVecMul (a z) (u.grad z)) (v.toH1Function.grad z) := by
        have h0 : ∫ z in cube x l, vecDot (matVecMul (a z) (u.grad z)) (v'.toH1Function.grad z) =
            ∫ z in V y, vecDot (matVecMul (a z) (u.grad z)) (v'.toH1Function.grad z) :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet (hsub y hy)
            fun z hz ↦ by
              rw [hg, Set.indicator_of_notMem hz.2]
              simp [vecDot]
        rw [h0]
        refine setIntegral_congr_fun hVo.isOpen.measurableSet fun z hz ↦ ?_
        rw [hg, Set.indicator_of_mem hz]
      have e2 : ∫ z in cube x l, F z * v'.toH1Function.toFun z =
          ∫ z in V y, F z * v.toH1Function.toFun z := by
        have h0 : ∫ z in cube x l, F z * v'.toH1Function.toFun z =
            ∫ z in V y, F z * v'.toH1Function.toFun z :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.isOpen.measurableSet (hsub y hy)
            fun z hz ↦ by rw [hf, Set.indicator_of_notMem hz.2, mul_zero]
        rw [h0]
        refine setIntegral_congr_fun hVo.isOpen.measurableSet fun z hz ↦ ?_
        rw [hf, Set.indicator_of_mem hz]
      rw [e1, e2] at h1
      have h0 := SpontaneousStochasticity.Gauge.integral_constantSkew_eq_zero (hc y) uV v
      have i1 : Integrable (fun z ↦ vecDot (matVecMul (a z) (u.grad z)) (v.toH1Function.grad z))
          (volume.restrict (V y)) := lldec2_integrable_form
        (fun i j ↦ (hae i j).mono_measure hm) (fun i ↦ (hu2 i).mono_measure hm)
        v.toH1Function.grad_memL2
      have i2 : Integrable (fun z ↦ vecDot (matVecMul (c y) (u.grad z)) (v.toH1Function.grad z))
          (volume.restrict (V y)) := lldec2_integrable_form (a := fun _ ↦ c y)
        (fun i j ↦ memLp_const _) (fun i ↦ (hu2 i).mono_measure hm) v.toH1Function.grad_memL2
      have e3 : ∫ z in V y, vecDot (matVecMul (a' z) (u.grad z)) (v.toH1Function.grad z) =
          (∫ z in V y, vecDot (matVecMul (a z) (u.grad z)) (v.toH1Function.grad z)) -
            ∫ z in V y, vecDot (matVecMul (c y) (u.grad z)) (v.toH1Function.grad z) := by
        rw [← integral_sub i1 i2]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp [hsplit, vecDot, sub_mul, Finset.sum_sub_distrib]
      have e4 : ∫ z in V y, vecDot (matVecMul (c y) (u.grad z)) (v.toH1Function.grad z) = 0 := by
        rw [← h0]
        exact integral_congr_ae (ae_of_all _ fun z ↦ vecDot_comm _ _)
      change ∫ z in V y, vecDot (matVecMul (a' z) (u.grad z)) (v.toH1Function.grad z) = _
      rw [e3, e4, sub_zero, h1]
    obtain ⟨hD0, hDΘ, hE⟩ := hD y hy
    have hMd (i j : Fin d) : ContDiff ℝ 1 fun z ↦ M z i j := (hh i j).sub contDiff_const
    have hc' := hcell _ k a' ha'e σ hσ uV qV (H.restrict hVo.isOpen (hsub y hy)) F
      ((show MemLp F 2 (volume.restrict (cube x l)) from hF).mono_measure hm) hweak M hMd
      (σ * D y) (mul_nonneg hσ.le hD0) (fun z hz i j ↦ hMb y hy z hz i j) fun z hz i j m ↦ by
        have e : (fun z ↦ M z i j) = fun z ↦ h z i j - c y i j := rfl
        rw [e, fderiv_sub_const]
        exact hDb y hy z hz i j m
    change |volumeAverage (V y)
          (fun z ↦ vecDot (matVecMul (a' z) (u.grad z) - σ • u.grad z) (q.grad z))| +
        |volumeAverage (V y)
          (fun z ↦ vecDot (u.grad z) (fun i ↦ ∑ j, M z j i * q.grad z j))| ≤
      C₀ * (1 + homogErrorS (1 / 8) 1 (x + τ • fun i ↦ (y i : ℝ)) k a' σ) ^ 2 *
        (1 + σ * D y / σ) *
        (Real.sqrt (volumeAverage (V y) fun z ↦ vecNormSq (q.grad z)) +
          τ * Real.sqrt (volumeAverage (V y) fun z ↦ ∑ i, ∑ j, H.hess i j z ^ 2)) *
        (Real.sqrt σ * Real.sqrt (volumeAverage (V y)
            fun z ↦ vecDot (u.grad z) (matVecMul (a' z) (u.grad z))) +
          τ * Real.sqrt (volumeAverage (V y) fun z ↦ F z ^ 2)) at hc'
    simp only [henergy, mul_div_cancel_left₀ _ hσ.ne'] at hc'
    set E := homogErrorS (1 / 8) 1 (x + τ • fun i ↦ (y i : ℝ)) k a' σ with hEd
    have hE0 : 0 ≤ E := homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hK : C₀ * (1 + E) ^ 2 * (1 + D y) ≤ C₀ * (1 + Θ) ^ 3 := by
      have h := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1 + E ≤ 1 + Θ) 2)
        (by linarith : 1 + D y ≤ 1 + Θ) (by positivity) (by positivity)
      exact (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left h hC₀.le).trans_eq (by ring))
    set m := (volume (V y)).toReal with hm'
    have hm0 : 0 < m :=
      ENNReal.toReal_pos (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne
    have hsq (f : Vec d → ℝ) :
        Real.sqrt (volumeAverage (V y) f) = Real.sqrt (∫ z in V y, f z) / Real.sqrt m := by
      rw [volumeAverage, Real.sqrt_mul (inv_nonneg.2 hm0.le), Real.sqrt_inv, inv_mul_eq_div]
    have habs (f : Vec d → ℝ) : |volumeAverage (V y) f| = |∫ z in V y, f z| / m := by
      rw [volumeAverage, abs_mul, abs_of_nonneg (inv_nonneg.2 hm0.le), inv_mul_eq_div]
    rw [habs, habs, hsq, hsq, hsq, hsq] at hc'
    set G := ∫ z in V y, vecNormSq (q.grad z) with hG
    set Hs := ∫ z in V y, ∑ i, ∑ j, H.hess i j z ^ 2 with hHs
    set En := ∫ z in V y, vecDot (u.grad z) (matVecMul (a z) (u.grad z)) with hEn
    set Fn := ∫ z in V y, F z ^ 2 with hFn
    have hG0 : 0 ≤ G := integral_nonneg fun _ ↦ vecNormSq_nonneg _
    have hHs0 : 0 ≤ Hs := integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hFn0 : 0 ≤ Fn := integral_nonneg fun _ ↦ sq_nonneg _
    have hEn0 : 0 ≤ En := by
      obtain ⟨-, lam, hlam, hco⟩ := ha
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_mono hm hco] with z hz
      exact (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hz _)
    set X := Real.sqrt G + τ * Real.sqrt Hs with hX
    set Y := Real.sqrt σ * Real.sqrt En + τ * Real.sqrt Fn with hY
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    set J₁ := ∫ z in V y, vecDot (matVecMul (a' z) (u.grad z) - σ • u.grad z) (q.grad z) with hJ₁
    set J₂ := ∫ z in V y, vecDot (u.grad z) (fun i ↦ ∑ j, M z j i * q.grad z j) with hJ₂
    have hsum : |J₁| + |J₂| ≤ C₀ * (1 + Θ) ^ 3 * (X * Y) := by
      have e : C₀ * (1 + E) ^ 2 * (1 + D y) *
            (Real.sqrt G / Real.sqrt m + τ * (Real.sqrt Hs / Real.sqrt m)) *
            (Real.sqrt σ * (Real.sqrt En / Real.sqrt m) + τ * (Real.sqrt Fn / Real.sqrt m)) =
          C₀ * (1 + E) ^ 2 * (1 + D y) * (X * Y) / m := by
        have hms : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
        have hms0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
        rw [hX, hY]
        conv_rhs => rw [← hms]
        field_simp
      rw [e, ← add_div, div_le_div_iff_of_pos_right hm0] at hc'
      exact hc'.trans (mul_le_mul_of_nonneg_right hK (mul_nonneg hX0 hY0))
    have hyoung : X * Y ≤ t * (G + τ ^ 2 * Hs) + (σ * En + τ ^ 2 * Fn) / t := by
      have h1 : X ^ 2 ≤ 2 * (G + τ ^ 2 * Hs) := by
        refine add_sq_le.trans_eq ?_
        rw [mul_pow, Real.sq_sqrt hG0, Real.sq_sqrt hHs0]
      have h2 : Y ^ 2 ≤ 2 * (σ * En + τ ^ 2 * Fn) := by
        refine add_sq_le.trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hEn0, Real.sq_sqrt hFn0]
      have h3 : 2 * (X * Y) ≤ t * X ^ 2 + Y ^ 2 / t := by
        rw [← sub_nonneg]
        have e : t * X ^ 2 + Y ^ 2 / t - 2 * (X * Y) = (t * X - Y) ^ 2 / t := by
          field_simp
          ring
        rw [e]
        positivity
      have h4 := add_le_add (mul_le_mul_of_nonneg_left h1 ht.le)
        (div_le_div_of_nonneg_right h2 ht.le)
      have e : t * (2 * (G + τ ^ 2 * Hs)) + 2 * (σ * En + τ ^ 2 * Fn) / t =
          2 * (t * (G + τ ^ 2 * Hs) + (σ * En + τ ^ 2 * Fn) / t) := by ring
      linarith
    have iV₁ : Integrable (fun z ↦ vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z))
        (volume.restrict (V y)) := iT.mono_measure hm
    have iVh : Integrable (fun z ↦ vecDot (matVecMul (h z) (u.grad z)) (q.grad z))
        (volume.restrict (V y)) := ih.mono_measure hm
    have iV₂ : Integrable (fun z ↦ vecDot (u.grad z) (fun i ↦ ∑ j, M z j i * q.grad z j))
        (volume.restrict (V y)) := by
      have iVc : Integrable (fun z ↦ vecDot (matVecMul (c y) (u.grad z)) (q.grad z))
          (volume.restrict (V y)) := lldec2_integrable_form (a := fun _ ↦ c y)
        (fun i j ↦ memLp_const _) (fun i ↦ (hu2 i).mono_measure hm)
        (fun i ↦ (hq2 i).mono_measure hm)
      refine (iVh.sub iVc).congr (ae_of_all _ fun z ↦ ?_)
      have e : vecDot (u.grad z) (fun i ↦ ∑ j, M z j i * q.grad z j) =
          vecDot (matVecMul (M z) (u.grad z)) (q.grad z) := by
        simp only [vecDot, matVecMul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Pi.sub_apply]
      dsimp only
      rw [e]
      simp [hM, vecDot, matVecMul, sub_mul, Finset.sum_sub_distrib]
    have e : (∫ z in V y, vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z)) -
        ∫ z in V y, vecDot (matVecMul (h z) (u.grad z)) (q.grad z) = J₁ - J₂ := by
      rw [hJ₁, hJ₂, ← integral_sub iV₁ iVh, ← integral_sub ?_ iV₂]
      · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        have e : vecDot (u.grad z) (fun i ↦ ∑ j, M z j i * q.grad z j) =
            vecDot (matVecMul (h z) (u.grad z)) (q.grad z) -
              vecDot (matVecMul (c y) (u.grad z)) (q.grad z) := by
          simp only [vecDot, matVecMul, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [hM, Matrix.sub_apply]
          ring
        have e' : vecDot (matVecMul (a' z) (u.grad z) - σ • u.grad z) (q.grad z) =
            vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z) -
              vecDot (matVecMul (c y) (u.grad z)) (q.grad z) := by
          simp only [hsplit, vecDot, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring
        linear_combination e - e'
      · have iVc : Integrable (fun z ↦ vecDot (matVecMul (c y) (u.grad z)) (q.grad z))
            (volume.restrict (V y)) := lldec2_integrable_form (a := fun _ ↦ c y)
          (fun i j ↦ memLp_const _) (fun i ↦ (hu2 i).mono_measure hm)
          (fun i ↦ (hq2 i).mono_measure hm)
        refine (iV₁.sub iVc).congr (ae_of_all _ fun z ↦ ?_)
        simp only [Pi.sub_apply, hsplit, vecDot, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [e]
    exact (abs_sub _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left hyoung (by positivity)))
  -- the drift
  set b : Vec d → Vec d := fun z j ↦ ∑ i, (W i j).grad z i with hb
  have hglobal : ∫ z in cube x l, vecDot (matVecMul (h z) (u.grad z)) (q.grad z) =
      ∫ z in cube x l, u.toFun z * vecDot (b z) (q.grad z) := by
    have h := SpontaneousStochasticity.Perturb.perturb_skew_divergence_integral hU.isOpen
      hU.isBoundedDomain.isBounded W (ae_of_all _ hskew) 0 u p
    simp only [sub_zero] at h
    exact h
  have hbL (j : Fin d) : MemLp (fun z ↦ b z j) ∞ (volume.restrict (cube x l)) :=
    memLp_finsetSum _ fun i _ ↦ (W i j).gradMemLp i
  have ib : Integrable (fun z ↦ u.toFun z * vecDot (b z) (q.grad z))
      (volume.restrict (cube x l)) := by
    refine MemLp.integrable_mul (p := 2) (q := 2)
      (show MemLp u.toFun 2 (volume.restrict (cube x l)) from u.memL2) ?_
    exact memLp_finsetSum _ fun j _ ↦ (hbL j).mul (hq2 j) (r := 2)
  have hdrift (y) (hy : y ∈ I) :
      |∫ z in V y, u.toFun z * vecDot (b z) (q.grad z)| ≤
        s * (∫ z in V y, vecNormSq (q.grad z)) +
          (d : ℝ) ^ 3 * σ ^ 2 / (4 * s * τ ^ 2) * (D y ^ 2 * ∫ z in V y, u.toFun z ^ 2) := by
    have hm : volume.restrict (V y) ≤ volume.restrict (cube x l) :=
      Measure.restrict_mono_set volume (hsub y hy)
    set B := (d : ℝ) * (τ⁻¹ * (σ * D y)) with hB
    have hbB (z) (hz : z ∈ V y) (j : Fin d) : |b z j| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (show ∑ _ : Fin d, τ⁻¹ * (σ * D y) = B by simp [hB])
      rw [hτ, ← zpow_neg]
      exact hDb y hy z hz i j i
    have hVm : MeasurableSet (V y) := (compare_cube_domain _ _).1.isOpen.measurableSet
    have hpt : ∀ᵐ z ∂volume.restrict (V y), ‖u.toFun z * vecDot (b z) (q.grad z)‖ ≤
        s * vecNormSq (q.grad z) + d * B ^ 2 / (4 * s) * u.toFun z ^ 2 := by
      filter_upwards [ae_restrict_mem hVm] with z hz
      rw [Real.norm_eq_abs, vecDot, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 (j : Fin d) : |u.toFun z * (b z j * q.grad z j)| ≤
          s * q.grad z j ^ 2 + B ^ 2 / (4 * s) * u.toFun z ^ 2 := by
        have h2 : |u.toFun z * (b z j * q.grad z j)| ≤ |q.grad z j| * (B * |u.toFun z|) := by
          rw [abs_mul, abs_mul]
          have h3 := mul_le_mul_of_nonneg_right (hbB z hz j)
            (mul_nonneg (abs_nonneg (q.grad z j)) (abs_nonneg (u.toFun z)))
          linear_combination h3
        have h4 : |q.grad z j| * (B * |u.toFun z|) ≤
            s * |q.grad z j| ^ 2 + (B * |u.toFun z|) ^ 2 / (4 * s) := by
          rw [← sub_nonneg]
          have e : s * |q.grad z j| ^ 2 + (B * |u.toFun z|) ^ 2 / (4 * s) -
              |q.grad z j| * (B * |u.toFun z|) =
              (2 * s * |q.grad z j| - B * |u.toFun z|) ^ 2 / (4 * s) := by
            field_simp
            ring
          rw [e]
          positivity
        refine h2.trans (h4.trans_eq ?_)
        rw [mul_pow, sq_abs, sq_abs]
        ring
      refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, vecNormSq, vecDot, ← sq]
      ring
    have h1 := norm_integral_le_of_norm_le
      (((iG.mono_measure hm).const_mul s).add ((iw.mono_measure hm).const_mul
        (d * B ^ 2 / (4 * s)))) hpt
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add ((iG.mono_measure hm).const_mul s) ((iw.mono_measure hm).const_mul _),
      integral_const_mul, integral_const_mul, hB]
    field_simp
  -- sum over the cells
  have hT := lldec2_integral_cells hk x I hI iT
  have hh' := lldec2_integral_cells hk x I hI ih
  have hdec : (∫ z in cube x l, vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z)) =
      (∑ y ∈ I, ((∫ z in V y, vecDot (matVecMul (a z) (u.grad z) - σ • u.grad z) (q.grad z)) -
        ∫ z in V y, vecDot (matVecMul (h z) (u.grad z)) (q.grad z))) +
      ∑ y ∈ I, ∫ z in V y, u.toFun z * vecDot (b z) (q.grad z) := by
    rw [Finset.sum_sub_distrib, ← hT, ← hh', ← lldec2_integral_cells hk x I hI ib, hglobal]
    ring
  rw [hdec]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbound).trans_eq ?_)
    rw [lldec2_integral_cells hk x I hI iG, lldec2_integral_cells hk x I hI iH,
      lldec2_integral_cells hk x I hI iE, lldec2_integral_cells hk x I hI iF]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, hV]
    rfl
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hdrift).trans_eq ?_)
    rw [lldec2_integral_cells hk x I hI iG]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hV]
    rfl

end LagrangianIntermittency.Decay
