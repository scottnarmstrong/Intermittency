module

public import AnomalousScaling.Weighted.Defs.Observables
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Solution.Poincare
import AnomalousScaling.Prelim.Measurability.Stability
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Homogeneity

/-!
# Measurability of the maximal observable

AZ `sections/08-weighted.tex:21`. `S*_V` is lower semicontinuous in the field, in the uniform
topology on continuous fields with symmetric part `ν Id`: an admissible pair for `a` is shrunk to
have `𝒩 < 1` and then corrected, for a nearby field `b`, by the solution of a Dirichlet problem.
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open Algsuperdiff.Section4.Support (normalizedL2On IsDivFormWeakSolutionOn)
open scoped ENNReal Topology RealInnerProductSpace Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

theorem wtMaximal_congr (σbar : ℤ → ℝ) (Cδ : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ)
    (V : Window d) {a b : CoeffField d} (hab : Set.EqOn a b V.carrier) :
    maximalObservable σbar Cδ n e' p V a = maximalObservable σbar Cδ n e' p V b := by
  have hm : MeasurableSet V.carrier :=
    (isDomain_window V).1.measurableSet
  have h : ∀ u g, IsAdmissiblePair V a u g ↔ IsAdmissiblePair V b u g := fun u g ↦ by
    refine and_congr_right fun _ ↦ forall_congr' fun φ ↦ ?_
    rw [setIntegral_congr_fun hm fun x hx ↦ by rw [hab hx]]
  exact iSup_congr fun u ↦ iSup_congr fun g ↦ iSup_congr_Prop (h u g) fun _ ↦ rfl

private theorem wtMemVectorL2_mul {U : Set (Vec d)} {a : CoeffField d}
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) {G : Vec d → Vec d}
    (hG : MemVectorL2 U G) : MemVectorL2 U fun x ↦ matVecMul (a x) (G x) := by
  refine MemLp.of_eval fun i ↦ ?_
  simp only [matVecMul]
  exact memLp_finsetSum _ fun j _ ↦ (ha i j).mul (MemLp.eval hG j)

private theorem wtIntegrable_dot {U : Set (Vec d)} {F G : Vec d → Vec d} (hF : MemVectorL2 U F)
    (hG : MemVectorL2 U G) : Integrable (fun x ↦ vecDot (F x) (G x)) (volume.restrict U) :=
  integrable_finsetSum _ fun i _ ↦ (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

private theorem wtNorm_mulVec_le {A : Mat d} {δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ i j, |A i j| ≤ δ)
    (v : Vec d) :
    ‖HilbertVec.ofVec (matVecMul A v)‖ ≤ d * (d * δ) * ‖HilbertVec.ofVec v‖ := by
  have hv : ∀ j, |v j| ≤ ‖HilbertVec.ofVec v‖ := fun j ↦
    PiLp.norm_apply_le (HilbertVec.ofVec v) j
  have h1 : ∀ i, |matVecMul A v i| ≤ d * δ * ‖HilbertVec.ofVec v‖ := fun i ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (δ * ‖HilbertVec.ofVec v‖) fun j _ ↦ ?_).trans_eq
      (by simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
    rw [abs_mul]
    exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) hδ
  have h2 : ‖HilbertVec.ofVec (matVecMul A v)‖ ≤ ∑ i, |matVecMul A v i| := by
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  refine h2.trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h1 i).trans_eq ?_)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Correcting an admissible pair for `a` into one for a nearby field `b`: add the solution `z` of
`-∇·b∇z = ∇·((b - a)∇u)` with zero trace. -/
private theorem wtAdmissible_correct [NeZero d] {V : Window d} {a b : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) (hb : IsUniformlyElliptic V.carrier b)
    {u : H1Function V.carrier} {g : Vec d → Vec d} (h : IsAdmissiblePair V a u g)
    {F : HilbertVectorL2 V.carrier}
    (hF : F =ᵐ[volume.restrict V.carrier]
      fun x ↦ HilbertVec.ofVec (matVecMul (b x - a x) (u.grad x)))
    {z : ZeroTraceSobolev V.carrier}
    (hz : IsWeakSolution V.carrier b 0 (hilbertVectorL2ToVectorL2 F) z)
    {ψ : H10Function V.carrier} (hψ : ψ.toH1Function.gradToHilbertVectorL2 =
      ZeroTraceSobolev.gradient z) :
    IsAdmissiblePair V b (u + ψ.toH1Function) g := by
  refine ⟨h.1, fun φ ↦ ?_⟩
  set Gu := u.grad
  set Gψ := ψ.toH1Function.grad with hGψ
  set Gφ := φ.toH1Function.grad
  have hu : MemVectorL2 V.carrier Gu := u.grad_memVectorL2
  have hψ2 : MemVectorL2 V.carrier Gψ := ψ.toH1Function.grad_memVectorL2
  have hφ : MemVectorL2 V.carrier Gφ := φ.toH1Function.grad_memVectorL2
  have hsum : (∫ x in V.carrier, vecDot (matVecMul (b x) ((u + ψ.toH1Function).grad x)) (Gφ x)) =
      (∫ x in V.carrier, vecDot (matVecMul (a x) (Gu x)) (Gφ x)) +
        (∫ x in V.carrier, vecDot (matVecMul (b x - a x) (Gu x)) (Gφ x)) +
          ∫ x in V.carrier, vecDot (matVecMul (b x) (Gψ x)) (Gφ x) := by
    have i1 := wtIntegrable_dot (wtMemVectorL2_mul ha.1 hu) hφ
    have i2 : Integrable (fun x ↦ vecDot (matVecMul (b x - a x) (Gu x)) (Gφ x))
        (volume.restrict V.carrier) :=
      wtIntegrable_dot (wtMemVectorL2_mul (a := fun x ↦ b x - a x)
        (fun i j ↦ (hb.1 i j).sub (ha.1 i j)) hu) hφ
    have i3 := wtIntegrable_dot (wtMemVectorL2_mul hb.1 hψ2) hφ
    have i12 := i1.add i2
    simp only [Pi.add_def] at i12
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change vecDot (matVecMul (b x) (Gu x + Gψ x)) (Gφ x) = _
    simp only [matVecMul, vecDot, Pi.add_apply, Matrix.sub_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_mul, ← add_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg (· * _) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hzφ := hz (ZeroTraceSobolev.ofH10Function φ)
  rw [ZeroTraceSobolev.gradient_ofH10Function] at hzφ
  have hae : ∀ᵐ x ∂volume.restrict V.carrier,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x = Gψ x ∧
      hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2 x = Gφ x ∧
      hilbertVectorL2ToVectorL2 F x = matVecMul (b x - a x) (Gu x) := by
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z),
      coeFn_hilbertVectorL2ToVectorL2 φ.toH1Function.gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 F, ψ.toH1Function.coeFn_gradToHilbertVectorL2,
      φ.toH1Function.coeFn_gradToHilbertVectorL2, hF] with x h1 h2 h3 h4 h5 h6
    rw [hψ] at h4
    rw [h1, h2, h3, h4, h5, h6, hGψ]
    exact ⟨rfl, rfl, rfl⟩
  have e3 : (∫ x in V.carrier, vecDot (matVecMul (b x) (Gψ x)) (Gφ x)) =
      -∫ x in V.carrier, vecDot (matVecMul (b x - a x) (Gu x)) (Gφ x) := by
    refine Eq.trans (integral_congr_ae ?_) (hzφ.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hae] with x hx
      rw [zero_add, hx.1, hx.2.1]
    · filter_upwards [hae] with x hx
      rw [hx.2.1, hx.2.2]
  rw [hsum, e3, add_neg_cancel_right]
  exact h.2 φ

private theorem wtLSC_maximal [NeZero d] {ν : ℝ} (hν : 0 < ν) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ}
    (e' : Vec d) {p : ℝ} {V : Window d} (hn : n + 2 ≤ V.scale) (hp : 0 ≤ p)
    [CompactSpace (closure V.carrier)] :
    LowerSemicontinuous fun b : SkewField ν (closure V.carrier) ↦
      maximalObservable σbar Cδ n e' p V (skewExt b) := by
  have hU := isDomain_window V
  have hconv : IsOpenBoundedConvexDomain V.carrier :=
    isOpenBoundedConvexDomain_rotCube V.rot.2 V.centre V.scale
  have : IsFiniteMeasure (volume.restrict V.carrier) :=
    isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have ha : ∀ b : SkewField ν (closure V.carrier), IsUniformlyElliptic V.carrier (skewExt b) :=
    fun b ↦ isUniformlyElliptic_skewExt hν isClosed_closure.measurableSet b hU.2.1
  have hell : ∀ b : SkewField ν (closure V.carrier), ∀ᵐ x ∂volume.restrict V.carrier,
      ∀ ζ : Vec d, ν * vecNormSq ζ ≤ vecDot ζ (matVecMul (skewExt b x) ζ) := fun b ↦
    ae_of_all _ fun x ζ ↦ (vecDot_matVecMul_of_add_swap (skewExt_add_swap b x) ζ).ge
  intro b₀ c hc
  simp only [maximalObservable, lt_iSup_iff] at hc
  obtain ⟨u, g, hu, hN, hc⟩ := hc
  -- shrink the pair so that `𝒩 < 1`
  obtain ⟨t, ⟨ht0, ht1⟩, htc⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      c < ENNReal.ofReal (t ^ p * windowCellMoment n e' p V u.grad) := by
    have hcont : Continuous fun t : ℝ ↦
        ENNReal.ofReal (t ^ p * windowCellMoment n e' p V u.grad) :=
      ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp).mul continuous_const)
    have h1 : c < ENNReal.ofReal ((1 : ℝ) ^ p * windowCellMoment n e' p V u.grad) := by
      rwa [Real.one_rpow, one_mul]
    have h := ((hcont.tendsto 1).eventually (lt_mem_nhds h1)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    exact ((eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one)).and h).exists
  set v := t • u with hvdef
  set gt : Vec d → Vec d := fun y ↦ t • g y
  have hv : IsAdmissiblePair V (skewExt b₀) v gt := hu.smul t
  have hvN : normalizedSize σbar Cδ V.scale V.carrier v.toFun gt ≤ ENNReal.ofReal t := by
    change normalizedSize σbar Cδ V.scale V.carrier (fun y ↦ t * u.toFun y) gt ≤ _
    rw [normalizedSize_smul σbar Cδ V.scale V.carrier ht0]
    exact (mul_le_mul_right hN _).trans_eq (mul_one _)
  have hvc : c < ENNReal.ofReal (windowCellMoment n e' p V v.grad) := by
    change c < ENNReal.ofReal (windowCellMoment n e' p V fun y ↦ t • u.grad y)
    rwa [windowCellMoment_smul n e' ht0.le hn]
  -- the size and the moment as continuous functions of the correction
  set K : ℝ≥0∞ := ENNReal.ofReal Cδ * sizeDelta σbar V.scale V.carrier gt
  set vol := (volume V.carrier).toReal
  let one : ScalarL2 V.carrier := Lp.const 2 _ (1 : ℝ)
  let osc : ScalarL2 V.carrier → ℝ := fun f ↦ (3 : ℝ) ^ (-V.scale) *
    Real.sqrt (vol⁻¹ * ‖f - Lp.constL 2 (volume.restrict V.carrier) ℝ (vol⁻¹ * ⟪one, f⟫)‖ ^ 2)
  have hosc : ∀ (f : ScalarL2 V.carrier) (φ : Vec d → ℝ), f =ᵐ[volume.restrict V.carrier] φ →
      cubeOscillation V.carrier V.scale φ = osc f := by
    intro f φ hf
    have hav : volumeAverage V.carrier φ = vol⁻¹ * ⟪one, f⟫ := by
      refine congrArg (vol⁻¹ * ·) ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf, Lp.coeFn_const (p := 2) (volume.restrict V.carrier) (1 : ℝ)] with x h1 h2
      change φ x = ⟪one x, f x⟫
      rw [show one x = 1 from h2, h1]
      exact (mul_one _).symm
    refine congrArg (fun r ↦ (3 : ℝ) ^ (-V.scale) * Real.sqrt (vol⁻¹ * r)) ?_
    rw [← hav, ← integral_sq_scalarL2]
    refine integral_congr_ae ?_
    set m := volumeAverage V.carrier φ
    filter_upwards [hf, Lp.coeFn_sub f (Lp.const 2 (volume.restrict V.carrier) m),
      Lp.coeFn_const (p := 2) (volume.restrict V.carrier) m] with x h1 h2 h3
    change (φ x - m) ^ 2 = (f - Lp.const 2 (volume.restrict V.carrier) m) x ^ 2
    rw [h2, Pi.sub_apply, h3, h1]
    rfl
  have hosccont : Continuous osc := by
    refine continuous_const.mul (continuous_const.mul ((continuous_id.sub ?_).norm.pow 2)).sqrt
    exact (Lp.constL 2 (volume.restrict V.carrier) ℝ).continuous.comp
      (continuous_const.mul (continuous_const.inner continuous_id))
  let U₀ := v.toScalarL2
  let G₀ := v.gradToHilbertVectorL2
  let O : Set (ScalarL2 V.carrier × HilbertVectorL2 V.carrier) :=
    {q | ENNReal.ofReal (osc (U₀ + q.1)) + K < 1 ∧
      c < ENNReal.ofReal (windowCellMoment n e' p V fun y ↦ ((G₀ + q.2) y).toVec)}
  have hO : IsOpen O := by
    refine IsOpen.and (isOpen_lt ?_ continuous_const) (isOpen_lt continuous_const ?_)
    · exact (ENNReal.continuous_ofReal.comp
        (hosccont.comp (continuous_const.add continuous_fst))).add continuous_const
    · exact ENNReal.continuous_ofReal.comp ((continuous_windowCellMoment hn e' hp).comp
        (continuous_const.add continuous_snd))
  have h0 : (0 : ScalarL2 V.carrier × HilbertVectorL2 V.carrier) ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_zero, add_zero, ← hosc U₀ v.toFun v.coeFn_toScalarL2]
      exact hvN.trans_lt (ENNReal.ofReal_lt_one.2 ht1)
    · rw [Prod.snd_zero, add_zero]
      refine hvc.trans_eq (congrArg _ (windowCellMoment_congr_ae hn e' p ?_))
      filter_upwards [v.coeFn_gradToHilbertVectorL2] with x hx
      rw [show G₀ x = _ from hx]
      rfl
  -- the correction tends to zero
  have hmem : ∀ b : SkewField ν (closure V.carrier),
      MemVectorL2 V.carrier fun x ↦ matVecMul (skewExt b x - skewExt b₀ x) (v.grad x) := fun b ↦
    wtMemVectorL2_mul (a := fun x ↦ skewExt b x - skewExt b₀ x)
      (fun i j ↦ ((ha b).1 i j).sub ((ha b₀).1 i j)) v.grad_memVectorL2
  let F := fun b ↦ toHilbertVectorL2OfVecField (hmem b)
  let z := fun b ↦ solutionZeroTrace V.carrier hU (skewExt b) (ha b) 0
    (hilbertVectorL2ToVectorL2 (F b))
  have hz : ∀ b, IsWeakSolution V.carrier (skewExt b) 0 (hilbertVectorL2ToVectorL2 (F b)) (z b) :=
    fun b ↦ (eq_solution_iff V.carrier hU _ (ha b) 0 _ _).1 rfl
  have hF : ∀ b, F b =ᵐ[volume.restrict V.carrier]
      fun x ↦ HilbertVec.ofVec (matVecMul (skewExt b x - skewExt b₀ x) (v.grad x)) := fun b ↦
    coeFn_toHilbertVectorL2OfVecField (hmem b)
  have hFb : ∀ b, ‖F b‖ ≤ d * (d * dist b b₀) * ‖G₀‖ := fun b ↦ by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hF b, v.coeFn_gradToHilbertVectorL2] with x h1 h2
    rw [h1, show G₀ x = _ from h2]
    exact wtNorm_mulVec_le dist_nonneg (fun i j ↦ abs_skewExt_sub_le b b₀ x i j) _
  have hgrad : Tendsto (fun b ↦ ZeroTraceSobolev.gradient (z b)) (𝓝 b₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun b ↦ d * (d * dist b b₀) * ‖G₀‖ / ν) (fun b ↦ ?_) ?_
    · exact (norm_gradient_le_of_weakSolution (ha b) hν (hell b) (hz b)).trans
        (div_le_div_of_nonneg_right (hFb b) hν.le)
    · have hdist : Tendsto (fun b ↦ dist b b₀) (𝓝 b₀) (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 tendsto_id
      simpa only [mul_zero, zero_mul, zero_div] using
        (((hdist.const_mul (d : ℝ)).const_mul (d : ℝ)).mul_const ‖G₀‖).div_const ν
  obtain ⟨C, -, hC⟩ := Model.exists_poincare_zeroTraceSobolev hU.1 hU.2.1
  have hscal : Tendsto (fun b ↦ ZeroTraceSobolev.toL2 (z b)) (𝓝 b₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun b ↦ hC (z b)) ?_
    simpa only [norm_zero, mul_zero] using hgrad.norm.const_mul C
  filter_upwards [(hscal.prodMk_nhds hgrad).eventually (hO.mem_nhds h0)] with b hb
  obtain ⟨ψ, hψ1, hψ2⟩ := ZeroTraceSobolev.exists_h10Function hconv (z b)
  have hadm := wtAdmissible_correct (ha b₀) (ha b) hv (hF b) (hz b) hψ2
  set w := v + ψ.toH1Function
  have hwf : (U₀ + ZeroTraceSobolev.toL2 (z b) : ScalarL2 V.carrier)
      =ᵐ[volume.restrict V.carrier] w.toFun := by
    rw [← hψ1]
    filter_upwards [Lp.coeFn_add U₀ ψ.toH1Function.toScalarL2, v.coeFn_toScalarL2,
      ψ.toH1Function.coeFn_toScalarL2] with x h1 h2 h3
    rw [h1, Pi.add_apply, show U₀ x = _ from h2, h3]
    rfl
  have hwg : (fun y ↦ ((G₀ + ZeroTraceSobolev.gradient (z b) : HilbertVectorL2 V.carrier) y).toVec)
      =ᵐ[volume.restrict V.carrier] w.grad := by
    rw [← hψ2]
    filter_upwards [Lp.coeFn_add G₀ ψ.toH1Function.gradToHilbertVectorL2,
      v.coeFn_gradToHilbertVectorL2, ψ.toH1Function.coeFn_gradToHilbertVectorL2] with x h1 h2 h3
    rw [h1, Pi.add_apply, show G₀ x = _ from h2, h3]
    rfl
  refine hb.2.trans_le ?_
  rw [windowCellMoment_congr_ae hn e' p hwg]
  refine le_maximalObservable n e' p hadm ?_
  rw [normalizedSize, hosc _ _ hwf]
  exact hb.1.le

/-- `S*_V` is measurable. -/
theorem measurable_maximalObservable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ}
    (hν : 0 < ν) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ} {V : Window d}
    (hn : n + 2 ≤ V.scale) (hp : 0 ≤ p) {A : Ω → CoeffField d}
    (hAc : ∀ ω i j, Continuous fun x ↦ A ω x i j)
    (hAs : ∀ ω x i j, A ω x i j + A ω x j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ x ∈ closure V.carrier, ∀ i j, Measurable fun ω ↦ A ω x i j) :
    Measurable fun ω ↦ maximalObservable σbar Cδ n e' p V (A ω) :=
  measurable_of_lowerSemicontinuous_skew (isDomain_window V).2.1 hAc hAs hAm _
    (fun _ _ hab ↦ wtMaximal_congr σbar Cδ n e' p V hab) (wtLSC_maximal hν σbar Cδ e' hn hp)

/-- `S^♭_w` is measurable. -/
theorem measurable_flatObservable [NeZero d] {mΩ : MeasurableSpace (ℤ → ShellField d)} {ν : ℝ}
    (hν : 0 < ν) (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ} (e' : Vec d) {p : ℝ} {top : ℤ} {w : Window d}
    (hn : n + 2 ≤ w.scale) (hp : 0 ≤ p)
    (hm : ∀ l ∈ Finset.Icc w.scale top, ∀ x ∈ closure w.carrier, ∀ i j,
      Measurable fun ω ↦ coeffField ν l ω x i j) :
    Measurable fun ω ↦ flatObservable σbar Cδ ν n e' p top w ω := by
  simp only [flatObservable, Finset.sup_eq_iSup]
  exact .iSup fun l ↦ .iSup fun hl ↦ measurable_maximalObservable hν σbar Cδ e' hn hp
    (fun ω ↦ (continuous_coeffField ν l ω).matrix_elem)
    (fun ω ↦ coeffField_add_swap ν l ω) (hm l hl)

end AnomalousScaling.Weighted
