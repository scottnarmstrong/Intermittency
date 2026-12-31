module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Common.Law.NullSets
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Increments of separable Gaussian noise

The covariance in (e.sep.noise) gives a Brownian motion at each point when
`k₀ 0 = 1`. Its minimum in the time coordinates gives independence of disjoint
time intervals for the whole field (sections/08-pf-separable.tex:1).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem sep_memLp (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    MemLp (fun ω => X t ω x i j) 2 P := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  exact (((g.hasGaussianLaw_eval (t, x)).eval i).eval j).memLp_two

/-- At each spatial point the noise starts at zero almost surely. -/
theorem IsSepNoise.zero_apply (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P, X 0 ω x = 0 := by
  have hz (i j : Fin d) : ∀ᵐ ω ∂P, X 0 ω x i j = 0 := by
    have hl := sep_memLp hX 0 x i j
    have hint : Integrable (fun ω => X 0 ω x i j * X 0 ω x i j) P := hl.integrable_mul hl
    have h := hX.cov 0 0 x x i j i j
    simp only [min_self, kernelK, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero] at h
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hint).1 h]
      with ω hω
    exact (mul_eq_zero.mp hω).elim id id
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hz i)] with ω hω
  ext i j
  exact hω i j

private theorem sep_covariance (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (s t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    cov[fun ω => X s ω x i j, fun ω => X t ω y k l; P] =
      isoTensor d σS2 σΩ2 i j k l * kernelK k₀ (min s t) x y := by
  have := hX.gaussian.isProbabilityMeasure
  rw [covariance_eq_sub (sep_memLp hX s x i j) (sep_memLp hX t y k l),
    hX.centred, zero_mul, sub_zero]
  exact hX.cov s t x y i j k l

private theorem sep_covariance_increments (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (a b s t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    cov[fun ω => X b ω x i j - X a ω x i j, fun ω => X t ω y k l - X s ω y k l; P] =
      isoTensor d σS2 σΩ2 i j k l *
        (kernelK k₀ (min b t) x y - kernelK k₀ (min b s) x y -
          kernelK k₀ (min a t) x y + kernelK k₀ (min a s) x y) := by
  have := hX.gaussian.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub (sep_memLp hX b x i j) (sep_memLp hX a x i j)
    (sep_memLp hX t y k l) (sep_memLp hX s y k l)]
  simp only [sep_covariance hX, mul_add, mul_sub]

/-- The cross moment of two spatial increments over the same time interval is the tensor
times the increment of the integrated kernel. -/
theorem IsSepNoise.integral_increment_mul (hX : IsSepNoise P X σS2 σΩ2 k₀)
    {s t : ℝ≥0} (hst : s ≤ t) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    ∫ ω, (X t ω x - X s ω x) i j * (X t ω y - X s ω y) k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * (kernelK k₀ t x y - kernelK k₀ s x y) := by
  have := hX.gaussian.isProbabilityMeasure
  have hl := sep_memLp hX t x i j
  have hs := sep_memLp hX s x i j
  have hc : ∫ ω, X t ω x i j - X s ω x i j ∂P = 0 := by
    rw [integral_sub (hl.integrable (by norm_num)) (hs.integrable (by norm_num)),
      hX.centred, hX.centred, sub_zero]
  have h := sep_covariance_increments hX s t s t x y i j k l
  have hL : MemLp (fun ω => X t ω x i j - X s ω x i j) 2 P := hl.sub hs
  have hR : MemLp (fun ω => X t ω y k l - X s ω y k l) 2 P :=
    (sep_memLp hX t y k l).sub (sep_memLp hX s y k l)
  rw [covariance_eq_sub hL hR, hc, zero_mul, sub_zero, min_self, min_eq_right hst, min_eq_left hst, min_self,
    sub_add_cancel] at h
  exact h

private theorem sep_gaussian_increments (hX : IsSepNoise P X σS2 σΩ2 k₀)
    {I : Type*} (a b : I → ℝ≥0) (x : I → EuclideanSpace ℝ (Fin d)) (i j : I → Fin d) :
    IsGaussianProcess (fun p ω => X (b p) ω (x p) (i p) (j p) - X (a p) ω (x p) (i p) (j p)) P := by
  classical
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  refine g.of_isGaussianProcess fun p => ?_
  let J : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := {(b p, x p), (a p, x p)}
  let E : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (j p)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) (i p))
  exact ⟨J, E.comp (ContinuousLinearMap.proj ⟨(b p, x p), by simp [J]⟩ -
    ContinuousLinearMap.proj ⟨(a p, x p), by simp [J]⟩), fun ω => rfl⟩

/-- The spatial field has independent increments over disjoint time intervals. -/
theorem IsSepNoise.hasIndepIncrements (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    HasIndepIncrements X P := by
  intro n u hu
  let S := EuclideanSpace ℝ (Fin d) × Fin d × Fin d
  let V (a : Fin n) (p : S) (ω : Ω) :=
    X (u a.succ) ω p.1 p.2.1 p.2.2 - X (u a.castSucc) ω p.1 p.2.1 p.2.2
  have hV : IsGaussianProcess (fun p : (a : Fin n) × S => V p.1 p.2) P :=
    sep_gaussian_increments hX (fun p : (a : Fin n) × S => u p.1.castSucc) (fun p => u p.1.succ)
      (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2)
  have hc (a b : Fin n) (hab : a < b) (p q : S) : cov[V a p, V b q; P] = 0 := by
    have h : u a.succ ≤ u b.castSucc := hu (by exact_mod_cast (show a.val + 1 ≤ b.val from hab))
    have ha : u a.castSucc ≤ u a.succ := hu (Fin.castSucc_le_succ a)
    have hb : u b.castSucc ≤ u b.succ := hu (Fin.castSucc_le_succ b)
    dsimp only [V]
    rw [sep_covariance_increments hX, min_eq_left (h.trans hb), min_eq_left h,
      min_eq_left (ha.trans (h.trans hb)), min_eq_left (ha.trans h)]
    simp only [sub_self, zero_sub, neg_add_cancel, mul_zero]
  have hind := hV.iIndepFun_of_covariance_eq_zero
    (fun a p => ((sep_memLp hX (u a.succ) p.1 p.2.1 p.2.2).sub
      (sep_memLp hX (u a.castSucc) p.1 p.2.1 p.2.2)).aemeasurable)
    (fun a b hab p q => (lt_or_gt_of_ne hab).elim (fun h => hc a b h p q)
      (fun h => (covariance_comm _ _).trans (hc b a h q p)))
  exact hind.comp (fun _ f x => Matrix.of fun i j => f (x, i, j))
    (fun _ => Measurable.of_eval fun x => Measurable.of_eval fun i =>
      Measurable.of_eval fun j => measurable_pi_apply (x, i, j))

/-- The joint future increments at all spatial points are independent of the null-augmented
past of the entire field. In particular this applies to any finite collection of points. -/
theorem IsSepNoise.indep_increments_past (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) :
    Indep (⨆ s, MeasurableSpace.comap (fun ω x => X (t + s) ω x - X t ω x) inferInstance)
      (augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) t) P := by
  let I := ℝ≥0 × EuclideanSpace ℝ (Fin d) × Fin d × Fin d
  let J := Set.Iic t × EuclideanSpace ℝ (Fin d) × Fin d × Fin d
  let U (p : I) (ω : Ω) := X (t + p.1) ω p.2.1 p.2.2.1 p.2.2.2 - X t ω p.2.1 p.2.2.1 p.2.2.2
  let V (p : J) (ω : Ω) := X p.1 ω p.2.1 p.2.2.1 p.2.2.2
  have hg : IsGaussianProcess (Sum.elim U V) P := by
    have g := sep_gaussian_increments hX
      (Sum.elim (fun _ : I => t) (fun _ : J => 0))
      (Sum.elim (fun p : I => t + p.1) (fun p : J => (p.1 : ℝ≥0)))
      (Sum.elim (fun p : I => p.2.1) (fun p : J => p.2.1))
      (Sum.elim (fun p : I => p.2.2.1) (fun p : J => p.2.2.1))
      (Sum.elim (fun p : I => p.2.2.2) (fun p : J => p.2.2.2))
    refine g.congr fun p => ?_
    cases p with
    | inl p => exact .rfl
    | inr p =>
      filter_upwards [hX.zero_apply p.2.1] with ω hω
      simp only [Sum.elim_inr, V, hω, Matrix.zero_apply, sub_zero]
  have := hX.gaussian.isProbabilityMeasure
  have hind := hg.indepFun_of_covariance_eq_zero
    (fun p => ((sep_memLp hX (t + p.1) p.2.1 p.2.2.1 p.2.2.2).sub
      (sep_memLp hX t p.2.1 p.2.2.1 p.2.2.2)).aemeasurable)
    (fun p => (sep_memLp hX p.1 p.2.1 p.2.2.1 p.2.2.2).aemeasurable) (fun p q => by
      have hq : (q.1 : ℝ≥0) ≤ t := q.1.2
      have ht : t ≤ t + p.1 := le_self_add
      dsimp only [U, V]
      rw [covariance_fun_sub_left (sep_memLp hX (t + p.1) _ _ _)
        (sep_memLp hX t _ _ _) (sep_memLp hX q.1 _ _ _),
        sep_covariance hX, sep_covariance hX, min_eq_right (hq.trans ht),
        min_eq_right hq, sub_self])
  have hind' : IndepFun (fun ω (s : ℝ≥0) x => X (t + s) ω x - X t ω x)
      (fun ω (u : Set.Iic t) x => X u ω x) P :=
    hind.comp (φ := fun f s x => Matrix.of fun i j => f (s, x, i, j))
      (ψ := fun f u x => Matrix.of fun i j => f (u, x, i, j))
      (Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
        Measurable.of_eval fun _ => measurable_pi_apply _)
      (Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
        Measurable.of_eval fun _ => measurable_pi_apply _)
  rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi,
    iSup_subtype'' (Set.Iic t) (fun u => MeasurableSpace.comap (X u) inferInstance)] at hind'
  exact Indep.sup_nullSets hind'

/-- For a normalized kernel the noise at one spatial point is Brownian motion on `sl(d)`. -/
theorem IsSepNoise.isSlBrownian_apply (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀1 : k₀ 0 = 1)
    (x : EuclideanSpace ℝ (Fin d)) : IsSlBrownian P (fun t ω => X t ω x) σS2 σΩ2 := by
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  let ev : (EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) →+
      Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨fun t => hX.measurable t x, fun ω => hX.continuous ω x, hX.zero_apply x,
    fun t ω => hX.traceless t ω x, hg.comp_right (fun t => (t, x)),
    hX.hasIndepIncrements.map' (f := ev) (measurable_pi_apply x), ?_⟩
  intro t
  refine ⟨fun i j => ⟨sep_memLp hX t x i j, hX.centred t x i j⟩, ?_⟩
  funext i j k l
  change (∫ ω, X t ω x i j * X t ω x k l ∂P) = _
  rw [hX.cov, min_self]
  simp only [kernelK, sub_self, smul_zero, hk₀1, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, mul_comm]

end MatrixChaos
