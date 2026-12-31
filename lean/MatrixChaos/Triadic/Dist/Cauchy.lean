module

public import MatrixChaos.Triadic.Mart.Field
public import MatrixChaos.Frozen.Defs.alphaDisc
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.testSmul
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.sobolevNegNorm
import MatrixChaos.Triadic.Dist.TwoPoint
import MatrixChaos.Triadic.Limit.Decay
import MatrixChaos.Triadic.Limit.Kernel
import MatrixChaos.Common.RandDist.Bessel
import MatrixChaos.Common.Sobolev.Bessel.Bound
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convolution

/-! # The triadic product is Cauchy in mean-square local `H^{-s}`

For `s > α_β^disc / 2`, `E[‖χ (E_m - E_n)‖²_{H^{-s}}] → 0` as `m, n → ∞`, by the two-point Bessel
estimate and dominated convergence of the two-point kernel (Proposition 4.10(i), the argument of
Theorem 4.4(i)). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- Almost surely the localized entries of `E_N` are integrable and square integrable. -/
theorem ae_memLp_test_mul_triadicE [IsProbabilityMeasure P]
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    (hm : mBeta P X β ≠ 0) (N : ℕ)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => χ x * triadicE P X β N ω x i j) ∧
      MemLp (fun x => χ x * triadicE P X β N ω x i j) 2 := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  let S := tsupport χ
  have hS : IsCompact S := χ.hasCompactSupport
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  let F (q : Ω × EuclideanSpace ℝ (Fin d)) := χ q.2 * triadicE P X β N q.1 q.2 i j
  obtain ⟨A, hA⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
  have hχ : MemLp (fun q : Ω × EuclideanSpace ℝ (Fin d) => χ q.2) ∞
      (P.prod (volume.restrict S)) :=
    MemLp.of_bound (χ.contDiff.continuous.measurable.comp measurable_snd).aestronglyMeasurable A
      (.of_forall fun q => hA q.2)
  have hF : MemLp F 2 (P.prod (volume.restrict S)) :=
    hχ.fun_mul (memLp_triadicE_joint hX hXm hm N i j (p := 2) (by norm_num))
  have hind : (Set.univ ×ˢ S).indicator F = F := by
    refine Set.indicator_eq_self.2 fun q hq => ⟨Set.mem_univ _, ?_⟩
    exact subset_tsupport _ (left_ne_zero_of_mul hq)
  have hFv : MemLp F 2 (P.prod volume) := by
    rw [← hind, memLp_indicator_iff_restrict (MeasurableSet.univ.prod hS.measurableSet),
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact hF
  have hFi : Integrable F (P.prod volume) := by
    rw [← hind, integrable_indicator_iff (MeasurableSet.univ.prod hS.measurableSet),
      IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hF.integrable (by norm_num)
  filter_upwards [hFi.prod_right_ae, hFv.integrable_sq.prod_right_ae] with ω h₁ h₂
  exact ⟨h₁, (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).2 h₂⟩

private theorem funPairing_testSmul_sub
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    {g h : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg : ∀ i j, Integrable (fun x => χ x * g x i j))
    (hh : ∀ i j, Integrable (fun x => χ x * h x i j))
    (Φ : Fin d → Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    funPairing (testMatrix (testSmul χ Φ)) (fun x => g x - h x) =
      funPairing (testMatrix (testSmul χ Φ)) g - funPairing (testMatrix (testSmul χ Φ)) h := by
  have hint {u : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      (hu : ∀ i j, Integrable (fun x => χ x * u x i j)) :
      Integrable (fun x => frob (testMatrix Φ x) (χ x • u x)) := by
    simp only [frob_eq_sum_entries, Matrix.smul_apply, smul_eq_mul]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    obtain ⟨A, hA⟩ := (Φ i j).hasCompactSupport.exists_bound_of_continuous
      (Φ i j).contDiff.continuous
    exact (hu i j).bdd_mul (Φ i j).contDiff.continuous.aestronglyMeasurable (.of_forall hA)
  rw [funPairing_testSmul, funPairing_testSmul, funPairing_testSmul]
  unfold funPairing
  rw [← integral_sub (hint hg) (hint hh)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [frob_eq_sum_entries, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, mul_sub]

/-- The weighted two-point integrand of an increment is integrable on `Ω × ℝ^d × ℝ^d`. -/
private theorem integrable_bessel_frob_sub [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) (m n : ℕ) {s : ℝ} (hs : 0 < s)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Integrable (fun q : Ω × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (χ q.2.1 * χ q.2.2 * besselKernel d s (q.2.1 - q.2.2)) *
        frob (triadicE P X β m q.1 q.2.1 - triadicE P X β n q.1 q.2.1)
          (triadicE P X β m q.1 q.2.2 - triadicE P X β n q.1 q.2.2)) (P.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hXs (k : ℕ) : Measurable (X k) := measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right
  let g (ω : Ω) (x : E) := triadicE P X β m ω x - triadicE P X β n ω x
  let W (p : E × E) := χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2)
  have hgm (i j : Fin d) (π : E × E → E) (hπ : Measurable π) :
      Measurable (fun q : Ω × (E × E) => g q.1 (π q.2) i j) := by
    have h (N : ℕ) : Measurable (fun q : Ω × (E × E) => triadicE P X β N q.1 (π q.2) i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((measurable_triadicE hXm N).comp (measurable_fst.prodMk (hπ.comp measurable_snd))))
    exact (h m).sub (h n)
  have hWm : Measurable W :=
    ((χ.contDiff.continuous.measurable.comp measurable_fst).mul
      (χ.contDiff.continuous.measurable.comp measurable_snd)).mul
      ((measurable_besselKernel s).comp (measurable_fst.sub measurable_snd))
  have hW : Integrable W (volume.prod volume) := by
    have hχ : Integrable χ := χ.contDiff.continuous.integrable_of_hasCompactSupport
      χ.hasCompactSupport
    obtain ⟨A, hA⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
    have h : Integrable (fun p : E × E => χ p.1 * besselKernel d s (p.1 - p.2))
        (volume.prod volume) :=
      ((Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hχ
        (integrable_besselKernel hs)).swap).congr (.of_forall fun p => by
          change χ p.1 * besselKernel d s (p.2 - p.1) = _
          rw [← neg_sub, besselKernel_neg])
    refine (h.bdd_mul (c := A) (f := fun p : E × E => χ p.2)
      (χ.contDiff.continuous.comp continuous_snd).aestronglyMeasurable
      (.of_forall fun p => hA p.2)).congr (.of_forall fun p => ?_)
    dsimp only [W]
    ring
  -- uniform second moment of the increment
  let V (x : E) (ω : Ω) := frob (g ω x) (g ω x)
  let M : ℝ := d * (triadicDistKernel P X k₀ β (max m n) 0 -
    triadicDistKernel P X k₀ β (min m n) 0)
  have hV (x : E) : Integrable (V x) P ∧ (∫ ω, V x ω ∂P) = M := by
    constructor
    · simp only [V, g, frob_eq_sum_entries]
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have h (N : ℕ) := memLp_triadicE_section (P := P) hX hm N x i j (p := 2) (by norm_num)
      exact ((h m).sub (h n)).integrable_mul ((h m).sub (h n))
    · rcases le_total n m with h | h
      · dsimp only [V, g, M]
        rw [integral_frob_triadicE_sub hd hX hXs hk hm h, sub_self, max_eq_left h, min_eq_right h]
      · have hneg (ω : Ω) : V x ω = frob (triadicE P X β n ω x - triadicE P X β m ω x)
            (triadicE P X β n ω x - triadicE P X β m ω x) := by
          simp only [V, g, frob_eq_sum_entries, Matrix.sub_apply]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hneg]
        dsimp only [M]
        rw [integral_frob_triadicE_sub hd hX hXs hk hm h, sub_self, max_eq_right h, min_eq_left h]
  have hbound (ω : Ω) (x y : E) : |frob (g ω x) (g ω y)| ≤ (V x ω + V y ω) / 2 := by
    simp only [V, frob_eq_sum_entries, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g ω x i j - g ω y i j),
      sq_nonneg (g ω x i j + g ω y i j)]
  have hFm : Measurable (fun q : Ω × (E × E) => W q.2 * frob (g q.1 q.2.1) (g q.1 q.2.2)) := by
    simp only [frob_eq_sum_entries]
    exact (hWm.comp measurable_snd).mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ =>
        (hgm i j Prod.fst measurable_fst).mul (hgm i j Prod.snd measurable_snd))
  have hsec (p : E × E) : Integrable (fun ω => frob (g ω p.1) (g ω p.2)) P := by
    simp only [g, frob_eq_sum_entries]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have h (N : ℕ) (x : E) := memLp_triadicE_section (P := P) hX hm N x i j (p := 2) (by norm_num)
    exact ((h m p.1).sub (h n p.1)).integrable_mul ((h m p.2).sub (h n p.2))
  change Integrable (fun q : Ω × (E × E) => W q.2 * frob (g q.1 q.2.1) (g q.1 q.2.2))
    (P.prod volume)
  refine (integrable_prod_iff' hFm.aestronglyMeasurable).2
    ⟨.of_forall fun p => (hsec p).const_mul (W p), ?_⟩
  refine Integrable.mono' (g := fun p => ‖W p‖ * M) (hW.norm.mul_const M)
    hFm.aestronglyMeasurable.norm.prod_swap.integral_prod_right' (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (integral_mono (hsec p).norm (((hV p.1).1.add (hV p.2).1).div_const 2)
    fun ω => hbound ω p.1 p.2).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_div, integral_add (hV p.1).1 (hV p.2).1, (hV p.1).2, (hV p.2).2, add_self_div_two]

/-- For `s > α_β^disc / 2` the localized triadic products are Cauchy in `L²(P; H^{-s})`. -/
theorem tendsto_lintegral_sobolevNegNorm_triadicE_sub [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) (hα : alphaDisc P X β < d)
    (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    {s : ℝ} (hsα : alphaDisc P X β / 2 < s) :
    Tendsto (fun p : ℕ × ℕ => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
        funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β p.1 ω) -
          funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β p.2 ω)) ^ 2 ∂P)
      (atTop ×ˢ atTop) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hXs (k : ℕ) : Measurable (X k) := measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right
  have hX0 : Measurable (fun ω => X 0 ω 0) := (hXm 0).of_uncurry_right (y := 0)
  obtain ⟨ha, C, hC, hdec⟩ := abs_triadic_correlation_prod_le hd hX hX0 hk hm
  have hs : 0 < s := by linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa only [E, finrank_euclideanSpace_fin] using (show 0 < d by omega))
  -- an exponent `b` for the Bessel kernel with `α + b < d`
  obtain ⟨b, hb, hbd⟩ : ∃ b, max 0 ((d : ℝ) - 2 * s) < b ∧ b < d - alphaDisc P X β :=
    exists_between (max_lt (by linarith) (by linarith))
  have hb0 : 0 ≤ b := (le_max_left _ _).trans hb.le
  obtain ⟨C', c, hc, hG⟩ := besselKernel_le_of_lt (d := d) hs hb0
    ((le_max_right _ _).trans_lt hb)
  let W (p : E × E) := χ p.1 * χ p.2 * besselKernel d s (p.1 - p.2)
  let T (N : ℕ) (p : E × E) := triadicDistKernel P X k₀ β N (p.1 - p.2)
  let I (N : ℕ) := ∫ p, W p * T N p
  have hWm : Measurable W :=
    ((χ.contDiff.continuous.measurable.comp measurable_fst).mul
      (χ.contDiff.continuous.measurable.comp measurable_snd)).mul
      ((measurable_besselKernel s).comp (measurable_fst.sub measurable_snd))
  have hTm (N : ℕ) : Measurable (T N) := by
    have h : T N = fun p => (d : ℝ)⁻¹ *
        ∫ ω, frob (triadicE P X β N ω p.1) (triadicE P X β N ω p.2) ∂P := by
      funext p
      rw [integral_frob_triadicE_pair hd hX hXs hk hm,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by omega))]
    rw [h]
    refine (StronglyMeasurable.integral_prod_right' (ν := P)
      (f := fun q : (E × E) × Ω => frob (triadicE P X β N q.2 q.1.1) (triadicE P X β N q.2 q.1.2))
      (Measurable.stronglyMeasurable ?_)).measurable.const_mul _
    simp only [frob_eq_sum_entries]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have h (π : E × E → E) (hπ : Measurable π) :
        Measurable (fun q : (E × E) × Ω => triadicE P X β N q.2 (π q.1) i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
        ((measurable_triadicE hXm N).comp (measurable_snd.prodMk (hπ.comp measurable_fst))))
    exact (h Prod.fst measurable_fst).mul (h Prod.snd measurable_snd)
  -- domination by an integrable power singularity
  let S := tsupport χ
  have hS : IsCompact S := χ.hasCompactSupport
  obtain ⟨A, hA⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.contDiff.continuous
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  let D : E × E → ℝ := (S ×ˢ S).indicator fun p =>
    A * A * |C'| * C * (min ‖p.1 - p.2‖ 1) ^ (-(alphaDisc P X β + b))
  have hD : Integrable D := by
    rw [integrable_indicator_iff (hS.measurableSet.prod hS.measurableSet), IntegrableOn,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrable_triadic_power_kernel (d := d) (by omega) (by linarith) hS.measurableSet
      hS.isBounded).const_mul _
  have hdiag : ∀ᵐ p : E × E, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
    exact .of_forall fun x => (volume.ae_ne x).mono fun _ hy => Ne.symm hy
  have hdom (N : ℕ) : ∀ᵐ p : E × E, ‖W p * T N p‖ ≤ D p := by
    filter_upwards [hdiag] with p hp
    by_cases hpS : p ∈ S ×ˢ S
    swap
    · have h0 : W p = 0 := by
        rcases not_and_or.1 (Set.mem_prod.not.1 hpS) with h | h
        · simp only [W, image_eq_zero_of_notMem_tsupport h, zero_mul]
        · simp only [W, image_eq_zero_of_notMem_tsupport h, mul_zero, zero_mul]
      simp only [D, Set.indicator_of_notMem hpS, h0, zero_mul, norm_zero, le_refl]
    have hz : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have hr : 0 < min ‖p.1 - p.2‖ 1 := lt_min (norm_pos_iff.2 hz) one_pos
    have hGp : besselKernel d s (p.1 - p.2) ≤ |C'| * (min ‖p.1 - p.2‖ 1) ^ (-b) := by
      refine (hG _ hz).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C')
        (Real.rpow_nonneg hr.le _)) (Real.exp_pos _).le).trans ?_
      refine mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.le _))
        (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (mul_nonneg hc.le (norm_nonneg _))
    have hTp : |T N p| ≤ C * (min ‖p.1 - p.2‖ 1) ^ (-alphaDisc P X β) := hdec (N + 1) _ hz
    have hWp : |W p| ≤ A * A * (|C'| * (min ‖p.1 - p.2‖ 1) ^ (-b)) := by
      simp only [W, abs_mul, abs_of_nonneg (besselKernel_nonneg s _)]
      exact mul_le_mul (mul_le_mul (hA p.1) (hA p.2) (abs_nonneg _) hA0) hGp
        (besselKernel_nonneg s _) (mul_nonneg hA0 hA0)
    simp only [D, Set.indicator_of_mem hpS, Real.norm_eq_abs, abs_mul (W p)]
    refine (mul_le_mul hWp hTp (abs_nonneg _) ((abs_nonneg _).trans hWp)).trans_eq ?_
    rw [neg_add, Real.rpow_add hr]
    ring
  have hint (N : ℕ) : Integrable (fun p => W p * T N p) :=
    hD.mono' (hWm.mul (hTm N)).aestronglyMeasurable (hdom N)
  -- dominated convergence of the kernel integrals
  have hlim : ∃ L, Tendsto I atTop (𝓝 L) := by
    have hex : ∀ᵐ p : E × E, ∃ l, Tendsto (fun N => W p * T N p) atTop (𝓝 l) := by
      filter_upwards [hdiag] with p hp
      obtain ⟨l, hl⟩ := exists_tendsto_triadicDistKernel hd hX hX0 hk hm (sub_ne_zero.2 hp)
      exact ⟨_, hl.const_mul (W p)⟩
    obtain ⟨f, _, hf⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
      (fun N => (hint N).aestronglyMeasurable) hex
    exact ⟨_, tendsto_integral_of_dominated_convergence D
      (fun N => (hint N).aestronglyMeasurable) hD hdom hf⟩
  -- the Bessel estimate for an increment
  have hle (m n : ℕ) (hnm : n ≤ m) :
      (∫⁻ ω, sobolevNegNorm s (fun Φ =>
        funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β m ω) -
          funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β n ω)) ^ 2 ∂P) ≤
        ENNReal.ofReal (d * (I m - I n)) := by
    have h₁ := ae_memLp_test_mul_triadicE (P := P) hX hXm hm m χ
    have h₂ := ae_memLp_test_mul_triadicE (P := P) hX hXm hm n χ
    let g (ω : Ω) (x : E) := triadicE P X β m ω x - triadicE P X β n ω x
    have hg : ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => χ x * g ω x i j) ∧
        MemLp (fun x => χ x * g ω x i j) 2 := by
      filter_upwards [h₁, h₂] with ω hm' hn' i j
      simp only [g, Matrix.sub_apply, mul_sub]
      exact ⟨(hm' i j).1.sub (hn' i j).1, (hm' i j).2.sub (hn' i j).2⟩
    refine (lintegral_congr_ae ?_).trans_le ((lintegral_sobolevNegNorm_sq_le_bessel hs χ hg
      (integrable_bessel_frob_sub hd hX hXm hk hm m n hs χ)).trans_eq ?_)
    · filter_upwards [h₁, h₂] with ω hm' hn'
      congr 2
      funext Φ
      exact (funPairing_testSmul_sub χ (fun i j => (hm' i j).1) (fun i j => (hn' i j).1) Φ).symm
    · congr 1
      rw [← integral_sub (hint m) (hint n), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only [g, W, T]
      rw [integral_frob_triadicE_sub hd hX hXs hk hm hnm]
      ring
  obtain ⟨L, hL⟩ := hlim
  have hdiff : Tendsto (fun p : ℕ × ℕ => ENNReal.ofReal (d * |I p.1 - I p.2|))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have h := (((hL.comp tendsto_fst).sub (hL.comp tendsto_snd)).abs.const_mul (d : ℝ))
    rw [sub_self, abs_zero, mul_zero] at h
    simpa only [ENNReal.ofReal_zero, Function.comp_apply] using ENNReal.tendsto_ofReal h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun _ => zero_le) fun p => ?_
  rcases le_total p.2 p.1 with h | h
  · exact (hle _ _ h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)))
  · have hsymm (ω : Ω) : sobolevNegNorm s (fun Φ =>
          funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β p.1 ω) -
            funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β p.2 ω)) =
        sobolevNegNorm s (fun Φ =>
          funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β p.2 ω) -
            funPairing (testMatrix (testSmul χ Φ)) (triadicE P X β p.1 ω)) := by
      simp only [sobolevNegNorm, enorm_sub_rev]
    simp only [hsymm]
    refine (hle _ _ h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    rw [abs_sub_comm]
    exact le_abs_self _

end MatrixChaos.Triadic
