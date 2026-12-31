module

public import MatrixChaos.Triadic.Mart.Mass
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.alphaDisc
import MatrixChaos.Triadic.Mart.TwoPoint
import MatrixChaos.Triadic.Limit.Decay
import MatrixChaos.Triadic.Limit.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Uniform second moments for spatial integrals of the triadic product -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos.Triadic

private theorem integral_sq_spatial_fubini {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [IsFiniteMeasure P] [IsFiniteMeasure μ]
    {u : Ω × E → ℝ} (hu : MemLp u 2 (P.prod μ)) :
    Integrable (fun p : E × E => ∫ ω, u (ω, p.1) * u (ω, p.2) ∂P) (μ.prod μ) ∧
      (∫ ω, (∫ x, u (ω, x) ∂μ) ^ 2 ∂P) =
        ∫ p : E × E, ∫ ω, u (ω, p.1) * u (ω, p.2) ∂P ∂μ.prod μ := by
  let ν := P.prod (μ.prod μ)
  let c := μ Set.univ
  have hp : MeasurePreserving (fun p : (Ω × E) × E => p.1) ((P.prod μ).prod μ) (c • P.prod μ) :=
    ⟨measurable_fst, Measure.map_fst_prod⟩
  have h₁ : MemLp (fun p : Ω × E × E => u (p.1, p.2.1)) 2 ν :=
    (hu.smul_measure (measure_ne_top μ _)).comp_measurePreserving
      (hp.comp (measurePreserving_prodAssoc P μ μ).symm)
  have hs : MeasurePreserving (Prod.map id Prod.swap) ν ν :=
    (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have h₂ : MemLp (fun p : Ω × E × E => u (p.1, p.2.2)) 2 ν :=
    h₁.comp_measurePreserving hs
  let H (p : Ω × E × E) := u (p.1, p.2.1) * u (p.1, p.2.2)
  have hH : Integrable H ν := h₁.integrable_mul h₂
  refine ⟨hH.integral_prod_right, ?_⟩
  calc
    _ = ∫ ω, (∫ p : E × E, H (ω, p) ∂μ.prod μ) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [pow_two]
      exact (integral_prod_mul (fun x => u (ω, x)) (fun x => u (ω, x))).symm
    _ = ∫ p, H p ∂ν := (integral_prod H hH).symm
    _ = _ := integral_prod_symm H hH

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- In the mean-square phase the spatial masses have uniformly bounded entrywise second moments. -/
theorem exists_triadicM_sq_bound [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (Function.uncurry (X k)))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) (hα : alphaDisc P X β < d)
    (hfm : Measurable f) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hfs : Bornology.IsBounded (Function.support f)) :
    ∃ B, ∀ n i j, MemLp (fun ω => triadicM P X β n f ω i j) 2 P ∧
      (∫ ω, (triadicM P X β n f ω i j) ^ 2 ∂P) ≤ B := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict (Function.support f)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hfs.measure_lt_top.ne
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa only [E, finrank_euclideanSpace_fin] using (show 0 < d by omega))
  have hSm : MeasurableSet (Function.support f) := measurableSet_support hfm
  have hdiag : ∀ᵐ p : E × E ∂μ.prod μ, p.1 ≠ p.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 ?_
    exact .of_forall fun x => (μ.ae_ne x).mono fun _ hy => Ne.symm hy
  let hXmeas (k : ℕ) : Measurable (X k) := measurable_pi_iff.2 fun _ => (hXm k).of_uncurry_right
  obtain ⟨_, C, _, hdec⟩ :=
    abs_triadic_correlation_prod_le hd hX ((hXm 0).of_uncurry_right (y := 0)) hk hm
  obtain ⟨A, hA⟩ := hfb
  have hAn : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  let K (p : E × E) := (min ‖p.1 - p.2‖ 1) ^ (-alphaDisc P X β)
  have hK : Integrable K (μ.prod μ) := integrable_triadic_power_kernel (by omega) hα hSm hfs
  refine ⟨∫ p, (A ^ 2 * C) * K p ∂μ.prod μ, fun n i j => ⟨memLp_triadicM hX hXm hm hfm ⟨A, hA⟩ hfs n i j, ?_⟩⟩
  let u (l : Fin d) (p : Ω × E) := f p.2 * triadicE P X β n p.1 p.2 i l
  have hu (l : Fin d) : MemLp (u l) 2 (P.prod μ) := by
    have hfLp : MemLp (fun p : Ω × E => f p.2) ∞ (P.prod μ) :=
      MemLp.of_bound (hfm.comp measurable_snd).aestronglyMeasurable A
        (.of_forall fun p => by simpa only [Real.norm_eq_abs] using hA p.2)
    exact hfLp.fun_mul (memLp_triadicE_joint hX hXm hm n i l (p := 2) (by norm_num))
  let s (l : Fin d) (p : E × E) := ∫ ω, u l (ω, p.1) * u l (ω, p.2) ∂P
  have hint (l : Fin d) : Integrable (s l) (μ.prod μ) := (integral_sq_spatial_fubini (hu l)).1
  have hid (l : Fin d) : (∫ ω, (triadicM P X β n f ω i l) ^ 2 ∂P) =
      ∫ p, s l p ∂μ.prod μ := by
    have he (ω : Ω) : triadicM P X β n f ω i l = ∫ x, u l (ω, x) ∂μ := by
      change (∫ x, f x * triadicE P X β n ω x i l) = _
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [Function.notMem_support.1 hx, zero_mul]).symm
    simp_rw [he]
    exact (integral_sq_spatial_fubini (hu l)).2
  calc
    _ ≤ ∑ l, ∫ ω, (triadicM P X β n f ω i l) ^ 2 ∂P :=
      Finset.single_le_sum (fun l _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
    _ = ∫ p, ∑ l, s l p ∂μ.prod μ := by
      simp_rw [hid]
      exact (integral_finsetSum _ (fun l _ => hint l)).symm
    _ ≤ _ := by
      refine integral_mono_ae (integrable_finsetSum _ (fun l _ => hint l)) (hK.const_mul _) ?_
      filter_upwards [hdiag] with p hp
      let corr := ∏ k ∈ Finset.range (n + 1), triadicTau (P := P) (X := X) β
        (k₀ ((3 : ℝ) ^ k • (p.1 - p.2)) / k₀ 0)
      have hpair := congrFun (congrFun (matrixIntegral_triadicE_pair hd hX hXmeas hk hm n p.1 p.2) i) i
      change (∫ ω, (triadicE P X β n ω p.1 * (triadicE P X β n ω p.2)ᵀ) i i ∂P) =
        corr * (1 : Matrix (Fin d) (Fin d) ℝ) i i at hpair
      rw [Matrix.one_apply_eq, mul_one] at hpair
      have hsection (l : Fin d) : Integrable
          (fun ω => triadicE P X β n ω p.1 i l * triadicE P X β n ω p.2 i l) P :=
        (memLp_triadicE_section hX hm n p.1 i l (p := 2) (by norm_num)).integrable_mul
          (memLp_triadicE_section hX hm n p.2 i l (p := 2) (by norm_num))
      simp only [Matrix.mul_apply, Matrix.transpose_apply, integral_finsetSum _ (fun l _ => hsection l)] at hpair
      have hs (l : Fin d) : s l p = (f p.1 * f p.2) *
          ∫ ω, triadicE P X β n ω p.1 i l * triadicE P X β n ω p.2 i l ∂P := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun ω => by dsimp only [s, u]; ring
      rw [Finset.sum_congr rfl (fun l _ => hs l), ← Finset.mul_sum, hpair]
      calc
        _ ≤ |(f p.1 * f p.2) * corr| := le_abs_self _
        _ = |f p.1| * |f p.2| * |corr| := by rw [abs_mul, abs_mul]
        _ ≤ (A * A) * (C * K p) :=
          mul_le_mul (mul_le_mul (hA _) (hA _) (abs_nonneg _) hAn)
            (hdec (n + 1) _ (sub_ne_zero.mpr hp)) (abs_nonneg _) (mul_nonneg hAn hAn)
        _ = _ := by ring

end MatrixChaos.Triadic
