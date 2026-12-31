module

public import MatrixChaos.Frozen.Defs.energyM
public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Lengths.Gram.Basic
import MatrixChaos.Separable.Mart.Fubini
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of `MatrixChaos.martingale_energyM`: at each point the density is a martingale (restart of
the chaos and `E[𝐇ᵗ𝐇] = e^{cβ²t} Id`), and a parameter integral of martingales is a martingale. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

theorem martingale_energyM (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1) (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ}
    (_hβ : β ≠ 0) {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f))
    (hf0 : ∀ x, 0 ≤ f x) :
    (∀ i j, Martingale (fun t ω => energyM σS2 σΩ2 β E' t f ω i j)
      (augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)) P) ∧
    (∀ t, ∀ᵐ ω ∂P, (energyM σS2 σΩ2 β E' t f ω).PosSemidef) ∧
    ∀ t, matrixIntegral P (energyM σS2 σΩ2 β E' t f) =
      (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hne : (σS2, σΩ2) ≠ (0, 0) := fun h => hS.ne' (congrArg Prod.fst h)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  set 𝓕 := augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t) with h𝓕
  let Q (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := energyDensity σS2 σΩ2 β E' t ω x
  have hfi : Integrable f := Separable.sepMart_integrable_test hfm hfb hfs
  -- the density at a fixed point
  have hLp (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (i j : Fin d) :
      MemLp (fun ω => E' t ω x i j) 2 P := Separable.sepMart_memLp_entry hE' t x i j
  have hmart (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      Martingale (fun t ω => Q t ω x i j) 𝓕 P := by
    refine Lengths.martingale_gram (Z := fun t ω => E' t ω x) 𝓕 (tensorC σS2 σΩ2 * β ^ 2)
      (fun t a b => ?_) (hLp x) (fun s t hst => ?_) i j
    · have he : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A a b :=
        (measurable_pi_apply b).comp (measurable_pi_apply a)
      exact (he.comp (Separable.stronglyMeasurable_sepChaos_filtration hX hk₀1 β hE' t x
        |>.measurable)).stronglyMeasurable
    have hR := Separable.isSepNoise_restart hX s hk₀.1
    obtain ⟨hGx, hGe⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hR β
      (Real.exp (s : ℝ) • x)
    let H : Ω → Matrix (Fin d) (Fin d) ℝ := sepChaos hR β (t - s) (Real.exp (s : ℝ) • x)
    have hHL : H = ⇑(leftBrownian hGx β (t - s)) := by
      simp only [H, hGe]
    refine ⟨H, (sepChaos hR β (t - s) (Real.exp (s : ℝ) • x)).measurable, ?_, ?_, ?_, ?_⟩
    · have h := Separable.indep_sepChaos_band_past hX hk₀ hk₀1 β hst (fun _ : Unit => x)
      refine indep_of_indep_of_le_left h ?_
      exact ((measurable_pi_apply ()).comp (comap_measurable
        fun ω (_ : Unit) => H ω)).comap_le
    · rw [hHL]
      exact (leftBrownian_spec hGx β (t - s)).1.1
    · rw [hHL, Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS.le hΩ hne hGx,
        NNReal.coe_sub hst]
    · have h := Separable.sepChaos_restart_ae hX hk₀ hk₀1 β s (t - s) x
      rw [add_tsub_cancel_of_le hst] at h
      filter_upwards [h, hE'.2 s x, hE'.2 t x] with ω h hs ht
      rw [ht, hs, h]
  have hmean (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      ∫ ω, Q t ω x i j ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    obtain ⟨hGx, hGe⟩ := sepChaos_eq_leftBrownian hd hS.le hΩ hne hk₀ hk₀1 hX β x
    have h := congrFun (congrFun
      (Lengths.matrixIntegral_transpose_mul_leftBrownian hd hS.le hΩ hne hGx β t) i) j
    have hae : ∫ ω, ((E' t ω x)ᵀ * E' t ω x) i j ∂P =
        Real.exp (tensorC σS2 σΩ2 * β ^ 2 * t) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      refine (integral_congr_ae ?_).trans h
      filter_upwards [hE'.2 t x] with ω hω
      rw [hω, hGe t]
    simp only [Q, energyDensity, Matrix.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hae, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]
  -- joint measurability and integrability
  have hm (t : ℝ≥0) (i j : Fin d) :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => f p.1 * Q t p.2 p.1 i j := by
    refine (hfm.comp measurable_fst).mul ?_
    simp only [Q, energyDensity, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ fun k _ =>
      (Separable.sepMart_measurable_entry hE' t k i).mul
        (Separable.sepMart_measurable_entry hE' t k j)).const_mul _
  have hQi (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      Integrable (fun ω => Q t ω x i j) P := (hmart x i j).integrable t
  have habs (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      |Q t ω x i j| ≤ Q t ω x i i + Q t ω x j j := by
    simp only [Q, energyDensity, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul,
      abs_mul, Real.abs_exp, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_)) (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (E' t ω x k i - E' t ω x k j),
      sq_nonneg (E' t ω x k i + E' t ω x k j)]
  have hint (t : ℝ≥0) (i j : Fin d) : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × Ω => f p.1 * Q t p.2 p.1 i j) (volume.prod P) := by
    refine (integrable_prod_iff (hm t i j).aestronglyMeasurable).2
      ⟨.of_forall fun x => (hQi t x i j).const_mul (f x), ?_⟩
    refine (hfi.mul_const 2).mono'
      (hm t i j).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul, Real.norm_of_nonneg (hf0 x), Real.norm_eq_abs, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hf0 x)
    refine (integral_mono (hQi t x i j).abs ((hQi t x i i).add (hQi t x j j))
      fun ω => habs t ω x i j).trans_eq ?_
    rw [integral_add' (hQi t x i i) (hQi t x j j), hmean, hmean, one_apply_eq, one_apply_eq,
      one_add_one_eq_two]
  have happ (t : ℝ≥0) (ω : Ω) (i j : Fin d) :
      energyM σS2 σΩ2 β E' t f ω i j = ∫ x, f x * Q t ω x i j := rfl
  refine ⟨fun i j => ?_, fun t => ?_, fun t => ?_⟩
  · exact Separable.sepMart_martingale_integral (μ := volume) 𝓕 (fun t => le_sup_right)
      (Y := fun x t ω => f x * Q t ω x i j) (fun t => hm t i j) (fun t => hint t i j)
      (.of_forall fun x => (hmart x i j).smul (f x))
  · have hae : ∀ᵐ ω ∂P, ∀ i j, Integrable (fun x => f x * Q t ω x i j) :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hint t i j).prod_left_ae
    filter_upwards [hae] with ω hω
    refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun v => ?_
    · rw [star_trivial, happ, happ]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Q, energyDensity, Matrix.smul_apply, mul_apply, transpose_apply, mul_comm]
    have hquad : star v ⬝ᵥ energyM σS2 σΩ2 β E' t f ω *ᵥ v =
        ∫ x, f x * (v ⬝ᵥ Q t ω x *ᵥ v) := by
      have hi (i j : Fin d) : Integrable (fun x => v i * (f x * Q t ω x i j * v j)) :=
        ((hω i j).mul_const _).const_mul _
      have he (x : EuclideanSpace ℝ (Fin d)) : f x * (v ⬝ᵥ Q t ω x *ᵥ v) =
          ∑ i, ∑ j, v i * (f x * Q t ω x i j * v j) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [he]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
      simp only [star_trivial, dotProduct, mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_mul_const, happ]
    rw [hquad]
    refine integral_nonneg fun x => mul_nonneg (hf0 x) ?_
    have hp : (Q t ω x).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self (E' t ω x)
      rw [conjTranspose_eq_transpose_of_trivial] at h
      exact h.smul (Real.exp_pos _).le
    simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg v
  · ext i j
    simp only [matrixIntegral, of_apply, happ, Matrix.smul_apply, smul_eq_mul]
    rw [← integral_integral_swap (f := fun x ω => f x * Q t ω x i j) (hint t i j)]
    simp only [integral_const_mul, hmean, integral_mul_const]

end MatrixChaos.Provider
