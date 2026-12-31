module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Noise.Kernel.Super
public import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Noise.Kernel.Profile
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Noise.Var.Covariance
import MatrixChaos.Separable.Mart.Moments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The second moment of `∫ Ψ(x) : (E_u(λx) - Id) dx`

For a deterministic matrix field `Ψ` in `L²` with bounded support, the second moment is
`ρ_u² / (d λ^d) ∫ ψ(w/λ) dν_u(w)` up to an error `‖Ψ‖_{L¹}²`, where
`ψ(z) = ∫ Ψ(x) : Ψ(x - z) dx`.

Source: *Matrix multiplicative chaos*, `sections/10-pf-noise.tex:27-31` (e.pf.noise.condvar). -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Noise

variable {d : ℕ} {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The correlation `ψ(z) = ∫ Ψ(x) : Ψ(x - z) dx` of a matrix field. -/
@[expose] noncomputable def noiseCorr
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, frob (Ψ x) (Ψ (x - z))

private theorem noiseCorr_integrable (hΨ : ∀ i j, MemLp (fun x => Ψ x i j) 2)
    (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable fun x => Ψ x i j * Ψ (x - z) i j :=
  (hΨ i j).integrable_mul ((hΨ i j).comp_measurePreserving (measurePreserving_sub_right volume z))

private theorem noiseCorr_eq_sum (hΨ : ∀ i j, MemLp (fun x => Ψ x i j) 2)
    (z : EuclideanSpace ℝ (Fin d)) :
    noiseCorr Ψ z = ∑ i, ∑ j, ∫ x, Ψ x i j * Ψ (x - z) i j := by
  simp only [noiseCorr, frob_eq_sum_entries]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    noiseCorr_integrable hΨ z i j]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ fun j _ => noiseCorr_integrable hΨ z i j

/-- `ψ` is continuous, by continuity of translations in `L²`. -/
theorem continuous_noiseCorr (hΨ : ∀ i j, MemLp (fun x => Ψ x i j) 2) :
    Continuous (noiseCorr Ψ) := by
  rw [funext (noiseCorr_eq_sum hΨ)]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  set f := (hΨ i j).toLp _ with hf
  have h : Continuous fun z : EuclideanSpace ℝ (Fin d) => ⟪f, DomAddAct.mk (-z) +ᵥ f⟫_ℝ :=
    continuous_const.inner
      ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const)
  refine h.congr fun z => ?_
  rw [L2.inner_def]
  have hmp := measurePreserving_vadd (-z) (volume : Measure (EuclideanSpace ℝ (Fin d)))
  refine integral_congr_ae ?_
  filter_upwards [(hΨ i j).coeFn_toLp, DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-z)) f,
    hmp.quasiMeasurePreserving.ae_eq_comp (hΨ i j).coeFn_toLp] with x h1 h2 h3
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h2 h3
  rw [h2, hf, h3, h1, vadd_eq_add, neg_add_eq_sub]
  simp [mul_comm]

/-- `|ψ(z)| ≤ ψ(0) = ‖Ψ‖²_{L²}`. -/
theorem abs_noiseCorr_le (hΨ : ∀ i j, MemLp (fun x => Ψ x i j) 2)
    (z : EuclideanSpace ℝ (Fin d)) : |noiseCorr Ψ z| ≤ ∫ x, frob (Ψ x) (Ψ x) := by
  have hmp := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) z
  have hsq : Integrable fun x => frob (Ψ x) (Ψ x) := by
    simp only [frob_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hΨ i j).integrable_mul (hΨ i j)
  have hsq' : Integrable fun x => frob (Ψ (x - z)) (Ψ (x - z)) := hsq.comp_sub_right z
  have hbound : ∀ x, ‖frob (Ψ x) (Ψ (x - z))‖ ≤
      (frob (Ψ x) (Ψ x) + frob (Ψ (x - z)) (Ψ (x - z))) / 2 := fun x => by
    simp only [Real.norm_eq_abs, frob_eq_sum_entries, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Ψ x i j + Ψ (x - z) i j),
      sq_nonneg (Ψ x i j - Ψ (x - z) i j)]
  have h := norm_integral_le_of_norm_le ((hsq.fun_add hsq').div_const 2) (.of_forall hbound)
  rwa [integral_div, integral_add hsq hsq',
    integral_sub_right_eq_self (fun x => frob (Ψ x) (Ψ x)) z, add_self_div_two] at h

/-- A field in `L²` which vanishes outside a ball is integrable, entrywise. -/
theorem integrable_entry_of_memLp_ball (hΨ : ∀ i j, MemLp (fun x => Ψ x i j) 2)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hs : ∀ x, x ∉ Metric.ball c r → Ψ x = 0)
    (i j : Fin d) : Integrable fun x => Ψ x i j := by
  have h0 : ∀ x, x ∉ Metric.ball c r → Ψ x i j = 0 := fun x hx => by simp [hs x hx]
  have : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Metric.ball c r) ?_ h0
  exact ((hΨ i j).restrict _).integrable one_le_two

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} {hY : IsSepNoise P Y (1 / 2) (1 / 2) k₀}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Joint integrability of `a(x) a(y)`, with `a(x) = Ψ(x) : (E_u(λx) - Id)`. -/
private theorem noiseVar_integrable_prod (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ)
    (hV : IsJointVersion hY β V) (u : ℝ≥0) (lam : ℝ)
    (hΨm : ∀ i j, Measurable fun x => Ψ x i j) (hΨ : ∀ i j, Integrable fun x => Ψ x i j) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω =>
        frob (Ψ p.1) (V u p.2 (lam • p.1) - 1)) (volume.prod P) ∧
      Integrable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
        frob (Ψ p.1.1) (V u p.2 (lam • p.1.1) - 1) *
          frob (Ψ p.1.2) (V u p.2 (lam • p.1.2) - 1)) ((volume.prod volume).prod P) := by
  set L := fun x => ∑ i, ∑ j, |Ψ x i j| with hLdef
  set g := fun (x : EuclideanSpace ℝ (Fin d)) ω => ∑ i, ∑ j, |(V u ω (lam • x) - 1) i j| with hg
  have hL : Integrable L := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hΨ i j).abs
  have hL0 : ∀ x, 0 ≤ L x := fun x => by positivity
  have hg0 : ∀ x ω, 0 ≤ g x ω := fun x ω => by positivity
  have hVm : ∀ i j, Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω =>
      (V u p.2 (lam • p.1) - 1) i j := fun i j => by
    have h := (Separable.sepMart_measurable_entry hV u i j).comp
      (f := fun p : EuclideanSpace ℝ (Fin d) × Ω => (lam • p.1, p.2)) (by fun_prop)
    exact h.sub_const _
  have ham : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω =>
      frob (Ψ p.1) (V u p.2 (lam • p.1) - 1) := by
    simp only [frob_eq_sum_entries]
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      ((hΨm i j).comp measurable_fst).mul (hVm i j)
  have hab : ∀ x ω, |frob (Ψ x) (V u ω (lam • x) - 1)| ≤ L x * g x ω := fun x ω => by
    rw [frob_eq_sum_entries, hLdef]
    dsimp only
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun b => |(V u ω (lam • x) - 1) i b|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |(V u ω (lam • x) - 1) a b|)
        (fun _ _ => by positivity) (Finset.mem_univ i))
  -- a uniform bound for the second moment of `g`
  have hgm : ∀ x, MemLp (g x) 2 P := fun x => memLp_finsetSum _ fun i _ =>
    memLp_finsetSum _ fun j _ => ((Separable.sepMart_memLp_entry hV u (lam • x) i j).sub
      (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))).abs
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x, ∫ ω, g x ω ^ 2 ∂P ≤ M := by
    set B := d * Real.exp (β ^ 2 * tensorC (1 / 2) (1 / 2) * u) with hB
    refine ⟨(d : ℝ) * ∑ _i : Fin d, (d : ℝ) * ∑ _j : Fin d, (2 * B + 2), fun x => ?_⟩
    have hent : ∀ i j, Integrable (fun ω => (V u ω (lam • x) - 1) i j ^ 2) P := fun i j =>
      ((Separable.sepMart_memLp_entry hV u (lam • x) i j).sub
        (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))).integrable_sq
    have hentle : ∀ i j, ∫ ω, (V u ω (lam • x) - 1) i j ^ 2 ∂P ≤ 2 * B + 2 := fun i j => by
      have hv := (Separable.sepMart_memLp_entry hV u (lam • x) i j).integrable_sq
      have h1 : ∫ ω, V u ω (lam • x) i j ^ 2 ∂P ≤ B :=
        Separable.sepMart_integral_sq_le hd (by norm_num) (by norm_num) (by norm_num)
          (hk.satisfiesK1 hd) (hk.apply_zero hd) hV u (lam • x) i j
      have hone : (1 : Matrix (Fin d) (Fin d) ℝ) i j ^ 2 ≤ 1 := by
        rw [one_apply]
        split_ifs <;> norm_num
      refine (integral_mono (hent i j) ((hv.const_mul 2).fun_add (integrable_const 2))
        fun ω => ?_).trans ?_
      · simp only [Matrix.sub_apply]
        nlinarith [sq_nonneg (V u ω (lam • x) i j + (1 : Matrix (Fin d) (Fin d) ℝ) i j)]
      · rw [integral_add (hv.const_mul 2) (integrable_const 2), integral_const_mul,
          integral_const, probReal_univ, one_smul]
        linarith
    have hpt : ∀ ω, g x ω ^ 2 ≤
        d * ∑ i, d * ∑ j, (V u ω (lam • x) - 1) i j ^ 2 := fun ω => by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg d)
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans_eq ?_
      simp only [Finset.card_univ, Fintype.card_fin, sq_abs]
    have hrow : ∀ i, Integrable (fun ω => (d : ℝ) * ∑ j, (V u ω (lam • x) - 1) i j ^ 2) P :=
      fun i => (integrable_finsetSum _ fun j _ => hent i j).const_mul _
    refine (integral_mono (hgm x).integrable_sq
      ((integrable_finsetSum _ fun i _ => hrow i).const_mul _) hpt).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hrow i]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg d)
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hent i j]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hentle i j) (Nat.cast_nonneg d)
  constructor
  · refine (integrable_prod_iff ham.aestronglyMeasurable).2 ⟨.of_forall fun x => ?_, ?_⟩
    · refine (((hgm x).integrable one_le_two).const_mul (L x)).mono'
        (ham.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun ω => ?_)
      exact hab x ω
    refine (hL.mul_const (1 + M)).mono'
      ham.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hi := ((integrable_const (1 : ℝ)).fun_add (hgm x).integrable_sq).const_mul (L x)
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi
      (.of_forall fun ω => ?_)).trans ?_
    · refine (hab x ω).trans (mul_le_mul_of_nonneg_left ?_ (hL0 x))
      nlinarith [sq_nonneg (g x ω - 1), hg0 x ω]
    · rw [integral_const_mul, integral_add (integrable_const 1) (hgm x).integrable_sq,
        integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM x)) (hL0 x)
  · have hm2 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
        frob (Ψ p.1.1) (V u p.2 (lam • p.1.1) - 1) *
          frob (Ψ p.1.2) (V u p.2 (lam • p.1.2) - 1) :=
      (ham.comp (f := fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
        (p.1.1, p.2)) (by fun_prop)).mul
        (ham.comp (f := fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Ω =>
          (p.1.2, p.2)) (by fun_prop))
    have hbd : ∀ (x y : EuclideanSpace ℝ (Fin d)) ω,
        ‖frob (Ψ x) (V u ω (lam • x) - 1) * frob (Ψ y) (V u ω (lam • y) - 1)‖ ≤
          L x * L y * ((g x ω ^ 2 + g y ω ^ 2) / 2) := fun x y ω => by
      rw [norm_mul]
      refine (mul_le_mul (hab x ω) (hab y ω) (abs_nonneg _)
        (mul_nonneg (hL0 x) (hg0 x ω))).trans ?_
      rw [mul_mul_mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hL0 x) (hL0 y))
      nlinarith [sq_nonneg (g x ω - g y ω)]
    have hbi : ∀ x y : EuclideanSpace ℝ (Fin d),
        Integrable (fun ω => L x * L y * ((g x ω ^ 2 + g y ω ^ 2) / 2)) P := fun x y =>
      (((hgm x).integrable_sq.fun_add (hgm y).integrable_sq).div_const 2).const_mul _
    refine (integrable_prod_iff hm2.aestronglyMeasurable).2 ⟨.of_forall fun q => ?_, ?_⟩
    · exact (hbi q.1 q.2).mono' (hm2.comp measurable_prodMk_left).aestronglyMeasurable
        (.of_forall (hbd q.1 q.2))
    refine ((hL.mul_prod hL).mul_const M).mono'
      hm2.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hbi q.1 q.2)
      (.of_forall (hbd q.1 q.2))).trans ?_
    rw [integral_const_mul, integral_div,
      integral_add (hgm q.1).integrable_sq (hgm q.2).integrable_sq]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hL0 _) (hL0 _))
    linarith [hM q.1, hM q.2]

/-- The change of variables `y = x - z`, `w = λ z` in the main term. -/
private theorem noiseVar_main (hk : SatisfiesK2 k₀ 1 φ) (u : ℝ≥0) (hu : 0 < u) (γ : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hΨm : ∀ i j, Measurable fun x => Ψ x i j)
    (hΨ : ∀ i j, Integrable fun x => Ψ x i j) (hΨ2 : ∀ i j, MemLp (fun x => Ψ x i j) 2) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (Real.exp (γ * kernelK k₀ u (lam • q.1 - lam • q.2) 0) - 1) / d *
          frob (Ψ q.1) (Ψ q.2)) (volume.prod volume) ∧
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (Real.exp (γ * kernelK k₀ u (lam • q.1 - lam • q.2) 0) - 1) / d * frob (Ψ q.1) (Ψ q.2)
            ∂(volume.prod volume) =
        noiseRho d γ u ^ 2 / (d * lam ^ d) *
          ∫ w, noiseCorr Ψ (lam⁻¹ • w) * noiseDensity k₀ γ u w := by
  set F := fun z : EuclideanSpace ℝ (Fin d) =>
    (Real.exp (γ * kernelK k₀ u (lam • z) 0) - 1) / d with hF
  have hK : Continuous fun z => kernelK k₀ u z 0 :=
    (continuous_kernelK_zero hk).comp (Continuous.prodMk_right u)
  have hFc : Continuous F := by
    rw [hF]
    exact ((Real.continuous_exp.comp (continuous_const.mul
      (hK.comp (continuous_const_smul lam)))).sub continuous_const).div_const _
  have hFb : ∀ z, ‖F z‖ ≤ (Real.exp (|γ| * u) + 1) / d := fun z => by
    rw [hF]
    dsimp only
    rw [norm_div, RCLike.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine add_le_add (Real.exp_le_exp.2 ?_) le_rfl
    exact mul_le_mul (le_abs_self γ) (by simpa using (Separable.kernelK_mem_Icc_of_satisfiesK2 hk u _ 0).2)
      (Separable.kernelK_mem_Icc_of_satisfiesK2 hk u _ 0).1
      (abs_nonneg γ)
  have hfrob : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      frob (Ψ q.1) (Ψ q.2)) (volume.prod volume) := by
    simp only [frob_eq_sum_entries]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hΨ i j).mul_prod (hΨ i j)
  have hint : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      F (q.1 - q.2) * frob (Ψ q.1) (Ψ q.2)) (volume.prod volume) :=
    hfrob.bdd_mul (hFc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (.of_forall fun q => hFb _)
  have hexpr : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (Real.exp (γ * kernelK k₀ u (lam • q.1 - lam • q.2) 0) - 1) / d * frob (Ψ q.1) (Ψ q.2) =
        F (q.1 - q.2) * frob (Ψ q.1) (Ψ q.2) := fun q => by
    simp only [hF, smul_sub]
  simp only [hexpr]
  refine ⟨hint, ?_⟩
  have hfrob' : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      F q.2 * frob (Ψ q.1) (Ψ (q.1 - q.2))) (volume.prod volume) := by
    have h := ((MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d)))).prod
      (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d))))).comp
      (measurePreserving_prod_sub (volume : Measure (EuclideanSpace ℝ (Fin d))) volume)
    refine ((h.integrable_comp hint.aestronglyMeasurable).2 hint).congr (.of_forall fun q => ?_)
    simp [Function.comp_def]
  have hsub : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      F (q.1 - q.2) * frob (Ψ q.1) (Ψ q.2) ∂(volume.prod volume) =
      ∫ z, F z * noiseCorr Ψ z := by
    rw [integral_prod _ hint]
    have h1 : ∀ x, ∫ y, F (x - y) * frob (Ψ x) (Ψ y) =
        ∫ z, F z * frob (Ψ x) (Ψ (x - z)) := fun x => by
      rw [← integral_sub_left_eq_self (fun z => F z * frob (Ψ x) (Ψ (x - z))) volume x]
      simp only [sub_sub_cancel]
    simp only [h1]
    rw [integral_integral_swap (f := fun x z => F z * frob (Ψ x) (Ψ (x - z))) hfrob']
    simp only [integral_const_mul, noiseCorr]
  rw [hsub]
  have hρ : noiseRho d γ u ≠ 0 := by
    rw [noiseRho]
    split_ifs
    · exact (Real.sqrt_pos.2 (NNReal.coe_pos.2 hu)).ne'
    · exact (Real.exp_pos _).ne'
  have hdens : ∀ w, noiseCorr Ψ (lam⁻¹ • w) * noiseDensity k₀ γ u w =
      (noiseRho d γ u ^ 2)⁻¹ * d * (F (lam⁻¹ • w) * noiseCorr Ψ (lam⁻¹ • w)) := fun w => by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have hc : ∀ z, noiseCorr Ψ z = 0 := fun z => by
        subst hd
        simp [noiseCorr, frob, Matrix.trace]
      simp [hc]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    simp only [noiseDensity, hF, smul_inv_smul₀ hlam.ne', inv_pow]
    field_simp
  simp only [hdens]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun z => F z * noiseCorr Ψ z) hlam.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have hc : ∀ z, noiseCorr Ψ z = 0 := fun z => by
      subst hd
      simp [noiseCorr, frob, Matrix.trace]
    simp [hc]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  field_simp

/-- The second moment of `∫ Ψ(x) : (E_u(λx) - Id) dx` for a deterministic `Ψ ∈ L²` with bounded
support: it is integrable, and for `u > 0` it differs from `ρ_u² / (d λ^d) ∫ ψ(w/λ) dν_u(w)` by
at most `‖Ψ‖_{L¹}²`. -/
theorem noiseVar_pairing (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hV : IsJointVersion hY β V)
    (u : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) (hΨm : ∀ i j, Measurable fun x => Ψ x i j)
    (hΨ2 : ∀ i j, MemLp (fun x => Ψ x i j) 2) {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hΨs : ∀ x, x ∉ Metric.ball c r → Ψ x = 0) :
    (∀ᵐ ω ∂P, Integrable fun x => frob (Ψ x) (V u ω (lam • x) - 1)) ∧
      Integrable (fun ω => (∫ x, frob (Ψ x) (V u ω (lam • x) - 1)) ^ 2) P ∧
      (0 < u →
        |∫ ω, (∫ x, frob (Ψ x) (V u ω (lam • x) - 1)) ^ 2 ∂P -
            noiseRho d (β ^ 2) u ^ 2 / (d * lam ^ d) *
              ∫ w, noiseCorr Ψ (lam⁻¹ • w) * noiseDensity k₀ (β ^ 2) u w| ≤
          (∫ x, ∑ i, ∑ j, |Ψ x i j|) ^ 2) := by
  have hΨ := integrable_entry_of_memLp_ball hΨ2 hΨs
  obtain ⟨h1, h2⟩ := noiseVar_integrable_prod hd hk hV u lam hΨm hΨ
  have hsq : ∀ ω, (∫ x, frob (Ψ x) (V u ω (lam • x) - 1)) ^ 2 =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        frob (Ψ q.1) (V u ω (lam • q.1) - 1) * frob (Ψ q.2) (V u ω (lam • q.2) - 1)
          ∂(volume.prod volume) := fun ω => by
    rw [pow_two]
    exact (integral_prod_mul (fun x => frob (Ψ x) (V u ω (lam • x) - 1))
      (fun x => frob (Ψ x) (V u ω (lam • x) - 1))).symm
  refine ⟨h1.prod_left_ae, ?_, fun hu => ?_⟩
  · simp only [hsq]
    exact h2.integral_prod_right
  obtain ⟨hmi, hmain⟩ := noiseVar_main hk u hu (β ^ 2) hlam hΨm hΨ hΨ2
  have hswap : ∫ ω, (∫ x, frob (Ψ x) (V u ω (lam • x) - 1)) ^ 2 ∂P =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (∫ ω, frob (Ψ q.1) (V u ω (lam • q.1) - 1) * frob (Ψ q.2) (V u ω (lam • q.2) - 1) ∂P)
          ∂(volume.prod volume) := by
    simp only [hsq]
    exact (integral_integral_swap (f := fun (q : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) ω => frob (Ψ q.1) (V u ω (lam • q.1) - 1) *
        frob (Ψ q.2) (V u ω (lam • q.2) - 1)) h2).symm
  have hL : Integrable fun x => ∑ i, ∑ j, |Ψ x i j| :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hΨ i j).abs
  rw [hswap, ← hmain, ← integral_sub h2.integral_prod_left hmi,
    pow_two (∫ x, ∑ i, ∑ j, |Ψ x i j|),
    ← integral_prod_mul (fun x => ∑ i, ∑ j, |Ψ x i j|) (fun x => ∑ i, ∑ j, |Ψ x i j|),
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hL.mul_prod hL) (.of_forall fun q =>
    noiseVar_cov hd hk hV u (lam • q.1) (lam • q.2) (Ψ q.1) (Ψ q.2))

end MatrixChaos.Noise
