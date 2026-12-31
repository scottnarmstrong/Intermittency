module

public import MatrixChaos.Common.Euler.Defs.Product
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-! # Drivers of Euler products

`IsEulerDriver` is the Step-1 package of the proof of Proposition 2.5
(`sections/06-pf-brownian.tex:12`): a continuous centred Gaussian process on `[0, Λ]` with
independent increments, `B(0) = 0` and
`E[B(τ)_kl B(τ)_k'l'] = ∫_0^τ Σ(ρ)_klk'l' dρ`, `Σ` measurable and bounded. This file gives the
moments of its increments and the independence of its past and future.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The Step-1 package (06:12): the hypothesis list of
`exists_tendstoInL2_eulerProduct_of_gaussian`, as a source predicate. -/
structure IsEulerDriver (P : Measure Ω) (Λ : ℝ≥0) (C₀ : ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ) : Prop where
  /-- Each `B τ` is a random matrix. -/
  measurable : ∀ τ, Measurable (B τ)
  /-- Continuous paths on `[0, Λ]`. -/
  continuousOn : ∀ ω, ContinuousOn (fun τ => B τ ω) (Set.Iic Λ)
  /-- `B 0 = 0`. -/
  zero : ∀ᵐ ω ∂P, B 0 ω = 0
  /-- `B` is a Gaussian process on `[0, Λ]`. -/
  gaussian : IsGaussianProcess (fun τ : Set.Iic Λ => B τ) P
  /-- Independent increments on `[0, Λ]`. -/
  indepIncrements : HasIndepIncrements (fun τ : Set.Iic Λ => B τ) P
  /-- `B` is centred. -/
  centred : ∀ τ ≤ Λ, ∀ k l, ∫ ω, B τ ω k l ∂P = 0
  /-- The covariance density is measurable. -/
  sig_measurable : ∀ k l k' l', Measurable fun ρ => Sig ρ k l k' l'
  /-- The covariance density is bounded by `C₀` on `[0, Λ]`. -/
  sig_bound : ∀ ρ ∈ Set.Icc (0 : ℝ) Λ, ∀ k l k' l', |Sig ρ k l k' l'| ≤ C₀
  /-- The covariance of `B τ` is the integral of the density. -/
  cov : ∀ τ ≤ Λ, ∀ k l k' l',
    ∫ ω, B τ ω k l * B τ ω k' l' ∂P = ∫ ρ in (0 : ℝ)..τ, Sig ρ k l k' l'

/-! ### Measurability of the products with respect to the past and the future -/

private theorem euler_measurableSub₂ : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))

section Sigma

variable {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {π : List ℝ≥0}

omit [MeasurableSpace Ω] in
/-- A product over times in `[0, s]` is a function of the past `(B u - B 0)_{u ≤ s}`. -/
theorem measurable_eulerProd_past {s : ℝ≥0} (hπ : ∀ t ∈ π, t ≤ s) :
    Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω - B 0 ω) inferInstance]
      (eulerProd B π) := by
  refine measurable_eulerProd B fun p hp => ?_
  have hp' := List.of_mem_zip hp
  have h : ∀ u : Set.Iic s,
      Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω - B 0 ω) inferInstance]
        fun ω => B u ω - B 0 ω :=
    fun u => (measurable_pi_apply u).comp
      (comap_measurable fun ω (u : Set.Iic s) => B u ω - B 0 ω)
  have := euler_measurableSub₂ (d := d)
  simpa only [sub_sub_sub_cancel_right] using
    (h ⟨p.2, hπ _ (List.mem_of_mem_tail hp'.2)⟩).fun_sub (h ⟨p.1, hπ _ hp'.1⟩)

omit [MeasurableSpace Ω] in
/-- A product over times in `[s, Λ]` is a function of the future `(B v - B s)_{s ≤ v ≤ Λ}`. -/
theorem measurable_eulerProd_future {s Λ : ℝ≥0} (hπ : ∀ t ∈ π, t ∈ Set.Icc s Λ) :
    Measurable[MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance]
      (eulerProd B π) := by
  refine measurable_eulerProd B fun p hp => ?_
  have hp' := List.of_mem_zip hp
  have h : ∀ v : Set.Icc s Λ,
      Measurable[MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance]
        fun ω => B v ω - B s ω :=
    fun v => (measurable_pi_apply v).comp
      (comap_measurable fun ω (v : Set.Icc s Λ) => B v ω - B s ω)
  have := euler_measurableSub₂ (d := d)
  simpa only [sub_sub_sub_cancel_right] using
    (h ⟨p.2, hπ _ (List.mem_of_mem_tail hp'.2)⟩).fun_sub (h ⟨p.1, hπ _ hp'.1⟩)

end Sigma

namespace IsEulerDriver

variable {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {a b : ℝ≥0}

/-- The underlying measure is a probability measure. -/
theorem isProbabilityMeasure (h : IsEulerDriver P Λ C₀ B Sig) : IsProbabilityMeasure P :=
  h.gaussian.isProbabilityMeasure

/-- The driver as a Gaussian process with values in `Fin d → Fin d → ℝ`, which has a norm. -/
private theorem gaussian_pi (h : IsEulerDriver P Λ C₀ B Sig) :
    IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun τ : Set.Iic Λ => B τ) P :=
  h.gaussian

/-- A driver on `[0, Λ]` is a driver on every shorter interval. -/
theorem mono (h : IsEulerDriver P Λ C₀ B Sig) {Λ' : ℝ≥0} (hΛ : Λ' ≤ Λ) :
    IsEulerDriver P Λ' C₀ B Sig := by
  refine ⟨h.measurable, fun ω => (h.continuousOn ω).mono (Set.Iic_subset_Iic.2 hΛ), h.zero,
    h.gaussian_pi.comp_right (Set.inclusion (Set.Iic_subset_Iic.2 hΛ)),
    fun n t ht => h.indepIncrements n (Set.inclusion (Set.Iic_subset_Iic.2 hΛ) ∘ t)
      fun _ _ hij => ht hij,
    fun τ hτ => h.centred τ (hτ.trans hΛ), h.sig_measurable,
    fun ρ hρ => h.sig_bound ρ ⟨hρ.1, hρ.2.trans (NNReal.coe_le_coe.2 hΛ)⟩,
    fun τ hτ => h.cov τ (hτ.trans hΛ)⟩

/-- The increments are Gaussian random matrices. -/
theorem hasGaussianLaw_increment (h : IsEulerDriver P Λ C₀ B Sig) (ha : a ≤ Λ) (hb : b ≤ Λ) :
    HasGaussianLaw (fun ω => B b ω - B a ω) P :=
  h.gaussian_pi.hasGaussianLaw_fun_sub (s := ⟨b, hb⟩) (t := ⟨a, ha⟩)

/-- The entries of `B τ` have all finite moments. -/
theorem memLp_apply (h : IsEulerDriver P Λ C₀ B Sig) (ha : a ≤ Λ) (k l : Fin d) {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp (fun ω => B a ω k l) p P :=
  (((h.gaussian_pi.hasGaussianLaw_eval ⟨a, ha⟩).eval k).eval l).memLp hp

/-- The entries of an increment have all finite moments. -/
theorem memLp_increment (h : IsEulerDriver P Λ C₀ B Sig) (ha : a ≤ Λ) (hb : b ≤ Λ) (k l : Fin d)
    {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω => (B b ω - B a ω) k l) p P :=
  (h.memLp_apply hb k l hp).sub (h.memLp_apply ha k l hp)

/-- The increments are centred. -/
theorem integral_increment (h : IsEulerDriver P Λ C₀ B Sig) (ha : a ≤ Λ) (hb : b ≤ Λ)
    (k l : Fin d) : ∫ ω, (B b ω - B a ω) k l ∂P = 0 := by
  have := h.isProbabilityMeasure
  simp only [Matrix.sub_apply]
  rw [integral_sub ((h.memLp_apply hb k l ENNReal.one_ne_top).integrable le_rfl)
    ((h.memLp_apply ha k l ENNReal.one_ne_top).integrable le_rfl), h.centred b hb,
    h.centred a ha, sub_zero]

/-- The covariance of an increment is the integral of the density over the time interval. -/
theorem integral_increment_mul (h : IsEulerDriver P Λ C₀ B Sig) (hab : a ≤ b) (hb : b ≤ Λ)
    (k l k' l' : Fin d) :
    ∫ ω, (B b ω - B a ω) k l * (B b ω - B a ω) k' l' ∂P =
      ∫ ρ in (a : ℝ)..b, Sig ρ k l k' l' := by
  have := h.isProbabilityMeasure
  have ha := hab.trans hb
  have h0 : (0 : ℝ≥0) ≤ Λ := zero_le
  have h0a : (0 : ℝ≥0) ≤ a := zero_le
  have hind : IndepFun (B a) (fun ω => B b ω - B a ω) P :=
    h.indepIncrements.indepFun_eval_sub (r := ⟨0, h0⟩) (s := ⟨a, ha⟩) (t := ⟨b, hb⟩)
      (Subtype.mk_le_mk.2 h0a) (Subtype.mk_le_mk.2 hab) h.zero
  have hX : ∀ i j, MemLp (fun ω => B a ω i j) 2 P := fun i j =>
    h.memLp_apply ha i j ENNReal.ofNat_ne_top
  have hY : ∀ i j, MemLp (fun ω => (B b ω - B a ω) i j) 2 P := fun i j =>
    h.memLp_increment ha hb i j ENNReal.ofNat_ne_top
  have cross : ∀ i j i' j', ∫ ω, B a ω i j * (B b ω - B a ω) i' j' ∂P = 0 := by
    intro i j i' j'
    have hc : IndepFun (fun ω => B a ω i j) (fun ω => (B b ω - B a ω) i' j') P :=
      hind.comp (φ := fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
        (ψ := fun M : Matrix (Fin d) (Fin d) ℝ => M i' j')
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
        ((measurable_pi_apply j').comp (measurable_pi_apply i'))
    rw [hc.integral_fun_mul_eq_mul_integral (hX i j).aestronglyMeasurable
      (hY i' j').aestronglyMeasurable, h.centred a ha, zero_mul]
  have expand : ∀ ω, B b ω k l * B b ω k' l' =
      B a ω k l * B a ω k' l' + B a ω k l * (B b ω - B a ω) k' l'
        + B a ω k' l' * (B b ω - B a ω) k l
        + (B b ω - B a ω) k l * (B b ω - B a ω) k' l' := fun ω => by
    simp only [Matrix.sub_apply]
    ring
  have i₁ : Integrable (fun ω => B a ω k l * B a ω k' l') P := (hX k l).integrable_mul (hX k' l')
  have i₂ : Integrable (fun ω => B a ω k l * (B b ω - B a ω) k' l') P :=
    (hX k l).integrable_mul (hY k' l')
  have i₃ : Integrable (fun ω => B a ω k' l' * (B b ω - B a ω) k l) P :=
    (hX k' l').integrable_mul (hY k l)
  have i₄ : Integrable (fun ω => (B b ω - B a ω) k l * (B b ω - B a ω) k' l') P :=
    (hY k l).integrable_mul (hY k' l')
  have total := h.cov b hb k l k' l'
  rw [integral_congr_ae (.of_forall expand), integral_add ((i₁.fun_add i₂).fun_add i₃) i₄,
    integral_add (i₁.fun_add i₂) i₃, integral_add i₁ i₂, cross, cross, add_zero, add_zero,
    h.cov a ha] at total
  have hint : ∀ c : ℝ≥0, c ≤ Λ →
      IntervalIntegrable (fun ρ => Sig ρ k l k' l') volume 0 c := by
    intro c hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le c.coe_nonneg]
    refine Measure.integrableOn_of_bounded (M := C₀) measure_Ioc_lt_top.ne
      (h.sig_measurable k l k' l').aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun ρ hρ => ?_)
    exact h.sig_bound ρ ⟨hρ.1.le, hρ.2.trans (NNReal.coe_le_coe.2 hc)⟩ k l k' l'
  rw [← intervalIntegral.integral_interval_sub_left (hint b hb) (hint a ha)]
  exact eq_sub_of_add_eq' total

/-- The covariance of an increment over `[a, b]` is at most `C₀ (b - a)`. -/
theorem abs_integral_increment_mul_le (h : IsEulerDriver P Λ C₀ B Sig) (hab : a ≤ b) (hb : b ≤ Λ)
    (k l k' l' : Fin d) :
    |∫ ω, (B b ω - B a ω) k l * (B b ω - B a ω) k' l' ∂P| ≤ C₀ * (b - a) := by
  have hab' : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 hab
  rw [h.integral_increment_mul hab hb, ← abs_of_nonneg (sub_nonneg.2 hab'), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun ρ hρ => ?_
  rw [Set.uIoc_of_le hab'] at hρ
  exact h.sig_bound ρ ⟨a.coe_nonneg.trans hρ.1.le, hρ.2.trans (NNReal.coe_le_coe.2 hb)⟩ k l k' l'

/-- Independence of the past `(B u - B 0)_{u ≤ s}` and the future `(B v - B s)_{s ≤ v ≤ Λ}`. -/
theorem indepFun_past_future (h : IsEulerDriver P Λ C₀ B Sig) {s : ℝ≥0} (hs : s ≤ Λ) :
    IndepFun (fun ω (u : Set.Iic s) => B u ω - B 0 ω)
      (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) P := by
  have := h.isProbabilityMeasure
  have h0 : (0 : ℝ≥0) ≤ Λ := zero_le
  let X : Set.Iic s × Fin d × Fin d → Ω → ℝ := fun p ω => (B p.1 ω - B 0 ω) p.2.1 p.2.2
  let Y : Set.Icc s Λ × Fin d × Fin d → Ω → ℝ := fun q ω => (B q.1 ω - B s ω) q.2.1 q.2.2
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    have key : ∀ (c e : Set.Iic Λ) (k l : Fin d), ∃ I : Finset (Set.Iic Λ),
        ∃ L : (I → Fin d → Fin d → ℝ) →L[ℝ] ℝ,
          ∀ ω, (B c ω - B e ω) k l = L (I.restrict fun τ : Set.Iic Λ => B τ ω) := by
      classical
      intro c e k l
      let E : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) k)
      exact ⟨{c, e}, E.comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({c, e} : Finset (Set.Iic Λ)) => Fin d → Fin d → ℝ) ⟨c, by simp⟩
        - ContinuousLinearMap.proj ⟨e, by simp⟩), fun ω => rfl⟩
    refine h.gaussian_pi.of_isGaussianProcess fun p => ?_
    rcases p with ⟨u, k, l⟩ | ⟨v, k, l⟩
    exacts [key ⟨u, le_trans u.2 hs⟩ ⟨0, h0⟩ k l, key ⟨v, v.2.2⟩ ⟨s, hs⟩ k l]
  have hX : ∀ p, MemLp (X p) 2 P := fun p =>
    h.memLp_increment zero_le (le_trans p.1.2 hs) _ _ ENNReal.ofNat_ne_top
  have hY : ∀ q, MemLp (Y q) 2 P := fun q =>
    h.memLp_increment hs q.1.2.2 _ _ ENNReal.ofNat_ne_top
  have hcov : ∀ p q, cov[X p, Y q; P] = 0 := by
    intro p q
    obtain ⟨⟨u, hu⟩, k, l⟩ := p
    obtain ⟨⟨v, hv⟩, k', l'⟩ := q
    let τ : ℕ → Set.Iic Λ
      | 0 => ⟨0, h0⟩
      | 1 => ⟨u, le_trans hu hs⟩
      | 2 => ⟨s, hs⟩
      | _ => ⟨v, hv.2⟩
    have hτ : Monotone τ := monotone_nat_of_le_succ fun n => by
      match n with
      | 0 => exact Subtype.mk_le_mk.2 (zero_le : (0 : ℝ≥0) ≤ u)
      | 1 => exact Subtype.mk_le_mk.2 hu
      | 2 => exact Subtype.mk_le_mk.2 hv.1
      | _ + 3 => exact le_rfl
    have hind := (h.indepIncrements.nat hτ).indepFun (i := 0) (j := 2) (by decide)
    exact (hind.comp ((measurable_pi_apply l).comp (measurable_pi_apply k))
      ((measurable_pi_apply l').comp (measurable_pi_apply k'))).covariance_eq_zero
        (hX (⟨u, hu⟩, k, l)) (hY (⟨v, hv⟩, k', l'))
  have main := hXY.indepFun_of_covariance_eq_zero (fun p => (hX p).aemeasurable)
    (fun q => (hY q).aemeasurable) hcov
  exact main.comp (φ := fun f u => Matrix.of fun k l => f (u, k, l))
    (ψ := fun g v => Matrix.of fun k l => g (v, k, l))
    (Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      Measurable.of_eval fun _ => measurable_pi_apply _)
    (Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
      Measurable.of_eval fun _ => measurable_pi_apply _)

/-- The product over a partition of `[0, a]` is independent of every later increment. -/
theorem indepFun_eulerProd_increment (h : IsEulerDriver P Λ C₀ B Sig) {π : List ℝ≥0}
    (hπ : IsPartition a π) (hab : a ≤ b) (hb : b ≤ Λ) :
    IndepFun (eulerProd B π) (fun ω => B b ω - B a ω) P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (h.indepFun_past_future (hab.trans hb))
      (measurable_eulerProd_past fun _ ht => hπ.le_of_mem ht).comap_le)
    ((measurable_pi_apply (⟨b, hab, hb⟩ : Set.Icc a Λ)).comp
      (comap_measurable fun ω (v : Set.Icc a Λ) => B v ω - B a ω)).comap_le

end IsEulerDriver

end MatrixChaos
