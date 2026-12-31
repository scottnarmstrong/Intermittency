module

public import ScalarMultifractal.Stationary.Laws.Path
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Instances.EReal.Lemmas
import ScalarMultifractal.One.Pair.Ergodic

/-! # Invariant functions of a stationary chain (Section 10b.1, Step 5)

Source: `sections/10b-heights.tex:38`. By Birkhoff's theorem the averages of a bounded function along a
stationary chain converge to an invariant function `U`. An invariant function of the state and the digits
is almost surely a function `ψ` of the initial state: `ψ(X_n) = 𝔼[U | X_0, α|n] → U` by Lévy's theorem,
and `(ψ(X_n), U)` has the law of `(ψ(X_0), U)`. -/

public section

open MeasureTheory Set PiNat ProbabilityTheory Filter Topology
open ScalarMultifractal.One.Pair (shift measurable_shift isClopen_cylinder measurableSet_cylinder)
open scoped ENNReal

namespace ScalarMultifractal.Stationary

/-- **Birkhoff's theorem for bounded functions**, with the mean of the limit. -/
theorem exists_birkhoff_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
    ∃ U : X → ℝ, Measurable U ∧ (∀ x, |U x| ≤ B) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * birkhoffSum T f n x) atTop (𝓝 (U x))) ∧
      (∀ᵐ x ∂μ, U (T x) = U x) ∧ ∫ x, U x ∂μ = ∫ x, f x ∂μ := by
  let S (n : ℕ) (x : X) : ℝ := (n : ℝ)⁻¹ * birkhoffSum T f n x
  have hSm (n : ℕ) : Measurable (S n) := by
    simp only [S, birkhoffSum]
    exact (Finset.measurable_fun_sum _ fun k _ ↦ hf.comp (hT.measurable.iterate k)).const_mul _
  have hS0 (n : ℕ) (x : X) : 0 ≤ S n x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hf0 _)
  have hB (x : X) : 0 ≤ B := (hf0 x).trans (hfB x)
  have hSB (n : ℕ) (x : X) : S n x ≤ B := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa [S] using hB x
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [inv_mul_le_iff₀ hn']
      exact (Finset.sum_le_card_nsmul _ _ B fun k _ ↦ hfB _).trans_eq (by simp)
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf0 x)]; exact hfB x)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ S n x) atTop (𝓝 (limsup (fun n ↦ S n x) atTop)) := by
    filter_upwards [One.Pair.ae_exists_tendsto_birkhoff hT hf hfi] with x ⟨l, hl⟩
    have h0 : (0 : EReal) ≤ l := ge_of_tendsto' hl fun n ↦ EReal.coe_nonneg.2 (hS0 n x)
    have h1 : l ≤ (B : EReal) := le_of_tendsto' hl fun n ↦ EReal.coe_le_coe_iff.2 (hSB n x)
    lift l to ℝ using ⟨(h1.trans_lt (EReal.coe_lt_top B)).ne, ((EReal.bot_lt_zero).trans_le h0).ne'⟩
    have h2 : Tendsto (fun n ↦ S n x) atTop (𝓝 l) := EReal.tendsto_coe.1 hl
    rwa [h2.limsup_eq]
  let U (x : X) : ℝ := max 0 (min B (limsup (fun n ↦ S n x) atTop))
  have hU : ∀ᵐ x ∂μ, Tendsto (fun n ↦ S n x) atTop (𝓝 (U x)) := by
    filter_upwards [hlim] with x hx
    have h0 := ge_of_tendsto' hx fun n ↦ hS0 n x
    have h1 := le_of_tendsto' hx fun n ↦ hSB n x
    rwa [show U x = limsup (fun n ↦ S n x) atTop by simp only [U]; rw [min_eq_right h1, max_eq_right h0]]
  have hUm : Measurable U := measurable_const.max (measurable_const.min (.limsup hSm))
  have hUB (x : X) : |U x| ≤ B := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (hB x) (min_le_left _ _)
  refine ⟨U, hUm, hUB, hU, ?_, ?_⟩
  · filter_upwards [hU, hT.quasiMeasurePreserving.ae hU] with x hx hTx
    refine tendsto_nhds_unique hTx ?_
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      refine (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).congr' ?_).trans_eq (by rw [add_zero])
      filter_upwards [eventually_ne_atTop 0] with n hn
      push_cast
      field_simp
    have h2 := (h1.mul ((tendsto_add_atTop_iff_nat 1).2 hx)).sub
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (f x))
    rw [one_mul, zero_mul, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp only [S]
    rw [birkhoffSum_succ_apply']
    push_cast
    field_simp
    ring
  · have h1 : Tendsto (fun n ↦ ∫ x, S n x ∂μ) atTop (𝓝 (∫ x, U x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ (hSm n).aestronglyMeasurable)
        (integrable_const B) (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hS0 n x)]
          exact hSB n x) hU
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h2 (k : ℕ) : ∫ x, f (T^[k] x) ∂μ = ∫ x, f x ∂μ := by
      rw [← integral_map (hT.iterate k).measurable.aemeasurable hf.aestronglyMeasurable, (hT.iterate k).map_eq]
    simp only [S, birkhoffSum]
    have hi (k : ℕ) : Integrable (fun x ↦ f (T^[k] x)) μ := (hT.iterate k).integrable_comp_of_integrable hfi
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hi k]
    simp only [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Nonempty A] in
private theorem iSup_piLE_eq : ⨆ n, Filtration.piLE (X := fun _ : ℕ ↦ A) n = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le (Filtration.piLE (X := fun _ : ℕ ↦ A)).le) ?_
  refine iSup_le fun n ↦ le_iSup_of_le n ?_
  rintro s ⟨t, ht, rfl⟩
  have hm : Measurable fun x : Iic n → A ↦ x ⟨n, mem_Iic.2 le_rfl⟩ :=
    measurable_pi_apply (X := fun _ : Iic n ↦ A) ⟨n, mem_Iic.2 le_rfl⟩
  exact ⟨_, hm ht, rfl⟩

variable {G : Type*} [MeasurableSpace G]

/-- For a bounded function `U` which does not change along the chain started at `x`, the conditional means
of `U` converge to `U`. -/
private theorem ae_tendsto_mean (θ : A → G → G) (x : State A G) {U : State A G × (ℕ → A) → ℝ}
    (hU : Measurable U) {B : ℝ} (hUB : ∀ y, |U y| ≤ B)
    (h : ∀ᵐ α ∂(x.1 : Measure (ℕ → A)), ∀ n, U (states θ x α n, shift n α) = U (x, α)) :
    ∀ᵐ α ∂(x.1 : Measure (ℕ → A)), Tendsto (fun n ↦ ∫ β, U (states θ x α (n + 1), β)
      ∂((states θ x α (n + 1)).1 : Measure (ℕ → A))) atTop (𝓝 (U (x, α))) := by
  let p : Measure (ℕ → A) := x.1
  let ψ (y : State A G) : ℝ := ∫ β, U (y, β) ∂(y.1 : Measure (ℕ → A))
  let g (α : ℕ → A) : ℝ := U (x, α)
  have hgm : Measurable g := hU.comp measurable_prodMk_left
  have hgi : Integrable g p := .of_bound hgm.aestronglyMeasurable B (.of_forall fun α ↦ hUB _)
  have hψd (n : ℕ) : DependsOn (fun α ↦ ψ (states θ x α n)) (Iio n) := fun α β hαβ ↦
    congrArg ψ (states_dependsOn θ x n hαβ)
  have hcyl (α : ℕ → A) (n : ℕ) : ∫ β in cylinder α n, g β ∂p = p.real (cylinder α n) * ψ (states θ x α n) := by
    have h1 : ∫ β in cylinder α n, g β ∂p = ∫ β in cylinder α n, U (states θ x α n, shift n β) ∂p := by
      refine setIntegral_congr_ae (measurableSet_cylinder α n) (h.mono fun β hβ hβα ↦ ?_)
      rw [show states θ x α n = states θ x β n from states_dependsOn θ x n fun i hi ↦ (hβα i hi).symm]
      exact (hβ n).symm
    rw [h1, setIntegral_cylinder_shift x.1 α n (f := fun β ↦ U (states θ x α n, β))
      (hU.comp measurable_prodMk_left), ← states_fst θ]
  have hcond (n : ℕ) : (fun α ↦ ψ (states θ x α (n + 1))) =ᵐ[p]
      p[g | Filtration.piLE (X := fun _ : ℕ ↦ A) n] := by
    have hle := (Filtration.piLE (X := fun _ : ℕ ↦ A)).le n
    have hi := integrable_of_dependsOn x.1 (hψd (n + 1))
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hgi (fun s _ _ ↦ hi.integrableOn) (fun s hs _ ↦ ?_)
      (measurable_piLE_of_dependsOn (hψd (n + 1))).stronglyMeasurable.aestronglyMeasurable
    have hs' : DependsOn (s.indicator fun _ ↦ (1 : ℝ)) (Iio (n + 1)) :=
      (Measurable.dependsOn_of_piLE (i := n) (measurable_const.indicator hs)).mono fun i hi ↦
        Nat.lt_succ_of_le hi
    have hm : MeasurableSet s := hle s hs
    have key {f : (ℕ → A) → ℝ} (hf : Integrable f p) : ∫ α in s, f α ∂p = ∑ v : Fin (n + 1) → A,
        s.indicator (fun _ ↦ (1 : ℝ)) (extendWord v) * ∫ α in cylinder (extendWord v) (n + 1), f α ∂p := by
      rw [← integral_indicator hm, integral_eq_sum_cylinder x.1 (n + 1) (hf.indicator hm)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_cylinder _ _) fun β hβ ↦ ?_
      change s.indicator f β = _ * f β
      rw [← hs' (x := β) (y := extendWord v) hβ]
      by_cases hβs : β ∈ s <;> simp [hβs]
    rw [key hi, key hgi]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hcyl, setIntegral_congr_fun (measurableSet_cylinder _ _) fun β hβ ↦
      hψd (n + 1) (x := β) (y := extendWord v) hβ, setIntegral_const, smul_eq_mul]
  have hL := tendsto_ae_condExp (ℱ := Filtration.piLE (X := fun _ : ℕ ↦ A)) (μ := p) g
  have hlim : p[g | ⨆ n, Filtration.piLE (X := fun _ : ℕ ↦ A) n] = g := by
    rw [iSup_piLE_eq]
    exact condExp_of_stronglyMeasurable le_rfl hgm.stronglyMeasurable hgi
  rw [hlim] at hL
  filter_upwards [hL, ae_all_iff.2 hcond] with α hα hc
  exact hα.congr fun n ↦ (hc n).symm

omit [Nonempty A] in
/-- The mean of a function of the state and the address, given the state. -/
theorem measurable_integral_address {U : State A G × (ℕ → A) → ℝ} (hU : Measurable U) :
    Measurable fun x : State A G ↦ ∫ β, U (x, β) ∂(x.1 : Measure (ℕ → A)) := by
  have := (StronglyMeasurable.integral_kernel_prod_right (κ := addressKernel A G)
    (f := fun x β ↦ U (x, β)) hU.stronglyMeasurable).measurable
  simpa only [addressKernel_apply] using this

variable [TopologicalSpace G] [BorelSpace G] {θ : A → G → G}

/-- **Invariant functions are functions of the initial state.** If `Q` is stationary and the bounded
function `U` of the state and the digits is invariant, then `U` is its conditional mean `ψ` given the
state. -/
theorem ae_eq_integral_of_invariant (hθ : ∀ i, Continuous (θ i)) {Q : Measure (State A G)}
    [IsProbabilityMeasure Q] (hQ : (chainKernel θ hθ).Invariant Q) {U : State A G × (ℕ → A) → ℝ}
    (hU : Measurable U) {B : ℝ} (hUB : ∀ y, |U y| ≤ B) (hinv : ∀ᵐ y ∂pathLaw Q, U (pathStep θ y) = U y) :
    ∀ᵐ y ∂pathLaw Q, U y = ∫ β, U (y.1, β) ∂(y.1.1 : Measure (ℕ → A)) := by
  have hT := measurePreserving_pathStep hθ hQ
  have : IsProbabilityMeasure (pathLaw Q) := by unfold pathLaw; infer_instance
  let ψ (y : State A G) : ℝ := ∫ β, U (y, β) ∂(y.1 : Measure (ℕ → A))
  have hψ : Measurable ψ := measurable_integral_address hU
  have hψB (x : State A G) : |ψ x| ≤ B := by
    have h : ∀ᵐ β ∂(x.1 : Measure (ℕ → A)), ‖U (x, β)‖ ≤ B := .of_forall fun β ↦ hUB (x, β)
    refine (norm_integral_le_of_norm_le_const h).trans_eq ?_
    rw [probReal_univ, mul_one]
  have hiter (n : ℕ) : ∀ᵐ y ∂pathLaw Q, U ((pathStep θ)^[n] y) = U y := by
    induction n with
    | zero => exact .of_forall fun y ↦ rfl
    | succ n ih =>
      filter_upwards [ih, (hT.iterate n).quasiMeasurePreserving.ae hinv] with y h1 h2
      rw [Function.iterate_succ_apply', h2, h1]
  have hlim : ∀ᵐ y ∂pathLaw Q, Tendsto (fun n ↦ ψ ((pathStep θ)^[n + 1] y).1) atTop (𝓝 (U y)) := by
    have hm : MeasurableSet {y | Tendsto (fun n ↦ ψ ((pathStep θ)^[n + 1] y).1) atTop (𝓝 (U y))} :=
      measurableSet_tendsto_fun (fun n ↦ hψ.comp ((hT.iterate (n + 1)).measurable.fst)) hU
    refine (Measure.ae_compProd_iff hm).2 ?_
    filter_upwards [ae_ae_of_ae_pathLaw (ae_all_iff.2 hiter)] with x hx
    rw [addressKernel_apply]
    simp only [iterate_pathStep] at hx ⊢
    exact ae_tendsto_mean θ x hU hUB hx
  let D (y : State A G × (ℕ → A)) : ℝ := |ψ y.1 - U y|
  have hD : Measurable D := ((hψ.comp measurable_fst).sub hU).norm
  have h1 (n : ℕ) : ∫ y, D y ∂pathLaw Q = ∫ y, |ψ ((pathStep θ)^[n + 1] y).1 - U y| ∂pathLaw Q := by
    conv_lhs => rw [← (hT.iterate (n + 1)).map_eq]
    rw [integral_map (hT.iterate (n + 1)).measurable.aemeasurable hD.aestronglyMeasurable]
    refine integral_congr_ae ((hiter (n + 1)).mono fun y hy ↦ ?_)
    simp only [D]
    rw [hy]
  have h2 : Tendsto (fun n ↦ ∫ y, |ψ ((pathStep θ)^[n + 1] y).1 - U y| ∂pathLaw Q) atTop (𝓝 (∫ _, 0 ∂pathLaw Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B + B)
      (fun n ↦ ((hψ.comp (hT.iterate (n + 1)).measurable.fst).sub hU).norm.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun y ↦ ?_) (hlim.mono fun y hy ↦ ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hψB _) (hUB _))
    · simpa using (hy.sub_const (U y)).abs
  simp only [← h1, integral_zero] at h2
  have h3 : ∫ y, D y ∂pathLaw Q = 0 := tendsto_nhds_unique tendsto_const_nhds h2
  have hDi : Integrable D (pathLaw Q) := .of_bound hD.aestronglyMeasurable (B + B) (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hψB _) (hUB _)))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y ↦ abs_nonneg _) hDi).1 h3] with y hy
  exact (sub_eq_zero.1 (abs_eq_zero.1 hy)).symm

end ScalarMultifractal.Stationary
