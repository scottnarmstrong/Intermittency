module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.muI
public import MatrixChaos.Frozen.Defs.muOmega
public import MatrixChaos.Frozen.Defs.muS
public import MatrixChaos.Frozen.Defs.sepChaos
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.symTracelessPart
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.symTracelessPart_skewPart_spec
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Separable.TwoPoint.ProductLimit
import MatrixChaos.Separable.TwoPoint.Spectral
import Mathlib.Tactic.Ring

/-! Proof of `MatrixChaos.matrixIntegral_sepChaos_mul_transpose`: Proposition 4.3(iii), (e.sep.twopoint): the
two-point formula for `E[E_t(x) B E_t(y)ᵗ]`, from the dyadic Euler moment recursion. -/

/-! The two-point formula from the dyadic Euler moment recursion. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

omit [IsProbabilityMeasure P] in
private theorem sep_pair_indep (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) :
    IndepFun (fun ω (u : Set.Iic s) => (β • X u ω x - β • X 0 ω x, β • X u ω y - β • X 0 ω y))
      (fun ω (v : Set.Icc s t) => (β • X v ω x - β • X s ω x, β • X v ω y - β • X s ω y)) P := by
  let past := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) s
  let future := ⨆ r : ℝ≥0, MeasurableSpace.comap (fun ω z => X (s + r) ω z - X s ω z) inferInstance
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hp (u : ℝ≥0) (hu : u ≤ s) (z : EuclideanSpace ℝ (Fin d)) :
      Measurable[past] fun ω => X u ω z := by
    refine (measurable_pi_apply z).comp (Measurable.of_comap_le ?_)
    exact le_sup_of_le_left (le_iSup₂ (f := fun a (_ : a ≤ s) =>
      MeasurableSpace.comap (X a) inferInstance) u hu)
  have hf (v : Set.Icc s t) (z : EuclideanSpace ℝ (Fin d)) :
      Measurable[future] fun ω => X v ω z - X s ω z := by
    have e : s + (v.1 - s) = v.1 := add_tsub_cancel_of_le v.2.1
    have hm : Measurable[future] fun ω z => X (s + (v.1 - s)) ω z - X s ω z :=
      Measurable.of_comap_le (le_iSup (fun r : ℝ≥0 =>
        MeasurableSpace.comap (fun ω z => X (s + r) ω z - X s ω z) inferInstance) (v.1 - s))
    rw [e] at hm
    exact hm.eval
  have hp' : Measurable[past] fun ω (u : Set.Iic s) =>
      (β • X u ω x - β • X 0 ω x, β • X u ω y - β • X 0 ω y) :=
    @Measurable.of_eval _ _ _ past _ _ fun u : Set.Iic s =>
      (((hp u u.2 x).const_smul β).fun_sub ((hp 0 zero_le x).const_smul β)).prodMk
        (((hp u u.2 y).const_smul β).fun_sub ((hp 0 zero_le y).const_smul β))
  have hf' : Measurable[future] fun ω (v : Set.Icc s t) =>
      (β • X v ω x - β • X s ω x, β • X v ω y - β • X s ω y) := by
    simp only [← smul_sub]
    exact @Measurable.of_eval _ _ _ future _ _ fun v : Set.Icc s t => ((hf v x).const_smul β).prodMk ((hf v y).const_smul β)
  rw [IndepFun_iff_Indep]
  have hind : @Indep Ω future past mΩ P :=
    @IsSepNoise.indep_increments_past d Ω mΩ P X σS2 σΩ2 k₀ hX s
  exact indep_of_indep_of_le hind.symm hp'.comap_le hf'.comap_le

omit [IsProbabilityMeasure P] in
private theorem sep_cross_cov (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ≥0} (hab : a ≤ b) :
    eulerCrossCov P (fun s ω => β • X s ω x) (fun s ω => β • X s ω y) a b =
      fun i j k l => (β ^ 2 * (kernelK k₀ b x y - kernelK k₀ a x y)) *
        isoTensor d σS2 σΩ2 i j k l := by
  funext i j k l
  simp only [eulerCrossCov, ← smul_sub, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm β,
    ← pow_two, integral_const_mul, hX.integral_increment_mul hab]
  ring

omit [IsProbabilityMeasure P] in
private theorem sep_secondMoment_eq (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) {π : List ℝ≥0} (hπ : π.Pairwise (· ≤ ·))
    (M : Matrix (Fin d) (Fin d) ℝ) :
    eulerSecondMoment (eulerCrossCov P (fun s ω => β • X s ω x) (fun s ω => β • X s ω y)) π M =
      eulerSecondMoment (fun a b i j k l => (β ^ 2 * (kernelK k₀ b x y - kernelK k₀ a x y)) *
        isoTensor d σS2 σΩ2 i j k l) π M := by
  induction π generalizing M with
  | nil => rfl
  | cons a π ih =>
    cases π with
    | nil => rfl
    | cons b π =>
      obtain ⟨hab, htail⟩ := List.pairwise_cons.1 hπ
      rw [eulerSecondMoment_cons_cons, eulerSecondMoment_cons_cons,
        sep_cross_cov hX β x y (hab b (by simp))]
      exact ih htail _

/-- Proposition 4.3(iii), (e.sep.twopoint): for all `t ≥ 0`, `x, y` and `B`,
`E[E_t(x) B E_t(y)ᵗ] = (tr B / d) e^{β² μ_I K_t(x,y)} Id + e^{β² μ_S K_t(x,y)} S_B
+ e^{β² μ_Ω K_t(x,y)} Ω_B`. -/
theorem matrixIntegral_sepChaos_mul_transpose (hd : 2 ≤ d) (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (_hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) :
    (∀ i j, Integrable (fun ω => (sepChaos hX β t x ω * B * (sepChaos hX β t y ω)ᵀ) i j) P) ∧
    matrixIntegral P (fun ω => sepChaos hX β t x ω * B * (sepChaos hX β t y ω)ᵀ) =
      (B.trace / d * Real.exp (β ^ 2 * muI σS2 σΩ2 * kernelK k₀ t x y)) •
          (1 : Matrix (Fin d) (Fin d) ℝ) +
        Real.exp (β ^ 2 * muS d σS2 σΩ2 * kernelK k₀ t x y) • symTracelessPart B +
        Real.exp (β ^ 2 * muOmega d σS2 σΩ2 * kernelK k₀ t x y) • skewPart B :=
  by
    let π := fun n : ℕ => uniformPartition t (2 ^ n)
    have hL (z : EuclideanSpace ℝ (Fin d)) :
        TendstoInL2 P (fun n => eulerProd (fun s ω => β • X s ω z) (π n)) atTop
          (sepChaos hX β t z) := by
      simpa only [π, eulerProduct_eq_eulerProd] using (sepChaos_spec hX β t z).1
    let driver := fun z => (hX.isSlBrownian_apply hk₀1 z).isEulerDriver β t
    have hmem (z : EuclideanSpace ℝ (Fin d)) :
        ∀ᶠ n in atTop, ∀ i j, MemLp (fun ω => eulerProd (fun s ω => β • X s ω z) (π n) ω i j) 2 P := by
      refine Eventually.of_forall fun n i j => (driver z).memLp_eulerProd ?_ i j ENNReal.ofNat_ne_top
      intro a ha
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
      · simpa [π, uniformPartition] using ha
      · exact (isPartition_uniformPartition ht (by positivity : 0 < 2 ^ n)).le_of_mem ha
    refine ⟨integrable_mul_mul_transpose_apply (hL x).1 (hL y).1 B, ?_⟩
    have hlim := (hL x).tendsto_matrixIntegral_mul_mul_transpose (hL y) (hmem x) (hmem y) B
    apply tendsto_nhds_unique hlim
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht
    · have hB := (symTracelessPart_skewPart_spec hd B).1.1
      simp only [kernelK, NNReal.coe_zero, intervalIntegral.integral_same, mul_zero,
        Real.exp_zero, mul_one, one_smul, ← hB]
      suffices h : matrixIntegral P (fun _ => B) = B by
        simpa only [π, eulerProd_uniformPartition_zero, one_mul, transpose_one, mul_one, h] using
          (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := B))
      ext i j
      simp [matrixIntegral]
    · have hπ : ∀ n : ℕ, IsPartition t (π n) := fun n =>
        isPartition_uniformPartition ht (by positivity)
      have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by decide)
      have hmesh := EulerL2.tendsto_mesh_uniformPartition hN t
      have hprod (μ : ℝ) := Separable.tendsto_prod_kernel_steps (x := x) (y := y) hk₀
        (β ^ 2 * μ) (Eventually.of_forall hπ) hmesh
      have hsum :=
        ((((hprod (muI σS2 σΩ2)).const_mul (B.trace / d)).smul_const
          (1 : Matrix (Fin d) (Fin d) ℝ)).add
            ((hprod (muS d σS2 σΩ2)).smul_const (symTracelessPart B))).add
              ((hprod (muOmega d σS2 σΩ2)).smul_const (skewPart B))
      refine hsum.congr fun n => ?_
      have hsort := (hπ n).2.2.imp le_of_lt
      have hb : ∀ a ∈ π n, a ≤ t := fun _ ha => (hπ n).le_of_mem ha
      have he := ((driver x).matrixIntegral_eulerProd_mul_transpose_two (driver y)
        (fun s _ => sep_pair_indep hX β x y s t) hsort hb B).2
      rw [he, sep_secondMoment_eq hX β x y hsort,
        Separable.sepSecondMoment_spectral hd]
      simp only [mul_left_comm _ (β ^ 2), mul_assoc]

end MatrixChaos.Provider
