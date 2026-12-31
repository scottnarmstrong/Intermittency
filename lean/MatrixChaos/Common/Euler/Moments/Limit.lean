module

public import MatrixChaos.Common.Euler.Moments.Second
public import MatrixChaos.Common.Euler.Moments.Martingale
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import Mathlib.Analysis.Complex.Exponential
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Tensor.Gradient.GaussianLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moments of the `L²` limits of Euler products

Passage to the limit in the means, second moments and martingale property of Euler products
(`sections/06-pf-brownian.tex:12`: "`E[𝐇_t] = Id`", "`E[𝐇_t 𝐇_tᵗ] = e^{β²ct} Id`", and `𝐇` is a
martingale). Everything is stated for any `L²` limit along partitions, so no existence theorem for
the limit is used.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
  {ι : Type*} {l : Filter ι}

/-! ### Passing to the limit in integrals -/

/-- Integrals of products of two `L²`-convergent families converge. -/
private theorem tendsto_integral_mul_of_L2 {f g : ι → Ω → ℝ} {f' g' : Ω → ℝ}
    (hf : ∀ᶠ n in l, MemLp (f n) 2 P) (hg : ∀ᶠ n in l, MemLp (g n) 2 P)
    (hf' : MemLp f' 2 P) (hg' : MemLp g' 2 P)
    (h₁ : Tendsto (fun n => eLpNorm (fun ω => f n ω - f' ω) 2 P) l (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (fun ω => g n ω - g' ω) 2 P) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, f n ω * g n ω ∂P) l (𝓝 (∫ ω, f' ω * g' ω ∂P)) := by
  classical
  have key : ∀ {u : ι → Ω → ℝ} {u' : Ω → ℝ} (hu' : MemLp u' 2 P),
      (∀ᶠ n in l, MemLp (u n) 2 P) →
      Tendsto (fun n => eLpNorm (fun ω => u n ω - u' ω) 2 P) l (𝓝 0) →
      ∃ v : ι → Ω → ℝ, ∃ hv : ∀ n, MemLp (v n) 2 P, (∀ᶠ n in l, v n = u n) ∧
        Tendsto (fun n => (hv n).toLp (v n)) l (𝓝 (hu'.toLp u')) := by
    intro u u' hu' hu h
    let v : ι → Ω → ℝ := fun n => if MemLp (u n) 2 P then u n else 0
    have hv : ∀ n, MemLp (v n) 2 P := fun n => by
      by_cases hn : MemLp (u n) 2 P <;> simp [v, hn]
    have hvu : ∀ᶠ n in l, v n = u n := hu.mono fun n hn => by simp [v, hn]
    refine ⟨v, hv, hvu, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u' hu').2 (h.congr' ?_)⟩
    exact hvu.mono fun n hn => by simp only [hn]; rfl
  obtain ⟨u, hu, huf, hU⟩ := key hf' hf h₁
  obtain ⟨v, hv, hvg, hV⟩ := key hg' hg h₂
  refine (Tensor.tendsto_integral_mul_of_tendsto_toLp hu hv hf' hg' hU hV).congr' ?_
  filter_upwards [huf, hvg] with n e₁ e₂
  rw [e₁, e₂]

variable {A A' : ι → Ω → Matrix (Fin d) (Fin d) ℝ} {L L' : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Integrals over a measurable set pass to `L²` limits. -/
theorem TendstoInL2.tendsto_setIntegral_apply [IsFiniteMeasure P] (h : TendstoInL2 P A l L)
    (hA : ∀ᶠ n in l, ∀ i j, MemLp (fun ω => A n ω i j) 2 P) {S : Set Ω} (hS : MeasurableSet S)
    (i j : Fin d) :
    Tendsto (fun n => ∫ ω in S, A n ω i j ∂P) l (𝓝 (∫ ω in S, L ω i j ∂P)) := by
  have hone : MemLp (S.indicator fun _ => (1 : ℝ)) 2 P := (memLp_const 1).indicator hS
  have e : ∀ f : Ω → ℝ, ∫ ω, f ω * S.indicator (fun _ => (1 : ℝ)) ω ∂P = ∫ ω in S, f ω ∂P := by
    intro f
    rw [← integral_indicator hS]
    exact integral_congr_ae (.of_forall fun ω => by by_cases hω : ω ∈ S <;> simp [hω])
  have := tendsto_integral_mul_of_L2 (l := l) (P := P) (f := fun n ω => A n ω i j)
    (g := fun _ => S.indicator fun _ => (1 : ℝ)) (hA.mono fun n hn => hn i j)
    (.of_forall fun _ => hone) (h.1 i j) hone (h.2 i j) (by simp [tendsto_const_nhds])
  simpa only [e] using this

/-- Means pass to `L²` limits. -/
theorem TendstoInL2.tendsto_matrixIntegral [IsFiniteMeasure P] (h : TendstoInL2 P A l L)
    (hA : ∀ᶠ n in l, ∀ i j, MemLp (fun ω => A n ω i j) 2 P) :
    Tendsto (fun n => matrixIntegral P (A n)) l (𝓝 (matrixIntegral P L)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    simpa only [matrixIntegral, Matrix.of_apply, Measure.restrict_univ] using
      h.tendsto_setIntegral_apply hA MeasurableSet.univ i j

/-- Second moments `E[X M Yᵀ]` pass to `L²` limits. -/
theorem TendstoInL2.tendsto_matrixIntegral_mul_mul_transpose (h : TendstoInL2 P A l L)
    (h' : TendstoInL2 P A' l L') (hA : ∀ᶠ n in l, ∀ i j, MemLp (fun ω => A n ω i j) 2 P)
    (hA' : ∀ᶠ n in l, ∀ i j, MemLp (fun ω => A' n ω i j) 2 P) (M : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun n => matrixIntegral P (fun ω => A n ω * M * (A' n ω)ᵀ)) l
      (𝓝 (matrixIntegral P (fun ω => L ω * M * (L' ω)ᵀ))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
  change Tendsto (fun n => ∫ ω, (A n ω * M * (A' n ω)ᵀ : Matrix (Fin d) (Fin d) ℝ) i k ∂P) l
    (𝓝 (∫ ω, (L ω * M * (L' ω)ᵀ : Matrix (Fin d) (Fin d) ℝ) i k ∂P))
  rw [integral_mul_mul_transpose_apply h.1 h'.1]
  have hlim : Tendsto (fun n => ∑ m, ∑ j, (∫ ω, A n ω i j * A' n ω k m ∂P) * M j m) l
      (𝓝 (∑ m, ∑ j, (∫ ω, L ω i j * L' ω k m ∂P) * M j m)) :=
    tendsto_finsetSum _ fun m _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_integral_mul_of_L2 (hA.mono fun n hn => hn i j) (hA'.mono fun n hn => hn k m)
        (h.1 i j) (h'.1 k m) (h.2 i j) (h'.2 k m)).mul_const _
  refine hlim.congr' ?_
  filter_upwards [hA, hA'] with n hn hn'
  rw [integral_mul_mul_transpose_apply hn hn']

/-! ### Mean and second moments of the limit -/

/-- **Mean and second moments of the limit.** Let `L` be an `L²` limit of Euler products over
partitions of `[0, Λ]`. Then `E L = Id`, and `E[L M Lᵀ]` is the limit of the second moments of
the products. -/
theorem IsEulerDriver.matrixIntegral_limit (h : IsEulerDriver P Λ C₀ B Sig) [l.NeBot]
    {π : ι → List ℝ≥0} (hπ : ∀ᶠ n in l, IsPartition Λ (π n))
    (hL : TendstoInL2 P (fun n => eulerProd B (π n)) l L) :
    (∀ i j, Integrable (fun ω => L ω i j) P) ∧ matrixIntegral P L = 1 ∧
      ∀ M : Matrix (Fin d) (Fin d) ℝ,
        (∀ i j, Integrable (fun ω => (L ω * M * (L ω)ᵀ) i j) P) ∧
        Tendsto (fun n => eulerSecondMoment (eulerIncrementCov Sig) (π n) M) l
          (𝓝 (matrixIntegral P (fun ω => L ω * M * (L ω)ᵀ))) := by
  have := h.isProbabilityMeasure
  have hsorted : ∀ᶠ n in l, (π n).Pairwise (· ≤ ·) ∧ ∀ t ∈ π n, t ≤ Λ :=
    hπ.mono fun n hn => ⟨hn.2.2.imp le_of_lt, fun _ ht => hn.le_of_mem ht⟩
  have hmem : ∀ᶠ n in l, ∀ i j, MemLp (fun ω => eulerProd B (π n) ω i j) 2 P :=
    hsorted.mono fun n hn i j => h.memLp_eulerProd hn.2 i j ENNReal.ofNat_ne_top
  refine ⟨fun i j => (hL.1 i j).integrable one_le_two, ?_, fun M =>
    ⟨integrable_mul_mul_transpose_apply hL.1 hL.1 M, ?_⟩⟩
  · refine tendsto_nhds_unique (hL.tendsto_matrixIntegral hmem) (tendsto_const_nhds.congr' ?_)
    exact hsorted.mono fun n hn => (h.integrable_eulerProd hn.1 hn.2).2.symm
  · refine (hL.tendsto_matrixIntegral_mul_mul_transpose hL hmem hmem M).congr' ?_
    exact hsorted.mono fun n hn => (h.matrixIntegral_eulerProd_mul_transpose hn.1 hn.2 M).2

/-! ### The isotropic second moment -/

/-- The steps of a partition of `[0, Λ]` add up to `Λ`. -/
theorem IsPartition.sum_steps {π : List ℝ≥0} (h : IsPartition Λ π) :
    ((π.zip π.tail).map fun p => (p.2 : ℝ) - p.1).sum = Λ := by
  refine IsPartition.induction (motive := fun Λ π =>
    ((π.zip π.tail).map fun p => (p.2 : ℝ) - p.1).sum = Λ) (by simp) (fun a b π hπ _ ih => ?_) h
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  rw [List.append_assoc, List.singleton_append, partition_zip_tail_append_cons r [b] a,
    List.map_append, List.sum_append, ih]
  simp

/-- Two-sided exponential bounds for `∏ (1 + k δ_j)` with small steps `δ_j`. -/
private theorem prod_one_add_bounds (k m : ℝ) (hm : |k| * m ≤ 1 / 2) (δ : List ℝ)
    (hδ : ∀ x ∈ δ, 0 ≤ x ∧ x ≤ m) :
    Real.exp (k * δ.sum - 2 * k ^ 2 * m * δ.sum) ≤ (δ.map fun x => 1 + k * x).prod ∧
      (δ.map fun x => 1 + k * x).prod ≤ Real.exp (k * δ.sum) := by
  induction δ with
  | nil => simp
  | cons x δ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun y hy => hδ y (List.mem_cons_of_mem _ hy)
    obtain ⟨hx0, hxm⟩ := hδ x (by simp)
    have habs : |k * x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul_of_nonneg_left hxm (abs_nonneg k)).trans hm
    have hpos : 0 < 1 + k * x := by linarith [(abs_le.1 habs).1]
    have hlog : k * x - 2 * (k * x) ^ 2 ≤ Real.log (1 + k * x) := by
      have h1 := Real.abs_log_sub_add_sum_range_le (x := -(k * x))
        (by rw [abs_neg]; linarith) 1
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
        sub_neg_eq_add, abs_neg, one_add_one_eq_two] at h1
      have h2 : |k * x| ^ 2 / (1 - |k * x|) ≤ 2 * (k * x) ^ 2 := by
        rw [div_le_iff₀ (by linarith), sq_abs]
        nlinarith [sq_nonneg (k * x)]
      linarith [(abs_le.1 (h1.trans h2)).1]
    have hlow : Real.exp (k * x - 2 * k ^ 2 * m * x) ≤ 1 + k * x := by
      rw [← Real.exp_log hpos, Real.exp_le_exp]
      refine le_trans ?_ hlog
      have : (k * x) ^ 2 ≤ k ^ 2 * m * x := by
        have := mul_le_mul_of_nonneg_left hxm (mul_nonneg (sq_nonneg k) hx0)
        nlinarith
      linarith
    have hup : 1 + k * x ≤ Real.exp (k * x) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    constructor
    · rw [show k * (x + δ.sum) - 2 * k ^ 2 * m * (x + δ.sum) =
        (k * x - 2 * k ^ 2 * m * x) + (k * δ.sum - 2 * k ^ 2 * m * δ.sum) by ring, Real.exp_add]
      exact mul_le_mul hlow ih₁ (Real.exp_pos _).le hpos.le
    · rw [mul_add, Real.exp_add]
      exact mul_le_mul hup ih₂ ((Real.exp_pos _).le.trans ih₁) (Real.exp_pos _).le

/-- `∏ (1 + k δ_j) → e^{kΛ}` along partitions of `[0, Λ]` with mesh tending to `0`. -/
theorem tendsto_prod_one_add_mul_steps (k : ℝ) {π : ι → List ℝ≥0}
    (hπ : ∀ᶠ n in l, IsPartition Λ (π n)) (hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0)) :
    Tendsto (fun n => (((π n).zip (π n).tail).map fun p => 1 + k * ((p.2 : ℝ) - p.1)).prod) l
      (𝓝 (Real.exp (k * Λ))) := by
  have hlow : Tendsto (fun n => Real.exp (k * Λ - 2 * k ^ 2 * (mesh (π n) : ℝ) * Λ)) l
      (𝓝 (Real.exp (k * Λ))) := by
    have := (((hmesh.const_mul (2 * k ^ 2)).mul_const (Λ : ℝ)).const_sub (k * Λ)).rexp
    simpa using this
  have hsmall : ∀ᶠ n in l, |k| * (mesh (π n) : ℝ) ≤ 1 / 2 := by
    have := hmesh.const_mul |k|
    rw [mul_zero] at this
    exact this.eventually_le_const (by norm_num)
  have hbounds : ∀ᶠ n in l,
      Real.exp (k * Λ - 2 * k ^ 2 * (mesh (π n) : ℝ) * Λ) ≤
          (((π n).zip (π n).tail).map fun p => 1 + k * ((p.2 : ℝ) - p.1)).prod ∧
        (((π n).zip (π n).tail).map fun p => 1 + k * ((p.2 : ℝ) - p.1)).prod ≤
          Real.exp (k * Λ) := by
    filter_upwards [hπ, hsmall] with n hn hm
    have hsteps : ∀ x ∈ ((π n).zip (π n).tail).map (fun p => (p.2 : ℝ) - p.1),
        0 ≤ x ∧ x ≤ (mesh (π n) : ℝ) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hle : p.1 ≤ p.2 := by
        have hsorted : ∀ {ρ : List ℝ≥0}, ρ.Pairwise (· < ·) → ∀ q ∈ ρ.zip ρ.tail, q.1 ≤ q.2 := by
          intro ρ
          induction ρ with
          | nil => simp
          | cons a ρ ih =>
            cases ρ with
            | nil => simp
            | cons b ρ =>
              intro hρ q hq
              rw [List.pairwise_cons] at hρ
              rcases List.mem_cons.1 hq with rfl | hq
              exacts [(hρ.1 b (by simp)).le, ih hρ.2 q hq]
        exact hsorted hn.2.2 p hp
      rw [← NNReal.coe_sub hle]
      exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (sub_le_mesh hp)⟩
    have := prod_one_add_bounds k _ hm _ hsteps
    rwa [hn.sum_steps, List.map_map] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- **`E[𝐇 𝐇ᵗ] = e^{β²c(𝖢)Λ} Id`** for any `L²` limit `L` of the Euler products of `β G` over
partitions of `[0, Λ]` with mesh tending to `0`. -/
theorem IsSlBrownian.matrixIntegral_limit_mul_transpose
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ} (hG : IsSlBrownian P G σS2 σΩ2)
    (hd : 2 ≤ d) (β : ℝ) [l.NeBot] {π : ι → List ℝ≥0} (hπ : ∀ᶠ n in l, IsPartition Λ (π n))
    (hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0))
    (hL : TendstoInL2 P (fun n => eulerProd (fun t ω => β • G t ω) (π n)) l L) :
    (∀ i j, Integrable (fun ω => (L ω * (L ω)ᵀ) i j) P) ∧
      matrixIntegral P (fun ω => L ω * (L ω)ᵀ) =
        Real.exp (β ^ 2 * tensorC σS2 σΩ2 * Λ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have H := ((hG.isEulerDriver β Λ).matrixIntegral_limit hπ hL).2.2 1
  simp only [mul_one] at H
  refine ⟨H.1, tendsto_nhds_unique H.2 ?_⟩
  refine ((tendsto_prod_one_add_mul_steps (β ^ 2 * tensorC σS2 σΩ2) hπ hmesh).smul_const
    (1 : Matrix (Fin d) (Fin d) ℝ)).congr' (hπ.mono fun n hn => ?_)
  have hs : (π n).Pairwise (· ≤ ·) := hn.2.2.imp le_of_lt
  have hΛ : ∀ t ∈ π n, t ≤ Λ := fun _ ht => hn.le_of_mem ht
  have e := ((hG.isEulerDriver β Λ).matrixIntegral_eulerProd_mul_transpose hs hΛ 1).2
  simp only [mul_one] at e
  rw [← hG.matrixIntegral_eulerProd_mul_transpose hd β hs hΛ]
  exact e

/-! ### The limits form a martingale -/

/-- Every interval `[0, T]` has partitions with mesh tending to `0`. -/
private theorem exists_partitions_mesh_tendsto (T : ℝ≥0) :
    ∃ π : ℕ → List ℝ≥0, (∀ k, IsPartition T (π k)) ∧
      Tendsto (fun k => (mesh (π k) : ℝ)) atTop (𝓝 0) := by
  rcases eq_zero_or_pos T with rfl | hT
  · exact ⟨fun _ => [0], fun _ => ⟨rfl, rfl, by simp⟩, by simp⟩
  · refine ⟨fun k => uniformPartition T (k + 1),
      fun k => isPartition_uniformPartition hT k.succ_pos, ?_⟩
    simp only [mesh_uniformPartition T (Nat.succ_pos _), NNReal.coe_div, NNReal.coe_natCast]
    exact (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- **The limits form a martingale in the horizon.** Let `𝓕` contain the null sets, see the
driver, and be independent of its later increments. Let `τ` be increasing horizons in `[0, Λ]` and
`L n` the limit of the Euler products over partitions of `[0, τ n]`, for every sequence of
partitions with mesh tending to `0`. Then the entries of `L` form a martingale for `𝓕 ∘ τ`. -/
theorem IsEulerDriver.martingale_limit (h : IsEulerDriver P Λ C₀ B Sig) (𝓕 : Filtration ℝ≥0 mΩ)
    (hadp : ∀ u ≤ Λ, Measurable[𝓕 u] (B u))
    (hind : ∀ s ≤ Λ, Indep (MeasurableSpace.comap
      (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance) (𝓕 s) P)
    (hnull : ∀ s, MeasurableSpace.generateFrom {N | MeasurableSet N ∧ P N = 0} ≤ 𝓕 s)
    {κ : Type*} [Preorder κ] {τ : κ → ℝ≥0} (hτ : Monotone τ) (hΛ : ∀ n, τ n ≤ Λ)
    {L : κ → Ω → Matrix (Fin d) (Fin d) ℝ} (hLm : ∀ n, Measurable (L n))
    (hL : ∀ n, ∀ π : ℕ → List ℝ≥0, (∀ k, IsPartition (τ n) (π k)) →
      Tendsto (fun k => (mesh (π k) : ℝ)) atTop (𝓝 0) →
        TendstoInL2 P (fun k => eulerProd B (π k)) atTop (L n))
    (i j : Fin d) :
    Martingale (fun n ω => L n ω i j)
      ⟨fun n => 𝓕 (τ n), fun _ _ hnm => 𝓕.mono (hτ hnm), fun n => 𝓕.le (τ n)⟩ P := by
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hentry : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hadp' : ∀ n, ∀ u ≤ τ n, Measurable[𝓕 (τ n)] (B u) := fun n u hu =>
    (hadp u (hu.trans (hΛ n))).mono (𝓕.mono hu) le_rfl
  have hmem : ∀ {ρ : List ℝ≥0} {T : ℝ≥0}, IsPartition T ρ → T ≤ Λ → ∀ i j,
      MemLp (fun ω => eulerProd B ρ ω i j) 2 P := fun hρ hT i j =>
    h.memLp_eulerProd (fun _ ht => (hρ.le_of_mem ht).trans hT) i j ENNReal.ofNat_ne_top
  -- adaptedness: `L n` is a.e. a limit of products which see the driver up to `τ n`
  have hLad : ∀ n, StronglyMeasurable[𝓕 (τ n)] fun ω => L n ω i j := by
    intro n
    obtain ⟨π, hπ, hmesh⟩ := exists_partitions_mesh_tendsto (τ n)
    obtain ⟨φ, -, hφ⟩ := (hL n π hπ hmesh).exists_seq_ae_tendsto
    let g : Ω → ℝ := fun ω => limsup (fun k => eulerProd B (π (φ k)) ω i j) atTop
    have hg : Measurable[𝓕 (τ n)] g := by
      refine Measurable.limsup fun k => hentry.comp ?_
      refine MatrixChaos.measurable_eulerProd B fun p hp => ?_
      have hp' := List.of_mem_zip hp
      exact (hadp' n _ ((hπ _).le_of_mem (List.mem_of_mem_tail hp'.2))).fun_sub
        (hadp' n _ ((hπ _).le_of_mem hp'.1))
    have hae : (fun ω => L n ω i j) =ᵐ[P] g := by
      filter_upwards [hφ] with ω hω
      have : Tendsto (fun k => eulerProd B (π (φ k)) ω i j) atTop (𝓝 (L n ω i j)) :=
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hω i) j
      exact this.limsup_eq.symm
    have := measurable_sup_nullSets_of_ae_eq (P := P) (𝓕.le (τ n)) (hentry.comp (hLm n)) hg hae
    exact (this.mono (sup_le le_rfl (hnull _)) le_rfl).stronglyMeasurable
  refine ⟨hLad, fun m n hmn => ?_⟩
  have hst : τ m ≤ τ n := hτ hmn
  obtain ⟨π, hπ, hmesh⟩ := exists_partitions_mesh_tendsto (τ m)
  obtain ⟨ρ, hρ, hmesh'⟩ := exists_partitions_mesh_tendsto (τ n - τ m)
  let π' := fun k => π k ++ (ρ k).tail.map (τ m + ·)
  have hπ' : ∀ k, IsPartition (τ n) (π' k) := fun k => by
    have := (hπ k).append (hρ k)
    rwa [add_tsub_cancel_of_le hst] at this
  have hmesh'' : Tendsto (fun k => (mesh (π' k) : ℝ)) atTop (𝓝 0) := by
    have := hmesh.max hmesh'
    rw [max_self] at this
    exact this.congr fun k => by rw [(hπ k).mesh_append (hρ k), NNReal.coe_max]
  have hm := hL m π hπ hmesh
  have hn := hL n π' hπ' hmesh''
  have hstep : ∀ k, P[fun ω => eulerProd B (π' k) ω i j | 𝓕 (τ m)] =ᵐ[P]
      fun ω => eulerProd B (π k) ω i j := by
    intro k
    obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 (hπ k).2.1
    have e : π' k = q ++ τ m :: (ρ k).tail.map (τ m + ·) := by
      simp only [π', hq, List.append_assoc, List.singleton_append]
    have hsorted := (hπ' k).2.2
    rw [e] at hsorted
    rw [e, hq]
    refine h.condExp_eulerProd (𝓕.le (τ m)) (hΛ m) (hadp' m) (hind _ (hΛ m))
      (fun t ht => (hπ k).le_of_mem (hq ▸ List.mem_append_left _ ht))
      ((List.pairwise_append.1 hsorted).2.1.imp le_of_lt) (fun t ht => ?_) i j
    refine ((hπ' k).le_of_mem ?_).trans (hΛ n)
    rw [e]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le (τ m)) ((hn.1 i j).integrable one_le_two)
    (fun _ _ _ => ((hm.1 i j).integrable one_le_two).integrableOn) (fun S hS _ => ?_)
    (hLad m).aestronglyMeasurable).symm
  have hS' : MeasurableSet S := 𝓕.le (τ m) _ hS
  have t₁ := hm.tendsto_setIntegral_apply
    (.of_forall fun k => hmem (hπ k) (hΛ m)) hS' i j
  have t₂ := hn.tendsto_setIntegral_apply
    (.of_forall fun k => hmem (hπ' k) (hΛ n)) hS' i j
  refine tendsto_nhds_unique (t₁.congr fun k => ?_) t₂
  rw [← setIntegral_congr_ae hS' ((hstep k).mono fun ω h _ => h),
    setIntegral_condExp (𝓕.le (τ m))
      ((hmem (hπ' k) (hΛ n) i j).integrable one_le_two) hS]

end MatrixChaos
