module

public import MatrixChaos.Separable.Smooth.Drivers.Block
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.EulerInhom.Recursion
import MatrixChaos.Common.EulerInhom.CoupledSupport
import MatrixChaos.Common.Euler.Moments.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The spatial Taylor remainder on a finite Euler grid -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Smooth

private theorem taylor_step {R : Type*} [Ring R] (a b d u v z : R) :
    (1 + b) * v - (1 + a) * u - ((1 + a) * z + d * u) =
      (1 + a) * (v - u - z) + ((b - a) - d) * v + d * (v - u) := by
  simp only [add_mul, mul_sub, sub_mul, one_mul]
  abel

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
private theorem taylor_partition_times
    (π : List ℝ≥0) (hnil : π ≠ []) (hs : π.Pairwise (· ≤ ·))
    {T : ℝ≥0} (hm : ∀ s ∈ π, s ≤ T) :
    ∃ t : ℕ → Set.Iic T, Monotone t ∧
      (∀ B : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ, ∀ j ω,
        eulerProd B (π.take (j + 2)) ω =
          (1 + (B (t (j + 1)) ω - B (t j) ω)) * eulerProd B (π.take (j + 1)) ω) ∧
      (∀ B B' : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ, ∀ j ω,
        eulerProdDeriv B B' (π.take (j + 2)) ω =
          (1 + (B (t (j + 1)) ω - B (t j) ω)) * eulerProdDeriv B B' (π.take (j + 1)) ω +
            (B' (t (j + 1)) ω - B' (t j) ω) * eulerProd B (π.take (j + 1)) ω) := by
  obtain ⟨t, ht, hstep⟩ := exists_inhom_partition_times (d := n + n) (Ω := Ω) hnil hs hm
  have H (B B' : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) j ω :
      let a := B (t (j + 1)) ω - B (t j) ω
      let d := B' (t (j + 1)) ω - B' (t j) ω
      Matrix.fromBlocks (eulerProd B (π.take (j + 2)) ω) 0
          (eulerProdDeriv B B' (π.take (j + 2)) ω) (eulerProd B (π.take (j + 2)) ω) =
        Matrix.fromBlocks (1 + a) 0 d (1 + a) *
          Matrix.fromBlocks (eulerProd B (π.take (j + 1)) ω) 0
            (eulerProdDeriv B B' (π.take (j + 1)) ω) (eulerProd B (π.take (j + 1)) ω) := by
    have H := hstep (blockDriver B B') j ω
    rw [eulerProd_block_eq, eulerProd_block_eq] at H
    have hΔ : 1 + (blockDriver B B' (t (j + 1)) ω - blockDriver B B' (t j) ω) =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (1 + (B (t (j + 1)) ω - B (t j) ω)) 0
            (B' (t (j + 1)) ω - B' (t j) ω) (1 + (B (t (j + 1)) ω - B (t j) ω))) := by
      simpa only [eulerProd_cons_cons, eulerProd_singleton, eulerProdDeriv, one_mul, zero_mul,
        zero_add] using eulerProd_block_eq B B' [t j, t (j + 1)] ω
    rw [hΔ, ← Matrix.coe_reindexRingEquiv, ← map_mul] at H
    exact (Matrix.reindexRingEquiv ℝ finSumFinEquiv).injective H
  refine ⟨t, ht, fun B j ω => ?_, fun B B' j ω => ?_⟩
  · simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, Matrix.zero_mul, add_zero]
      using congrArg Matrix.toBlocks₁₁ (H B B j ω)
  · simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁, add_comm]
      using congrArg Matrix.toBlocks₂₁ (H B B' j ω)

private theorem taylor_memLp_norm [IsFiniteMeasure P] {U : Ω → Matrix (Fin n) (Fin n) ℝ} (hm : Measurable U)
    {q : ℝ} (hq : 2 ≤ q) (hU : ∀ i j, MemLp (fun ω => U ω i j) (ENNReal.ofReal q) P) :
    MemLp (fun ω => frobNorm (U ω)) (ENNReal.ofReal q) P := by
  have hq0 : 0 < q := by linarith
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => frobNorm A) := by
    simpa only [Real.rpow_one] using continuous_frobNorm_rpow (d := n) (q := 1) zero_le_one
  refine (integrable_norm_rpow_iff (hc.measurable.aestronglyMeasurable.comp_aemeasurable hm.aemeasurable)
    (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top).mp ?_
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (frobNorm_nonneg _)] using
    integrable_frobNorm_rpow_of_entries hq hm.aemeasurable (fun i j => by
      simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using (hU i j).integrable_norm_rpow')

/-- Discrete Taylor estimate for three coupled drivers, with the third driver the spatial
derivative. The variance scales of the Taylor error and the scaled derivative drive the two
forcing terms. The spatial difference bound is used on the earlier prefixes of the grid. -/
theorem integral_frobNorm_rpow_eulerProd_taylor_le {q : ℝ} (hq : 2 ≤ q)
    (T : ℝ≥0) (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : Fin 3 → ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)
        (Sig : Fin 3 → ℝ → Fin n → Fin n → Fin n → Fin n → ℝ)
        (h : ℝ) (π : List ℝ≥0)
        (K' : ℝ) (Sig' : ℝ → Fin (n + n) → Fin (n + n) → Fin (n + n) → Fin (n + n) → ℝ),
      (∀ a, IsEulerDriver P T K (B a) (Sig a)) →
      IsEulerDriver P T K' (blockDriver (B 0) (B 2)) Sig' →
      IsGaussianProcess (E := Fin 3 → Fin n → Fin n → ℝ) (fun t ω a => B a t ω) P →
      HasIndepIncrements (fun t ω a => B a t ω) P →
      π.Pairwise (· ≤ ·) → (∀ τ ∈ π, τ ≤ T) →
      (∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ i j,
        (∫ ω, (((B 1 t ω - B 1 s ω) - (B 0 t ω - B 0 s ω) -
          h • (B 2 t ω - B 2 s ω)) i j) ^ 2 ∂P) ≤ K * h ^ 4 * (t - s)) →
      (∀ r : ℕ, (∫ ω, frobNorm (eulerProd (B 1) (π.take r) ω -
        eulerProd (B 0) (π.take r) ω) ^ q ∂P) ≤ J * |h| ^ q) →
      Integrable (fun ω => frobNorm (eulerProd (B 1) π ω - eulerProd (B 0) π ω -
        h • eulerProdDeriv (B 0) (B 2) π ω) ^ q) P ∧
      (∫ ω, frobNorm (eulerProd (B 1) π ω - eulerProd (B 0) π ω -
        h • eulerProdDeriv (B 0) (B 2) π ω) ^ q ∂P) ≤ C * |h| ^ (2 * q) := by
  classical
  have hq0 : 0 < q := by linarith
  have : MeasurableSub₂ (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin n → Fin n → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨C, hC⟩ := integral_frobNorm_rpow_inhom_le (d := n) hq K T 2
  let c := max C 1
  let Umax := c * (Real.sqrt n) ^ q
  have hc : 0 ≤ c := zero_le_one.trans (le_max_right _ _)
  have hUmax : 0 ≤ Umax := by positivity
  refine ⟨c * (Real.sqrt K) ^ q * (Umax + J), by positivity, ?_⟩
  intro B Sig h π K' Sig' hB hBlock hg hind hs hπ hr hdiff
  have := (hB 0).isProbabilityMeasure
  have heval (ω i j) : eulerProdDeriv (B 0) (B 2) π ω i j =
      eulerProd (blockDriver (B 0) (B 2)) π ω
        (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) := by
    rw [eulerProd_block_eq]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₁]
  have hi (i j) : MemLp (fun ω => (eulerProd (B 1) π ω - eulerProd (B 0) π ω -
      h • eulerProdDeriv (B 0) (B 2) π ω) i j) (ENNReal.ofReal q) P := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, heval]
    exact (((hB 1).memLp_eulerProd hπ i j ENNReal.ofReal_ne_top).sub
      ((hB 0).memLp_eulerProd hπ i j ENNReal.ofReal_ne_top)).sub
        ((hBlock.memLp_eulerProd hπ _ _ ENNReal.ofReal_ne_top).const_mul h)
  have hInt : Integrable (fun ω => frobNorm (eulerProd (B 1) π ω - eulerProd (B 0) π ω -
      h • eulerProdDeriv (B 0) (B 2) π ω) ^ q) P := by
    refine integrable_frobNorm_rpow_of_entries hq (.of_eval fun i => .of_eval fun j =>
      (hi i j).aemeasurable) fun i j => ?_
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using (hi i j).integrable_norm_rpow'
  refine ⟨hInt, ?_⟩
  by_cases hn : π = []
  · subst π
    simpa [eulerProd, eulerProdDeriv, frobNorm, frob, Real.zero_rpow hq0.ne'] using
      (show 0 ≤ (c * (Real.sqrt K) ^ q * (Umax + J)) * |h| ^ (2 * q) from by positivity)
  obtain ⟨t, ht, hprod, hder⟩ := taylor_partition_times (n := n) (Ω := Ω) π hn hs hπ
  let Δ := fun j => ((t (j + 1) : ℝ≥0) : ℝ) - (t j : ℝ≥0)
  have hΔ (j) : 0 ≤ Δ j := sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Nat.le_succ j)))
  have htelescope (r : ℕ) : ∑ j ∈ Finset.range r, Δ j = ((t r : ℝ≥0) : ℝ) - (t 0 : ℝ≥0) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; dsimp [Δ]; ring
  have hT (r) : (∑ j ∈ Finset.range r, Δ j) ≤ (T : ℝ) :=
    (htelescope r).trans_le ((sub_le_self _ (t 0).1.coe_nonneg).trans (NNReal.coe_le_coe.mpr (t r).2))
  let G := fun j ω a => B a (t (j + 1)) ω - B a (t j) ω
  have hmG (j) : Measurable (G j) :=
    Measurable.of_eval fun a => ((hB a).measurable _).sub ((hB a).measurable _)
  let 𝓕 := inhomIncrementFiltration G hmG
  have hiG : iIndepFun G P := hind.nat (fun _ _ hij => ht hij)
  have hgG (j) : HasGaussianLaw (G j) P :=
    hg.hasGaussianLaw_fun_sub (s := (t (j + 1) : ℝ≥0)) (t := (t j : ℝ≥0))
  let p := fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin n → Fin n → ℝ) a
  let F (a : Fin 3) := (p a).prod (ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then p 1 - p 0 - h • p 2 else h • p 2)
  let A (a : Fin 3) (j : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ := (F a (G j ω)).1
  let D (j : ℕ) (i : Fin 2) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ := (F 0 (G j ω)).2 i
  have hA (a j ω) : A a j ω = G j ω a := rfl
  have hD₀ (j ω) : D j 0 ω = G j ω 1 - G j ω 0 - h • G j ω 2 := rfl
  have hD₁ (j ω) : D j 1 ω = h • G j ω 2 := rfl
  have hmF (a) : Measurable (F a) := by
    apply (measurable_pi_apply a).prodMk
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact ((measurable_pi_apply (1 : Fin 3)).sub (measurable_pi_apply 0)).sub
        ((measurable_pi_apply (2 : Fin 3)).const_smul h)
    · exact (measurable_pi_apply (2 : Fin 3)).const_smul h
  have hgAD (a j) : HasGaussianLaw (fun ω => (A a j ω, fun i => D j i ω)) P :=
    (hgG j).map_fun (F a)
  have hiAD (a j) : Indep (MeasurableSpace.comap
      (fun ω => (A a j ω, fun i => D j i ω)) inferInstance) (𝓕 j) P :=
    indep_of_indep_of_le_left (indep_inhomIncrementFiltration hmG hiG j)
      ((hmF a).comp (comap_measurable (G j))).comap_le
  have hmAD (a j) : Measurable[𝓕 (j + 1)] (fun ω => (A a j ω, fun i => D j i ω)) :=
    (hmF a).comp (measurable_inhomIncrementFiltration_succ G hmG j)
  have hcA (a j i l) : ∫ ω, A a j ω i l ∂P = 0 :=
    (hB a).integral_increment (t j).2 (t (j + 1)).2 i l
  have hcD (j i k l) : ∫ ω, D j i ω k l ∂P = 0 := by
    have hi (a) : Integrable (fun ω => G j ω a k l) P :=
      ((hB a).memLp_increment (t j).2 (t (j + 1)).2 k l ENNReal.one_ne_top).integrable le_rfl
    fin_cases i
    · change (∫ ω, D j 0 ω k l ∂P) = 0
      simp only [hD₀, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum : (∫ ω, G j ω 1 k l - G j ω 0 k l - h * G j ω 2 k l ∂P) =
          (∫ ω, G j ω 1 k l - G j ω 0 k l ∂P) - ∫ ω, h * G j ω 2 k l ∂P :=
        integral_sub ((hi 1).sub (hi 0)) ((hi 2).const_mul h)
      rw [hsum, integral_sub (hi 1) (hi 0), integral_const_mul]
      simp only [← hA, hcA, mul_zero, sub_zero]
    · change (∫ ω, D j 1 ω k l ∂P) = 0
      simp only [hD₁, Matrix.smul_apply, smul_eq_mul, integral_const_mul, ← hA, hcA, mul_zero]
  have hvA (a j i l) : (∫ ω, A a j ω i l ^ 2 ∂P) ≤ K * Δ j := by
    simp only [hA, G, pow_two]
    exact (le_abs_self _).trans ((hB a).abs_integral_increment_mul_le
      (ht (Nat.le_succ j)) (t (j + 1)).2 i l i l)
  let ε : Fin 2 → ℝ := fun i => if i = 0 then Real.sqrt K * h ^ 2 else Real.sqrt K * h
  have hvD (j i k l) : (∫ ω, D j i ω k l ^ 2 ∂P) ≤ ε i ^ 2 * Δ j := by
    fin_cases i
    · change (∫ ω, D j 0 ω k l ^ 2 ∂P) ≤ (Real.sqrt K * h ^ 2) ^ 2 * Δ j
      rw [mul_pow, Real.sq_sqrt hK, ← pow_mul]
      exact hr _ _ (ht (Nat.le_succ j)) (t (j + 1)).2 k l
    · change (∫ ω, D j 1 ω k l ^ 2 ∂P) ≤ (Real.sqrt K * h) ^ 2 * Δ j
      simp only [hD₁, Matrix.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
      rw [Real.sq_sqrt hK, mul_comm K, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hvA 2 j k l) (sq_nonneg h)
  let U := fun a j => eulerProd (B a) (π.take (j + 1))
  let V := fun j ω => U 1 j ω - U 0 j ω
  let R := fun j ω => V j ω - h • eulerProdDeriv (B 0) (B 2) (π.take (j + 1)) ω
  have hpfx : π.take 1 = [getElem π 0 (List.length_pos_iff.mpr hn)] := by
    simpa only [List.take_zero, List.nil_append] using
      List.take_succ_eq_append_getElem (List.length_pos_iff.mpr hn)
  have hu0 (a) : U a 0 = fun _ => 1 := by funext ω; simp [U, hpfx]
  have hr0 : R 0 = fun _ => 0 := by funext ω; simp [R, V, hu0, hpfx, eulerProdDeriv]
  have hu (a j ω) : U a (j + 1) ω = (1 + A a j ω) * U a j ω := hprod (B a) j ω
  have hmU (a j) : Measurable[𝓕 j] (U a j) := by
    induction j with
    | zero => rw [hu0]; exact measurable_const
    | succ j ih =>
      rw [funext (hu a j)]
      exact ((hmAD a j).fst.const_add _).mul (ih.mono (𝓕.mono (Nat.le_succ j)) le_rfl)
  have hlp (a j i l) : MemLp (fun ω => U a j ω i l) (ENNReal.ofReal q) P :=
    (hB a).memLp_eulerProd (fun _ ht => hπ _ (List.mem_of_mem_take ht)) i l ENNReal.ofReal_ne_top
  have hlpU (a j) : MemLp (fun ω => frobNorm (U a j ω)) (ENNReal.ofReal q) P :=
    taylor_memLp_norm ((hmU a j).mono (𝓕.le _) le_rfl) hq (hlp a j)
  have hz : frobNorm (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [frobNorm, frob]
  have huq (j) : (∫ ω, frobNorm (U 1 j ω) ^ q ∂P) ≤ Umax := by
    have hh := hC P 𝓕 Δ j (A 1) D (fun _ _ _ => 0) (U 1) ε hΔ (hT j)
      (hgAD 1) (hcA 1) hcD (hiAD 1) (hmAD 1) (hvA 1) hvD
      (fun _ _ => measurable_const) (fun _ _ => memLp_const _)
      (hmU 1 0) (hlpU 1 0) (by intro j ω; simp only [hu, mul_zero, Finset.sum_const_zero, add_zero])
    have hsup0 : (⨆ k ∈ Finset.range j, (0 : ℝ)) = 0 := by
      have hh := inhom_finset_iSup_bounds (Finset.range j) (fun _ => (0 : ℝ)) (fun _ => le_rfl)
      exact le_antisymm (hh.2.2 0 le_rfl fun _ _ => le_rfl) hh.1
    simp only [hu0, frobNorm_one_eq, hz, Real.zero_rpow hq0.ne', integral_zero, hsup0,
      mul_zero, Finset.sum_const_zero, add_zero, integral_const, probReal_univ, one_smul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let W := fun j (a : Fin 2) => if a = 0 then U 1 j else V j
  have hmW (j a) : Measurable[𝓕 j] (W j a) := by
    fin_cases a
    · exact hmU 1 j
    · exact (hmU 1 j).sub (hmU 0 j)
  have hiW (j a) : MemLp (fun ω => frobNorm (W j a ω)) (ENNReal.ofReal q) P := by
    fin_cases a
    · exact hlpU 1 j
    · exact taylor_memLp_norm ((hmW j 1).mono (𝓕.le _) le_rfl) hq
        (fun i l => (hlp 1 j i l).sub (hlp 0 j i l))
  have hrec (j ω) : R (j + 1) ω =
      (1 + A 0 j ω) * R j ω + ∑ a, D j a ω * W j a ω := by
    have hsmul : h • eulerProdDeriv (B 0) (B 2) (π.take (j + 2)) ω =
        (1 + G j ω 0) * (h • eulerProdDeriv (B 0) (B 2) (π.take (j + 1)) ω) +
          (h • G j ω 2) * U 0 j ω := by
      rw [hder (B 0) (B 2), smul_add, mul_smul_comm, smul_mul_assoc]
    simp only [Fin.sum_univ_two, W, Fin.isValue, ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      R, V, hA, hD₀, hD₁]
    rw [hu 1, hu 0, hA, hA, hsmul, taylor_step, add_assoc]
  let N := π.length - 1
  have hb := hC P 𝓕 Δ N (A 0) D W R ε hΔ (hT N)
    (hgAD 0) (hcA 0) hcD (hiAD 0) (hmAD 0) (hvA 0) hvD hmW hiW
    (by rw [hr0]; exact measurable_const) (by rw [hr0]; exact memLp_const _) hrec
  let S := fun a : Fin 2 => ⨆ j ∈ Finset.range N, ∫ ω, frobNorm (W j a ω) ^ q ∂P
  have hS (a) := inhom_finset_iSup_bounds (Finset.range N)
    (fun j => ∫ ω, frobNorm (W j a ω) ^ q ∂P)
    (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
  have hS₀ : S 0 ≤ Umax := (hS 0).2.2 Umax hUmax (fun j _ => huq j)
  have hS₁ : S 1 ≤ J * |h| ^ q := (hS 1).2.2 _ (by positivity) (fun j _ => hdiff (j + 1))
  have hlast : π.take (N + 1) = π := List.take_of_length_le (by dsimp [N]; omega)
  rw [← hlast]
  change (∫ ω, frobNorm (R N ω) ^ q ∂P) ≤ _
  simp only [hr0, hz, Real.zero_rpow hq0.ne', integral_zero, zero_add, Fin.sum_univ_two] at hb
  calc
    _ ≤ C * (|ε 0| ^ q * S 0 + |ε 1| ^ q * S 1) := hb
    _ ≤ c * (|ε 0| ^ q * Umax + |ε 1| ^ q * (J * |h| ^ q)) :=
      mul_le_mul (le_max_left _ _) (add_le_add
        (mul_le_mul_of_nonneg_left hS₀ (by positivity)) (mul_le_mul_of_nonneg_left hS₁ (by positivity)))
        (add_nonneg (mul_nonneg (by positivity) (hS 0).1) (mul_nonneg (by positivity) (hS 1).1)) hc
    _ = _ := by
      have hh : |h| ^ (2 * q) = |h| ^ q * |h| ^ q := by
        rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hq0.le hq0.le]
      have hp : |h ^ 2| ^ q = |h| ^ (2 * q) := by
        rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      simp only [ε, Fin.isValue, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg K), Real.mul_rpow (Real.sqrt_nonneg K) (abs_nonneg _), hp, hh]
      ring

end MatrixChaos.Smooth
