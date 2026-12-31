module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.Moments.Mean
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.EulerInhom.CoupledSupport
import MatrixChaos.Common.EulerInhom.Recursion
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Abel

/-! # Coupled Euler products

The discrete time bound includes the accumulated variance of the difference driver.
Independent increments make this part telescope, so the estimate uses a variance bound
from the origin, without a bound on the density of the difference covariance.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B B' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig Sig' : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Λ : ℝ≥0} {C₀ : ℝ}

private theorem inhom_sum_range_increments (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (f (k + 1) - f k)) = f N - f 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private theorem inhom_clock (h : IsEulerDriver P Λ C₀ B Sig)
    (h' : IsEulerDriver P Λ C₀ B' Sig')
    (hind : HasIndepIncrements (fun τ : Set.Iic Λ => fun ω => (B τ ω, B' τ ω)) P)
    (t : ℕ → Set.Iic Λ) (ht : Monotone t) (ε : ℝ)
    (hε : ∀ τ ≤ Λ, ∀ i j, ∫ ω, (B τ ω - B' τ ω) i j ^ 2 ∂P ≤ ε ^ 2 * τ) :
    ∃ Δ : ℕ → ℝ, (∀ k, ((t (k + 1) : ℝ≥0) : ℝ) - (t k : ℝ≥0) ≤ Δ k) ∧
      (∀ N, ∑ k ∈ Finset.range N, Δ k ≤ (Λ : ℝ) + (d : ℝ) ^ 2 * Λ) ∧
      ∀ k i j, (∫ ω, ((B (t (k + 1)) ω - B (t k) ω) i j -
        (B' (t (k + 1)) ω - B' (t k) ω) i j) ^ 2 ∂P) ≤ ε ^ 2 * Δ k := by
  let v := fun k (i j : Fin d) => ∫ ω, (B (t k) ω - B' (t k) ω) i j ^ 2 ∂P
  let V := fun k => ∑ i, ∑ j, v k i j
  let f := fun k => ((t k : ℝ≥0) : ℝ) + V k / ε ^ 2
  have hv (k i j) : 0 ≤ v k i j := integral_nonneg fun _ => sq_nonneg _
  have hV (k) : 0 ≤ V k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hv k i j
  have hd (k i j) := integral_sq_sub_increment_eq_sub h h' hind
    (ht (Nat.le_succ k)) (t (k + 1)).2 i j
  have hdiff (k i j) : 0 ≤ v (k + 1) i j - v k i j := by
    rw [← hd k i j]
    exact integral_nonneg fun _ => sq_nonneg _
  have he (k) : V (k + 1) - V k = ∑ i, ∑ j, (v (k + 1) i j - v k i j) := by
    simp only [V, Finset.sum_sub_distrib]
  have hmono (k) : 0 ≤ V (k + 1) - V k := by
    rw [he]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hdiff k i j
  have hfv (k) : V k ≤ (d : ℝ) ^ 2 * (ε ^ 2 * (t k : ℝ≥0)) := by
    calc
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ε ^ 2 * (t k : ℝ≥0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hε _ (t k).2 i j
      _ = _ := by simp [pow_two, mul_assoc]
  have hquot (k) : V k / ε ^ 2 ≤ (d : ℝ) ^ 2 * (t k : ℝ≥0) := by
    by_cases hz : ε = 0
    · simp [hz]
      positivity
    · refine (div_le_iff₀ (sq_pos_of_ne_zero hz)).2 ?_
      simpa only [mul_assoc, mul_comm (((t k : ℝ≥0) : ℝ))] using hfv k
  let Δ := fun k => f (k + 1) - f k
  have hΔ (k) : Δ k = ((t (k + 1) : ℝ≥0) : ℝ) - (t k : ℝ≥0) +
      (V (k + 1) - V k) / ε ^ 2 := by
    dsimp only [Δ, f]
    rw [sub_div]
    ring
  refine ⟨Δ, ?_, ?_, ?_⟩
  · intro k
    rw [hΔ]
    exact le_add_of_nonneg_right (div_nonneg (hmono _) (sq_nonneg _))
  · intro N
    change (∑ k ∈ Finset.range N, (f (k + 1) - f k)) ≤ _
    rw [inhom_sum_range_increments]
    have h₀ : 0 ≤ f 0 := add_nonneg (t 0).1.coe_nonneg (div_nonneg (hV _) (sq_nonneg _))
    exact (sub_le_self _ h₀).trans (add_le_add (NNReal.coe_le_coe.mpr (t N).2)
      ((hquot N).trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (t N).2) (sq_nonneg _))))
  · intro k i j
    rw [hd k i j]
    change v (k + 1) i j - v k i j ≤ ε ^ 2 * Δ k
    by_cases hz : ε = 0
    · have hzero : v (k + 1) i j ≤ 0 := by simpa [v, hz] using hε _ (t (k + 1)).2 i j
      simpa only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
        (sub_le_self _ (hv k i j)).trans hzero
    · have hs : v (k + 1) i j - v k i j ≤ V (k + 1) - V k := by
        rw [he]
        exact (Finset.single_le_sum (f := fun l => v (k + 1) i l - v k i l)
          (fun l _ => hdiff k i l) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun l => ∑ l', (v (k + 1) l l' - v k l l'))
            (fun l _ => Finset.sum_nonneg fun l' _ => hdiff k l l') (Finset.mem_univ i))
      refine hs.trans ?_
      rw [hΔ, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hz)]
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Nat.le_succ k)))))

private theorem inhom_gaussian_pair_transform
    {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (swap : Bool) :
    HasGaussianLaw (fun ω => ((if swap then Y ω else X ω), fun _ : Fin 1 => X ω - Y ω)) P := by
  let l := ContinuousLinearMap.fst ℝ (Fin d → Fin d → ℝ) (Fin d → Fin d → ℝ)
  let r := ContinuousLinearMap.snd ℝ (Fin d → Fin d → ℝ) (Fin d → Fin d → ℝ)
  let F := (if swap then r else l).prod (ContinuousLinearMap.pi fun _ : Fin 1 => l - r)
  have hg : HasGaussianLaw (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
      (fun ω => (X ω, Y ω)) P := h
  cases swap
  · exact hg.map_fun F
  · exact hg.map_fun F

private theorem inhom_memLp_prod (h : IsEulerDriver P Λ C₀ B Sig)
    {q : ℝ} (hq : 2 ≤ q) {π : List ℝ≥0} (hπ : ∀ τ ∈ π, τ ≤ Λ) :
    MemLp (fun ω => frobNorm (eulerProd B π ω)) (ENNReal.ofReal q) P := by
  have := h.isProbabilityMeasure
  have hq0 : 0 < q := by linarith
  have hm : AEMeasurable (eulerProd B π) P := (h.measurable_eulerProd π).aemeasurable
  have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => frobNorm A) := by
    simpa only [Real.rpow_one] using continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one
  have hmf := hc.measurable.aestronglyMeasurable.comp_aemeasurable hm
  refine (integrable_norm_rpow_iff hmf (ENNReal.ofReal_ne_zero_iff.mpr hq0)
    ENNReal.ofReal_ne_top).mp ?_
  have hi (i j : Fin d) : Integrable (fun ω => |eulerProd B π ω i j| ^ q) P := by
    simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
      (h.memLp_eulerProd hπ i j (p := ENNReal.ofReal q) ENNReal.ofReal_ne_top).integrable_norm_rpow'
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal hq0.le,
    Real.norm_of_nonneg (frobNorm_nonneg _)] using
    integrable_frobNorm_rpow_of_entries hq hm hi

private theorem inhom_sub_step {R : Type*} [Ring R] (a b x y : R) :
    (1 + a) * x - (1 + b) * y = (1 + a) * (x - y) + (a - b) * y := by
  simp only [mul_sub, sub_mul, add_mul, one_mul]
  abel

/-- Coupled Euler products on the same sorted list have a difference moment controlled by the
variance scale of the difference of the drivers. -/
theorem integral_frobNorm_rpow_eulerProd_sub_le {q : ℝ} (hq : 2 ≤ q) (C₀ : ℝ) (Λ : ℝ≥0) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (B B' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
      (Sig Sig' : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ) (π : List ℝ≥0) (ε : ℝ),
      IsEulerDriver P Λ C₀ B Sig → IsEulerDriver P Λ C₀ B' Sig' →
      IsGaussianProcess (fun τ : Set.Iic Λ => fun ω => (B τ ω, B' τ ω)) P →
      HasIndepIncrements (fun τ : Set.Iic Λ => fun ω => (B τ ω, B' τ ω)) P →
      (∀ τ ≤ Λ, ∀ i j, ∫ ω, (B τ ω - B' τ ω) i j ^ 2 ∂P ≤ ε ^ 2 * τ) →
      π.Pairwise (· ≤ ·) → (∀ τ ∈ π, τ ≤ Λ) →
      ∫ ω, frobNorm (eulerProd B π ω - eulerProd B' π ω) ^ q ∂P ≤ C * |ε| ^ q := by
  classical
  have hq0 : 0 < q := by linarith
  let K := max C₀ 0
  let T := (Λ : ℝ) + (d : ℝ) ^ 2 * Λ
  obtain ⟨C, hC⟩ := integral_frobNorm_rpow_inhom_le (d := d) hq K T 1
  let c := max C 1
  let b := c * (Real.sqrt d) ^ q
  have hc : 0 ≤ c := zero_le_one.trans (le_max_right _ _)
  have hb : 0 ≤ b := mul_nonneg hc (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨c * b, ?_⟩
  intro Ω _ P B B' Sig Sig' π ε h h' hGauss hind hε hs hπ
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  by_cases hnil : π = []
  · subst π
    simpa only [eulerProd, List.tail_nil, List.zip_nil_left, List.reverse_nil, List.map_nil,
      List.prod_nil, sub_self, frobNorm, frob, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, Real.sqrt_zero, Real.zero_rpow hq0.ne', integral_zero] using
      mul_nonneg (mul_nonneg hc hb) (Real.rpow_nonneg (abs_nonneg ε) q)
  obtain ⟨t, ht, hprod⟩ := exists_inhom_partition_times (Ω := Ω) hnil hs hπ
  obtain ⟨Δ, hΔ, hT, hvD⟩ := inhom_clock h h' hind t ht ε hε
  let G := fun k ω => (B (t (k + 1)) ω - B (t k) ω, B' (t (k + 1)) ω - B' (t k) ω)
  have hmG (k) : Measurable (G k) :=
    ((h.measurable _).fun_sub (h.measurable _)).prodMk ((h'.measurable _).fun_sub (h'.measurable _))
  have hgG (k) : HasGaussianLaw (G k) P := by
    have hg : IsGaussianProcess (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
        (fun τ : Set.Iic Λ => fun ω => (B τ ω, B' τ ω)) P := hGauss
    exact hg.hasGaussianLaw_fun_sub (s := t (k + 1)) (t := t k)
  have hiG : iIndepFun G P := hind.nat ht
  let 𝓕 := inhomIncrementFiltration G hmG
  let A := fun (swap : Bool) k ω => if swap then (G k ω).2 else (G k ω).1
  let D := fun k (_ : Fin 1) ω => (G k ω).1 - (G k ω).2
  let F := fun (swap : Bool) (x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) =>
    (if swap then x.2 else x.1, fun _ : Fin 1 => x.1 - x.2)
  have hmF (swap) : Measurable (F swap) := by
    cases swap
    · exact measurable_fst.prodMk (Measurable.of_eval fun _ => measurable_fst.fun_sub measurable_snd)
    · exact measurable_snd.prodMk (Measurable.of_eval fun _ => measurable_fst.fun_sub measurable_snd)
  have hgAD (swap k) : HasGaussianLaw (fun ω => (A swap k ω, fun n => D k n ω)) P :=
    inhom_gaussian_pair_transform (hgG k) swap
  have hmAD (swap k) : Measurable[𝓕 (k + 1)] (fun ω => (A swap k ω, fun n => D k n ω)) :=
    (hmF swap).comp (measurable_inhomIncrementFiltration_succ G hmG k)
  have hiAD (swap k) :
      Indep (MeasurableSpace.comap (fun ω => (A swap k ω, fun n => D k n ω)) inferInstance) (𝓕 k) P := by
    exact indep_of_indep_of_le_left (indep_inhomIncrementFiltration hmG hiG k)
      ((hmF swap).comp (comap_measurable (G k))).comap_le
  have hΔ0 (k) : 0 ≤ Δ k :=
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Nat.le_succ k)))).trans (hΔ k)
  have hAc (swap k i j) : ∫ ω, A swap k ω i j ∂P = 0 := by
    cases swap
    · exact h.integral_increment (t k).2 (t (k + 1)).2 i j
    · exact h'.integral_increment (t k).2 (t (k + 1)).2 i j
  have hDc (k n i j) : ∫ ω, D k n ω i j ∂P = 0 := by
    change (∫ ω, (G k ω).1 i j - (G k ω).2 i j ∂P) = 0
    rw [integral_sub ((h.memLp_increment (t k).2 (t (k + 1)).2 i j ENNReal.one_ne_top).integrable le_rfl)
      ((h'.memLp_increment (t k).2 (t (k + 1)).2 i j ENNReal.one_ne_top).integrable le_rfl)]
    exact sub_eq_zero.mpr ((hAc false k i j).trans (hAc true k i j).symm)
  have hvA (swap k i j) : ∫ ω, A swap k ω i j ^ 2 ∂P ≤ K * Δ k := by
    have hK : 0 ≤ K := le_max_right _ _
    have hle : C₀ * (((t (k + 1) : ℝ≥0) : ℝ) - (t k : ℝ≥0)) ≤ K * Δ k :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (ht (Nat.le_succ k))))).trans
        (mul_le_mul_of_nonneg_left (hΔ k) hK)
    cases swap
    · simp only [A, G, Bool.false_eq_true, ite_false, pow_two]
      exact (le_abs_self _).trans ((h.abs_integral_increment_mul_le (ht (Nat.le_succ k))
        (t (k + 1)).2 i j i j).trans hle)
    · simp only [A, G, ite_true, pow_two]
      exact (le_abs_self _).trans ((h'.abs_integral_increment_mul_le (ht (Nat.le_succ k))
        (t (k + 1)).2 i j i j).trans hle)
  let U := fun k => eulerProd B' (π.take (k + 1))
  let Z := fun k ω => eulerProd B (π.take (k + 1)) ω - U k ω
  let N := π.length - 1
  have hprefix : π.take 1 = [getElem π 0 (List.length_pos_iff.mpr hnil)] := by
    simpa only [List.take_zero, List.nil_append] using
      List.take_succ_eq_append_getElem (List.length_pos_iff.mpr hnil)
  have hU₀ : U 0 = fun _ => 1 := by funext ω; simp [U, hprefix]
  have hZ₀ : Z 0 = fun _ => 0 := by funext ω; simp [Z, hprefix, hU₀]
  have hU (k ω) : U (k + 1) ω = (1 + A true k ω) * U k ω := hprod B' k ω
  have hmU (k) : Measurable[𝓕 k] (U k) := by
    induction k with
    | zero => rw [hU₀]; exact measurable_const
    | succ k ih =>
      rw [funext (hU k)]
      exact ((hmAD true k).fst.const_add _).mul (ih.mono (𝓕.mono (Nat.le_succ k)) le_rfl)
  have hLpU (k) : MemLp (fun ω => frobNorm (U k ω)) (ENNReal.ofReal q) P :=
    inhom_memLp_prod h' hq fun τ hτ => hπ τ (List.mem_of_mem_take hτ)
  have hzero : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [frobNorm, frob]
  have hUq (k) (hk : k ≤ N) : (∫ ω, frobNorm (U k ω) ^ q ∂P) ≤ b := by
    have hres := hC P 𝓕 Δ k (A true) D (fun _ _ _ => 0) U (fun _ => ε) hΔ0
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun j _ _ => hΔ0 j)).trans (hT N))
      (hgAD true) (hAc true) hDc (hiAD true) (hmAD true) (hvA true)
      (fun j _ i l => hvD j i l) (fun _ _ => measurable_const) (fun _ _ => memLp_const _)
      (hmU 0) (hLpU 0) (fun j ω => by simp [hU])
    have hsup0 : (⨆ j ∈ Finset.range k, (0 : ℝ)) = 0 := by
      have hh := inhom_finset_iSup_bounds (Finset.range k) (fun _ => (0 : ℝ)) (fun _ => le_rfl)
      exact le_antisymm (hh.2.2 0 le_rfl fun _ _ => le_rfl) hh.1
    simp only [hU₀, frobNorm_one_eq, hzero, Real.zero_rpow hq0.ne', integral_zero, hsup0,
      mul_zero, Finset.sum_const_zero, add_zero, integral_const, probReal_univ, one_smul] at hres
    exact hres.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (Real.sqrt_nonneg d) q))
  have hZrec (k ω) : Z (k + 1) ω = (1 + A false k ω) * Z k ω + ∑ n : Fin 1, D k n ω * U k ω := by
    simp only [Z, U, hprod B k, hprod B' k, Fin.sum_univ_one]
    exact inhom_sub_step (G k ω).1 (G k ω).2 _ _
  have hres := hC P 𝓕 Δ N (A false) D (fun k _ => U k) Z (fun _ => ε) hΔ0 (hT N)
    (hgAD false) (hAc false) hDc (hiAD false) (hmAD false) (hvA false)
    (fun j _ i l => hvD j i l) (fun k _ => hmU k) (fun k _ => hLpU k)
    (by rw [hZ₀]; exact measurable_const) (by rw [hZ₀]; exact memLp_const _) hZrec
  simp only [hZ₀, hzero, Real.zero_rpow hq0.ne', integral_zero, zero_add, Fin.sum_univ_one] at hres
  have hsup := inhom_finset_iSup_bounds (Finset.range N) (fun k => ∫ ω, frobNorm (U k ω) ^ q ∂P)
    (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
  have hu := hsup.2.2 b hb fun k hk => hUq k (Nat.le_of_lt (Finset.mem_range.mp hk))
  have hlast : π.take (N + 1) = π := List.take_of_length_le (by dsimp [N]; omega)
  rw [← hlast]
  change (∫ ω, frobNorm (Z N ω) ^ q ∂P) ≤ _
  calc
    _ ≤ C * (|ε| ^ q * ⨆ k ∈ Finset.range N, ∫ ω, frobNorm (U k ω) ^ q ∂P) := hres
    _ ≤ c * (|ε| ^ q * b) := by
      exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hsup.1) hc
    _ = _ := by ring

end MatrixChaos
