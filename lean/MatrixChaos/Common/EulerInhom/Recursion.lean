module

public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.Matrix.MeasurableSpace
import MatrixChaos.Common.EulerInhom.Step
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Product
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # Moment bound for the inhomogeneous Euler recursion

For fixed past data the one-step estimate is integrated against the past law. The resulting
scalar inequality is iterated over the time steps.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite supremum of nonnegative real values dominates each of its terms and is
bounded above by any nonnegative common bound, including for the empty family. -/
theorem inhom_finset_iSup_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    0 ≤ (⨆ i ∈ s, f i) ∧ (∀ i ∈ s, f i ≤ ⨆ j ∈ s, f j) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ i ∈ s, f i ≤ M) → (⨆ i ∈ s, f i) ≤ M := by
  classical
  have hb : BddAbove (Set.range fun i : s => f i) := (Set.finite_range _).bddAbove
  have h0 : 0 ≤ ⨆ i : s, f i := by
    cases isEmpty_or_nonempty s with
    | inl h => rw [iSup_of_empty', Real.sSup_empty]
    | inr h =>
      obtain ⟨i⟩ := h
      exact (hf i).trans (le_ciSup hb i)
  rw [cbiSup_eq_ciSup_subtype hb (by simpa only [Real.sSup_empty] using h0)]
  refine ⟨h0, fun i hi => le_ciSup hb ⟨i, hi⟩, ?_⟩
  intro M hM h
  cases isEmpty_or_nonempty s with
  | inl _ => simpa only [iSup_of_empty', Real.sSup_empty] using hM
  | inr _ => exact ciSup_le fun i => h i i.2

private theorem inhom_integrable_rpow [IsFiniteMeasure P] {q : ℝ} (hq : 0 ≤ q)
    {X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : MemLp (fun ω => frobNorm (X ω)) (ENNReal.ofReal q) P) :
    Integrable (fun ω => frobNorm (X ω) ^ q) P := by
  simpa only [ENNReal.toReal_ofReal hq, Real.norm_of_nonneg (frobNorm_nonneg _)]
    using hX.integrable_norm_rpow'

private theorem inhom_integrate_step [IsProbabilityMeasure P] {q c δ : ℝ} (hq : 0 ≤ q)
    {Z : Ω → Matrix (Fin d) (Fin d) ℝ} {W : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {D : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hmZW : Measurable (fun ω => (Z ω, fun n => W n ω)))
    (hmAD : Measurable (fun ω => (A ω, fun n => D n ω)))
    (hiZ : Integrable (fun ω => frobNorm (Z ω) ^ q) P)
    (hiW : ∀ n, Integrable (fun ω => frobNorm (W n ω) ^ q) P)
    (hind : IndepFun (fun ω => (Z ω, fun n => W n ω)) (fun ω => (A ω, fun n => D n ω)) P)
    (ε : Fin m → ℝ)
    (hstep : ∀ (z : Matrix (Fin d) (Fin d) ℝ) (w : Fin m → Matrix (Fin d) (Fin d) ℝ),
      Integrable (fun ω => frobNorm (z + (A ω * z + ∑ n, D n ω * w n)) ^ q) P ∧
      (∫ ω, frobNorm (z + (A ω * z + ∑ n, D n ω * w n)) ^ q ∂P) ≤ frobNorm z ^ q +
        c * δ * (frobNorm z ^ q + ∑ n, |ε n| ^ q * frobNorm (w n) ^ q)) :
    let V := fun ω => Z ω + (A ω * Z ω + ∑ n, D n ω * W n ω)
    Integrable (fun ω => frobNorm (V ω) ^ q) P ∧
    (∫ ω, frobNorm (V ω) ^ q ∂P) ≤ (∫ ω, frobNorm (Z ω) ^ q ∂P) +
      c * δ * ((∫ ω, frobNorm (Z ω) ^ q ∂P) + ∑ n, |ε n| ^ q *
        ∫ ω, frobNorm (W n ω) ^ q ∂P) := by
  classical
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let φ := fun (x y : Matrix (Fin d) (Fin d) ℝ × (Fin m → Matrix (Fin d) (Fin d) ℝ)) =>
    frobNorm (x.1 + (y.1 * x.1 + ∑ n, y.2 n * x.2 n)) ^ q
  let g := fun (x : Matrix (Fin d) (Fin d) ℝ × (Fin m → Matrix (Fin d) (Fin d) ℝ)) =>
    frobNorm x.1 ^ q + c * δ * (frobNorm x.1 ^ q + ∑ n, |ε n| ^ q * frobNorm (x.2 n) ^ q)
  have hc := (continuous_frobNorm_rpow (d := d) hq).measurable
  have hmφ : Measurable (Function.uncurry φ) := hc.comp
    (measurable_fst.fst.add ((measurable_snd.fst.mul measurable_fst.fst).add
      (Finset.measurable_fun_sum _ fun n _ =>
        ((measurable_pi_apply n).comp measurable_snd.snd).mul
          ((measurable_pi_apply n).comp measurable_fst.snd))))
  have hmg : Measurable g := (hc.comp measurable_fst).add
    (((hc.comp measurable_fst).add (Finset.measurable_fun_sum _ fun n _ =>
      (hc.comp ((measurable_pi_apply n).comp measurable_snd)).const_mul _)).const_mul _)
  have hiTerm (n : Fin m) : Integrable (fun ω => |ε n| ^ q * frobNorm (W n ω) ^ q) P :=
    (hiW n).const_mul _
  have hiSum : Integrable (fun ω => ∑ n, |ε n| ^ q * frobNorm (W n ω) ^ q) P :=
    integrable_finsetSum _ fun n _ => hiTerm n
  have hiG : Integrable (g ∘ fun ω => (Z ω, fun n => W n ω)) P :=
    hiZ.fun_add ((hiZ.fun_add hiSum).const_mul _)
  obtain ⟨hi, hbound⟩ := integrable_integral_le_of_indepFun hmZW hmAD hind hmφ
    (fun _ _ => Real.rpow_nonneg (frobNorm_nonneg _) _) hmg hiG (fun x => hstep x.1 x.2)
  refine ⟨hi, hbound.trans_eq ?_⟩
  change (∫ ω, frobNorm (Z ω) ^ q + c * δ *
    (frobNorm (Z ω) ^ q + ∑ n, |ε n| ^ q * frobNorm (W n ω) ^ q) ∂P) = _
  rw [integral_add hiZ ((hiZ.fun_add hiSum).const_mul (c * δ)), integral_const_mul,
    integral_add hiZ hiSum, integral_finsetSum _ fun n _ => hiTerm n]
  simp_rw [integral_const_mul]

private theorem inhom_gronwall {N : ℕ} {u Δ : ℕ → ℝ} {c M T : ℝ} (hc : 0 ≤ c)
    (hT : ∑ k ∈ Finset.range N, Δ k ≤ T) (hM : 0 ≤ M) (hu : ∀ k, 0 ≤ u k)
    (hstep : ∀ k < N, u (k + 1) ≤ u k + c * Δ k * (u k + M)) :
    u N ≤ Real.exp (c * T) * (u 0 + M) := by
  have h (k : ℕ) (hk : k ≤ N) :
      u k + M ≤ Real.exp (c * ∑ j ∈ Finset.range k, Δ j) * (u 0 + M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnext := hstep k (Nat.lt_of_succ_le hk)
      have hnon := add_nonneg (hu k) hM
      have hexp : 1 + c * Δ k ≤ Real.exp (c * Δ k) := by
        simpa only [add_comm] using Real.add_one_le_exp (c * Δ k)
      calc
        _ ≤ (1 + c * Δ k) * (u k + M) := by
          calc
            _ ≤ u k + c * Δ k * (u k + M) + M := add_le_add_left hnext M
            _ = _ := by ring
        _ ≤ Real.exp (c * Δ k) * (u k + M) := mul_le_mul_of_nonneg_right hexp hnon
        _ ≤ Real.exp (c * Δ k) *
            (Real.exp (c * ∑ j ∈ Finset.range k, Δ j) * (u 0 + M)) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.exp_nonneg _)
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
          congr 2
          ring
  calc
    u N ≤ u N + M := le_add_of_nonneg_right hM
    _ ≤ _ := h N le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp).2 (mul_le_mul_of_nonneg_left hT hc))
      (add_nonneg (hu 0) hM)

/-- Moment bound for an adapted linear Euler recursion with jointly Gaussian centred increments
and inhomogeneous forcing. The absolute values allow either sign for the noise scales. -/
theorem integral_frobNorm_rpow_inhom_le {q : ℝ} (hq : 2 ≤ q) (K T : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (Δ : ℕ → ℝ) (N : ℕ)
      (A : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (D W : ℕ → Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
      (Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (ε : Fin m → ℝ),
      (∀ k, 0 ≤ Δ k) → ∑ k ∈ Finset.range N, Δ k ≤ T →
      (∀ k, HasGaussianLaw (fun ω => (A k ω, fun n => D k n ω)) P) →
      (∀ k i j, ∫ ω, A k ω i j ∂P = 0) → (∀ k n i j, ∫ ω, D k n ω i j ∂P = 0) →
      (∀ k, Indep (MeasurableSpace.comap (fun ω => (A k ω, fun n => D k n ω)) inferInstance) (𝓕 k) P) →
      (∀ k, Measurable[𝓕 (k + 1)] (fun ω => (A k ω, fun n => D k n ω))) →
      (∀ k i j, ∫ ω, A k ω i j ^ 2 ∂P ≤ K * Δ k) →
      (∀ k n i j, ∫ ω, D k n ω i j ^ 2 ∂P ≤ ε n ^ 2 * Δ k) →
      (∀ k n, Measurable[𝓕 k] (W k n)) → (∀ k n, MemLp (fun ω => frobNorm (W k n ω)) (ENNReal.ofReal q) P) →
      Measurable[𝓕 0] (Z 0) → MemLp (fun ω => frobNorm (Z 0 ω)) (ENNReal.ofReal q) P →
      (∀ k ω, Z (k + 1) ω = (1 + A k ω) * Z k ω + ∑ n, D k n ω * W k n ω) →
      ∫ ω, frobNorm (Z N ω) ^ q ∂P ≤ C * (∫ ω, frobNorm (Z 0 ω) ^ q ∂P +
        ∑ n, |ε n| ^ q * ⨆ k ∈ Finset.range N, ∫ ω, frobNorm (W k n ω) ^ q ∂P) := by
  classical
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨c, hc, hfixed⟩ := exists_integral_frobNorm_rpow_inhom_step_le (d := d) (m := m) hq
    (le_max_right K 1) (le_max_right T 1)
  refine ⟨Real.exp (c * T), ?_⟩
  intro Ω _ P _ 𝓕 Δ N A D W Z ε hΔ hT hG hcA hcD hind hmAD hvA hvD hmW hiW hmZ₀ hiZ₀ hrec
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hformula (k : ℕ) (ω : Ω) : Z (k + 1) ω =
      Z k ω + (A k ω * Z k ω + ∑ n, D k n ω * W k n ω) := by
    rw [hrec, add_mul, one_mul, add_assoc]
  have hmZ (k : ℕ) : Measurable[𝓕 k] (Z k) := by
    induction k with
    | zero => exact hmZ₀
    | succ k ih =>
      rw [funext (hformula k)]
      have hle : 𝓕 k ≤ 𝓕 (k + 1) := 𝓕.mono (Nat.le_succ k)
      have hz := ih.mono hle le_rfl
      exact hz.add (((hmAD k).fst.mul hz).add (Finset.measurable_fun_sum _ fun n _ =>
        (((measurable_pi_apply n).comp (hmAD k).snd).mul ((hmW k n).mono hle le_rfl))))
  let u := fun k => ∫ ω, frobNorm (Z k ω) ^ q ∂P
  let v := fun n k => ∫ ω, frobNorm (W k n ω) ^ q ∂P
  let M := ∑ n, |ε n| ^ q * ⨆ k ∈ Finset.range N, v n k
  have hv (n k) : 0 ≤ v n k := integral_nonneg fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _
  have hu (k) : 0 ≤ u k := integral_nonneg fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _
  have hsup (n : Fin m) := inhom_finset_iSup_bounds (Finset.range N) (v n) (hv n)
  have hM : 0 ≤ M := Finset.sum_nonneg fun n _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hsup n).1
  have hstep (k : ℕ) (hk : k < N) (hi : Integrable (fun ω => frobNorm (Z k ω) ^ q) P) :
      Integrable (fun ω => frobNorm (Z (k + 1) ω) ^ q) P ∧
        u (k + 1) ≤ u k + c * Δ k * (u k + M) := by
    have hmX : Measurable[𝓕 k] (fun ω => (Z k ω, fun n => W k n ω)) := by
      let _ : MeasurableSpace Ω := 𝓕 k
      exact (hmZ k).prodMk (Measurable.of_eval (hmW k))
    have hjoint : IndepFun (fun ω => (Z k ω, fun n => W k n ω)) (fun ω => (A k ω, fun n => D k n ω)) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hind k).symm hmX.comap_le
    have hl : Δ k ≤ max T 1 :=
      ((Finset.single_le_sum (f := Δ) (fun j _ => hΔ j) (Finset.mem_range.mpr hk)).trans hT).trans
        (le_max_left _ _)
    have hmA := (hmAD k).mono (𝓕.le _) le_rfl
    have h := inhom_integrate_step hq0 (hmX.mono (𝓕.le k) le_rfl) hmA hi
      (fun n => inhom_integrable_rpow hq0 (hiW k n)) hjoint ε
      (hfixed (hG k) hmA (hcA k) (hcD k) (hΔ k) hl ε
        (fun i j => (hvA k i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΔ k))) (hvD k))
    dsimp only [u]
    simp_rw [hformula k]
    refine ⟨h.1, h.2.trans ?_⟩
    change u k + c * Δ k * (u k + ∑ n, |ε n| ^ q * v n k) ≤ _
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg hc (hΔ k)))
    exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
      ((hsup n).2.1 k (Finset.mem_range.mpr hk)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hiZ (k : ℕ) (hk : k ≤ N) : Integrable (fun ω => frobNorm (Z k ω) ^ q) P := by
    induction k with
    | zero => exact inhom_integrable_rpow hq0 hiZ₀
    | succ k ih =>
      exact (hstep k (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))).1
  exact inhom_gronwall hc hT hM hu fun k hk => (hstep k hk (hiZ k hk.le)).2

end MatrixChaos
