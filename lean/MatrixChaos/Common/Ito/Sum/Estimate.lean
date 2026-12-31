module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Common.Euler.L2.Energy
public import Mathlib.Probability.Process.Filtration
import MatrixChaos.Common.Euler.L2.Block

/-! # Squared energy of predictable matrix sums

Centred increments give orthogonal updates, with the variance rate of the Step-1 driver
in the proof of Proposition 2.5 (06:12).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

open EulerL2 in
/-- The squared-energy bound for a finite sequence of predictable coefficients. The coefficients
may be arbitrary square-integrable random matrices measurable at the left grid time. -/
theorem itoSum_mul_energy_le (hB : IsEulerDriver P Λ C₀ B Sig)
    (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N : ℕ) (hN : τ N ≤ Λ)
    (Z : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hZa : ∀ k < N, Measurable[𝓕 (τ k)] (Z k))
    (hZ₂ : ∀ k < N, ∀ i j, MemLp (fun ω => Z k ω i j) 2 P) :
    (∀ i j, MemLp (fun ω => (∑ k ∈ range N, (B (τ (k + 1)) ω - B (τ k) ω) * Z k ω) i j) 2 P) ∧
    energy P (fun ω => ∑ k ∈ range N, (B (τ (k + 1)) ω - B (τ k) ω) * Z k ω) ≤
      ∑ k ∈ range N, (d : ℝ) ^ 2 * C₀ * ((τ (k + 1) : ℝ) - τ k) * energy P (Z k) := by
  have := hB.isProbabilityMeasure
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  let U (k : ℕ) (ω : Ω) := B (τ (k + 1)) ω - B (τ k) ω
  let S (n : ℕ) (ω : Ω) := ∑ k ∈ range n, U k ω * Z k ω
  change (∀ i j, MemLp (fun ω => S N ω i j) 2 P) ∧ energy P (S N) ≤ _
  have htime {k : ℕ} (hk : k ≤ N) : τ k ≤ Λ := (hτ hk).trans hN
  have hSm {n : ℕ} (hn : n ≤ N) : Measurable[𝓕 (τ n)] (S n) := by
    refine Finset.measurable_sum _ fun k hk => ?_
    have hkn := mem_range.mp hk
    have hks : k + 1 ≤ n := hkn
    have hl := (hBa _ (htime (hks.trans hn))).mono (𝓕.mono (hτ hks)) le_rfl
    have hr := (hBa _ (htime (hkn.le.trans hn))).mono (𝓕.mono (hτ hkn.le)) le_rfl
    have hz := (hZa _ (hkn.trans_le hn)).mono (𝓕.mono (hτ hkn.le)) le_rfl
    refine @Measurable.of_eval _ _ _ (𝓕 (τ n)) _ _ fun i =>
      @Measurable.of_eval _ _ _ (𝓕 (τ n)) _ _ fun j => ?_
    have hentry (i j : Fin d) : Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A i j :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ =>
      ((hentry i l).comp (hl.sub hr)).mul ((hentry l j).comp hz)
  have hstep (n : ℕ) : S (n + 1) = fun ω => S n ω + U n ω * Z n ω :=
    funext fun ω => sum_range_succ _ _
  have hvar {n : ℕ} (hn : n < N) : energy P (U n) ≤
      (d : ℝ) ^ 2 * C₀ * ((τ (n + 1) : ℝ) - τ n) := by
    by_cases hd : d = 0
    · have hU₂ : ∀ i j, MemLp (fun ω => U n ω i j) 2 P := fun i j =>
        hB.memLp_increment (htime hn.le) (htime hn) i j ENNReal.ofNat_ne_top
      rw [energy_eq_sum hU₂]
      subst d
      simp
    have i : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    have hC : 0 ≤ C₀ := (abs_nonneg _).trans (hB.sig_bound 0 ⟨le_rfl, Λ.coe_nonneg⟩ i i i i)
    simpa only [varianceRate, max_eq_left hC] using energy_increment_le hB (hτ n.le_succ) (htime hn)
  suffices ∀ n ≤ N,
      (∀ i j, MemLp (fun ω => S n ω i j) 2 P) ∧ energy P (S n) ≤
        ∑ k ∈ range n, (d : ℝ) ^ 2 * C₀ * ((τ (k + 1) : ℝ) - τ k) * energy P (Z k) from
    this N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : ∀ i j, MemLp (fun ω => S 0 ω i j) 2 P := fun i j => by
      simpa only [S, range_zero, sum_empty, Matrix.zero_apply] using
        (memLp_const (μ := P) (p := 2) (0 : ℝ))
    exact ⟨h0, by rw [energy_eq_sum h0]; simp [S]⟩
  | succ n ih =>
    intro hn
    obtain ⟨hS₂, hS⟩ := ih (n.le_succ.trans hn)
    have hUn : ∀ i j, MemLp (fun ω => U n ω i j) 2 P :=
      fun i j => hB.memLp_increment (htime (n.le_succ.trans hn)) (htime hn) i j ENNReal.ofNat_ne_top
    have hmean : ∀ i j, ∫ ω, U n ω i j ∂P = 0 :=
      hB.integral_increment (htime (n.le_succ.trans hn)) (htime hn)
    have hi : IndepFun (U n) (fun ω => (S n ω, Z n ω)) P :=
      (IndepFun_iff_Indep _ _ _).mpr <| indep_of_indep_of_le_right
        (hind _ _ (hτ n.le_succ) (htime hn))
        ((hSm (n.le_succ.trans hn)).prodMk (hZa _ hn)).comap_le
    have hZn := hZ₂ n hn
    have hiZ : IndepFun (U n) (Z n) P := hi.comp measurable_id measurable_snd
    have hprod := memLp_indep_mul hiZ hUn hZn
    refine ⟨fun i j => by rw [hstep]; exact (hS₂ i j).add (hprod i j), ?_⟩
    rw [hstep, sum_range_succ]
    exact (energy_add_indep_mul_le hi hUn hS₂ hZn hmean).trans
      (add_le_add hS (mul_le_mul_of_nonneg_right (hvar hn) (energy_nonneg _)))
end MatrixChaos
