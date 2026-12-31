module

public import IntermittentField.Signed.Pairing.Bound
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Balance.Flux.Pairing

/-!
# Pairings as limits: existence from an approximating sequence, continuity in the functional

`sections/07-inviscid.tex:184, 190–196`. A bounded linear functional `L` on matrix test functions has the same
limit along every sequence converging to `g` in `H^s` (`sgpair_tendsto_sub`), so one approximating sequence
gives `IsSobolevPairing` (`sgpair_exists_of_approx`); the pairing is continuous in the functional
(`sgpair_tendsto`) and linear in `g` (`sgpair_linear`).
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity MatrixChaos Homogenization
open scoped ENNReal

variable {d : ℕ}

/-- The constant of `sgpair_bound_sub`. -/
private theorem sgpair_const_nonneg {s : ℝ} (L : SgpairTests d → ℝ) :
    0 ≤ (sobolevNegNorm s L).toReal * ((2 * Real.pi) ^ s * d) := by positivity

private theorem sgpair_lt {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    K * (ε / (2 * K + 2) + ε / (2 * K + 2)) < ε := by
  have hp : 0 < 2 * K + 2 := by positivity
  rw [show K * (ε / (2 * K + 2) + ε / (2 * K + 2)) = 2 * K * ε / (2 * K + 2) by field_simp; ring,
    div_lt_iff₀ hp]
  nlinarith

/-- Two sequences converging to `g` in `H^s` have the same image limit under a bounded linear `L`. -/
theorem sgpair_tendsto_sub {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) {g : EuclideanSpace ℝ (Fin d) → Mat d} {φ ψ : ℕ → SgpairTests d}
    (hφ : SgpairApprox s φ g) (hψ : SgpairApprox s ψ g) :
    Tendsto (fun n ↦ L (φ n) - L (ψ n)) atTop (𝓝 0) := by
  have hK0 := sgpair_const_nonneg (d := d) (s := s) L
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * ((sobolevNegNorm s L).toReal * ((2 * Real.pi) ^ s * d)) + 2) := by positivity
  filter_upwards [hφ _ hδ, hψ _ hδ] with n h1 h2
  rw [Real.dist_eq, sub_zero]
  refine (sgpair_bound_sub hs hL hLb hδ.le hδ.le h1 h2).trans_lt ?_
  convert sgpair_lt hK0 hε using 1
  ring

/-- The images of a sequence converging to `g` in `H^s` form a Cauchy sequence. -/
theorem sgpair_cauchySeq {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) {g : EuclideanSpace ℝ (Fin d) → Mat d} {φ : ℕ → SgpairTests d}
    (hφ : SgpairApprox s φ g) : CauchySeq (fun n ↦ L (φ n)) := by
  have hK0 := sgpair_const_nonneg (d := d) (s := s) L
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hδ : 0 < ε / (2 * ((sobolevNegNorm s L).toReal * ((2 * Real.pi) ^ s * d)) + 2) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ _ hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  refine (sgpair_bound_sub hs hL hLb hδ.le hδ.le (hN n hn) (hN N le_rfl)).trans_lt ?_
  convert sgpair_lt hK0 hε using 1
  ring

/-- Existence of the pairing: one sequence converging to `g` in `H^s` suffices (`L` bounded, linear). -/
theorem sgpair_exists_of_approx {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) {g : EuclideanSpace ℝ (Fin d) → Mat d} {φ : ℕ → SgpairTests d}
    (hφ : SgpairApprox s φ g) : ∃ c, IsSobolevPairing s L g c := by
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (sgpair_cauchySeq hs hL hLb hφ)
  refine ⟨c, ⟨φ, hφ⟩, fun ψ hψ ↦ ?_⟩
  simpa using (sgpair_tendsto_sub hs hL hLb hψ hφ).add hc

/-- The entries of a limit `g` in `H^s` of test matrices lie in `H^s`. -/
theorem sgpair_entry_bound {s : ℝ} (hs : 0 ≤ s) {g : EuclideanSpace ℝ (Fin d) → Mat d}
    {φ : ℕ → SgpairTests d} (hφ : SgpairApprox s φ g) (i k : Fin d) :
    ∃ C, HasSobolevNormLE s (fun y : Vec d ↦ g (WithLp.toLp 2 y) i k) C := by
  obtain ⟨n, hn⟩ := (hφ 1 one_pos).exists
  have h := ivreg_hasSobolevNormLE_lin 1 (-1) (sgdual_hasSobolevNormLE_testNorm hs (φ n) i k) (hn i k)
  exact ⟨_, by simpa [sub_eq_add_neg] using h⟩

/-- **Continuity of the pairing in the functional**: if `L i → L₀` in the dual norm `H^{-s}`, the pairings
with a fixed `g` converge. -/
theorem sgpair_tendsto {s : ℝ} (hs : 0 ≤ s) {ι : Type*} {l : Filter ι} {L : ι → SgpairTests d → ℝ}
    {L₀ : SgpairTests d → ℝ} (hlin : ∀ i, IsLinearMap ℝ (L i)) (hlin₀ : IsLinearMap ℝ L₀)
    (hconv : Tendsto (fun i ↦ sobolevNegNorm s (fun Φ ↦ L i Φ - L₀ Φ)) l (𝓝 0))
    {g : EuclideanSpace ℝ (Fin d) → Mat d} {c : ι → ℝ} {c₀ : ℝ}
    (hc : ∀ i, IsSobolevPairing s (L i) g (c i)) (hc₀ : IsSobolevPairing s L₀ g c₀) :
    Tendsto c l (𝓝 c₀) := by
  obtain ⟨φ, hφ⟩ := hc₀.1
  choose C hC using sgpair_entry_bound hs hφ
  set R := (2 * Real.pi) ^ s * Real.sqrt (∑ i, ∑ j, (C i j + 1) ^ 2) with hR
  have hfin : ∀ᶠ i in l, sobolevNegNorm s (fun Φ ↦ L i Φ - L₀ Φ) ≠ ⊤ :=
    (hconv.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).mono fun i hi ↦ (hi.trans ENNReal.one_lt_top).ne
  have hbd : ∀ᶠ i in l, dist (c i) c₀ ≤ (sobolevNegNorm s (fun Φ ↦ L i Φ - L₀ Φ)).toReal * R := by
    filter_upwards [hfin] with i hi
    have hlin' : IsLinearMap ℝ (fun Φ ↦ L i Φ - L₀ Φ) :=
      ⟨fun x y ↦ by simp [(hlin i).map_add, hlin₀.map_add]; ring,
        fun a x ↦ by simp [(hlin i).map_smul, hlin₀.map_smul, mul_sub]⟩
    have hT : Tendsto (fun n ↦ |L i (φ n) - L₀ (φ n)|) atTop (𝓝 |c i - c₀|) :=
      ((hc i).2 φ hφ |>.sub (hc₀.2 φ hφ)).abs
    rw [Real.dist_eq]
    refine le_of_tendsto hT ?_
    filter_upwards [hφ 1 one_pos] with n hn
    exact sgpair_bound hs hlin' hi (φ n) (fun a b ↦ C a b + 1) fun a b ↦ by
      have := ivreg_hasSobolevNormLE_lin 1 1 (hC a b) (hn a b)
      rw [abs_one, one_mul, one_mul] at this
      convert this using 2 with y
      simp
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun i ↦ dist_nonneg) hbd ?_)
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv).mul_const R

/-- Linear combinations of sequences converging in `H^s` converge to the combination. -/
theorem sgpair_approx_lin {s : ℝ} {g g' G : EuclideanSpace ℝ (Fin d) → Mat d} {φ φ' : ℕ → SgpairTests d}
    (a b : ℝ) (hφ : SgpairApprox s φ g) (hφ' : SgpairApprox s φ' g')
    (hG : ∀ x, G x = a • g x + b • g' x) : SgpairApprox s (fun n ↦ a • φ n + b • φ' n) G := by
  intro ε hε
  have hδ : 0 < ε / (|a| + |b| + 1) := by positivity
  filter_upwards [hφ _ hδ, hφ' _ hδ] with n h1 h2 i k
  have := ivreg_hasSobolevNormLE_lin a b (h1 i k) (h2 i k)
  have e : (fun y : Vec d ↦ (a • φ n + b • φ' n) i k (WithLp.toLp 2 y) - G (WithLp.toLp 2 y) i k) =
      fun y ↦ a * (φ n i k (WithLp.toLp 2 y) - g (WithLp.toLp 2 y) i k) +
        b * (φ' n i k (WithLp.toLp 2 y) - g' (WithLp.toLp 2 y) i k) := funext fun y ↦ by
    simp [hG]
    ring
  rw [e]
  refine ivreg_hasSobolevNormLE_le this ?_
  rw [← add_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

/-- The pairing is linear in `g` (for `L` linear and bounded in `H^{-s}`). -/
theorem sgpair_linear {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) {g g' : EuclideanSpace ℝ (Fin d) → Mat d} {c c' : ℝ} (a b : ℝ)
    (h : IsSobolevPairing s L g c) (h' : IsSobolevPairing s L g' c') :
    IsSobolevPairing s L (a • g + b • g') (a * c + b * c') := by
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨φ', hφ'⟩ := h'.1
  have hψ0 := sgpair_approx_lin a b hφ hφ' (G := a • g + b • g') fun x ↦ rfl
  refine ⟨⟨_, hψ0⟩, fun ψ hψ ↦ ?_⟩
  have h0 : Tendsto (fun n ↦ L (a • φ n + b • φ' n)) atTop (𝓝 (a * c + b * c')) := by
    simp only [hL.map_add, hL.map_smul, smul_eq_mul]
    exact ((h.2 φ hφ).const_mul a).add ((h'.2 φ' hφ').const_mul b)
  simpa using (sgpair_tendsto_sub hs hL hLb hψ hψ0).add h0

end IntermittentField
