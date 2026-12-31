module

public import MatrixChaos.Composition.Smooth.Moments.Driver
public import MatrixChaos.Composition.Smooth.Moments.Jets
public import MatrixChaos.Composition.Smooth.Moments.Phi
public import MatrixChaos.Composition.Smooth.Moments.Recursion
public import MatrixChaos.Composition.Moments.Steps
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Moments.Freeze
import MatrixChaos.Composition.Moments.Jacobian
import MatrixChaos.Composition.Moments.Position
import MatrixChaos.Composition.Smooth.Moments.Norm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Moments of `D^iφ^π`: one order

For a `IsFlowDriverK k`, the `i`-th derivative of the Euler composition has a recursion
`Z_{j+1} = Z_j + Φ_j(Y_j)(A_j(Y_j))` for the array `Z_j` of its values on basis tuples, where the
past-measurable `Y_j` collects the position and the arrays of the jets of orders `≤ i` of the
composition, and `A_j` is the (centred, independent) array of jets of the increment
(`iteratedFDeriv_step_basisTuple`). The `L^q` Gronwall lemma then bounds `Z_N`, once the lower jets are
bounded in `L^{iq}` (`sections/07-pf-composition.tex:3`, Kun86 Cor 2.4.5). The recursion is run from a step
`N0` on the increment `Z_j - Z_{N0}` (`flowMoment_jet_increment_of_top`), whose forcing term contains the
(bounded) array `Z_{N0}` of the `i`-th derivative; `Z_0 = 0` for `i ≥ 2` gives the moments of `D^iφ^π` itself
(`flowMoment_jet_steps`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem flowJet_one_add_pow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ m ∈ s, 0 ≤ x m) {p : ℕ} (hp : 1 ≤ p) :
    (1 + ∑ m ∈ s, x m) ^ p ≤ 2 ^ p * (1 + (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, x m ^ p) := by
  have hS : 0 ≤ ∑ m ∈ s, x m := sum_nonneg hx
  have h1 : (∑ m ∈ s, x m) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, x m ^ p := by
    have := pow_sum_le_card_mul_sum_pow hx (p - 1)
    rwa [Nat.sub_add_cancel hp] at this
  have h2 : (1 + ∑ m ∈ s, x m) ^ p ≤ 2 ^ p * (1 + (∑ m ∈ s, x m) ^ p) := by
    rcases le_total (∑ m ∈ s, x m) 1 with h | h
    · calc (1 + ∑ m ∈ s, x m) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
        _ ≤ _ := by
          have : 0 ≤ (∑ m ∈ s, x m) ^ p := pow_nonneg hS p
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) p]
    · calc (1 + ∑ m ∈ s, x m) ^ p ≤ (2 * ∑ m ∈ s, x m) ^ p :=
          pow_le_pow_left₀ (by linarith) (by linarith) p
        _ = 2 ^ p * (∑ m ∈ s, x m) ^ p := mul_pow _ _ _
        _ ≤ _ := by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) p]
  exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem flowJet_enorm_le {E : Type*} [NormedAddCommGroup E] {x : E} {B n m Γ : ℝ}
    (hB : 0 ≤ B) (hn : 0 ≤ n) (hm : 0 ≤ m) (hΓ : 0 ≤ Γ) (h : ‖x‖ ≤ B * (n * m + n * Γ)) :
    ‖x‖ₑ ≤ ENNReal.ofReal B * (ENNReal.ofReal n * ENNReal.ofReal m +
      ENNReal.ofReal n * ENNReal.ofReal Γ) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul hn,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal h

theorem jetLow_continuous {i : ℕ} : Continuous (jetLow : JetArr d i → ℝ) :=
  continuous_finsetSum _ fun m _ => by
    split_ifs
    · exact (continuous_apply m).norm
    · exact continuous_const

private theorem faaTerm_continuous {i : ℕ} (a : Fin i → Fin d) (g : JetArr d i) :
    Continuous fun p : JetArr d i => faaTerm a p g :=
  continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun a' _ => by
    have h1 : Continuous fun p : JetArr d i => ∏ l : Fin c.length,
        p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩ (a ∘ c.emb l) (a' l) :=
      continuous_finsetProd _ fun l _ =>
        (PiLp.continuous_apply 2 _ (a' l)).comp ((continuous_apply (a ∘ c.emb l)).comp
          (continuous_apply _))
    exact h1.smul continuous_const

private theorem faaPhi_continuous {i : ℕ} (β : ℝ) :
    Continuous fun p : JetArr d i => faaPhi β p :=
  continuous_clm_apply.2 fun g => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a => (faaTerm_continuous a g).const_smul β)

/-- The `i`-th derivative of the empty composition (`i ≥ 2`) vanishes. -/
private theorem flowJet_iteratedFDeriv_id {i : ℕ} (hi : 2 ≤ i) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ i (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp [iteratedFDeriv_succ_const]

private abbrev FJ (d i : ℕ) := (EuclideanSpace ℝ (Fin d) × JetArr d i) × DirArr d i

/-- The `L^q` norm of the forcing term `(1 + jetLow)^i` of the recursion for the `i`-th derivative. -/
private theorem flowJet_forcing_moment [IsProbabilityMeasure P] (h : IsFlowDriverK k P 𝓕 s₀ Λ V)
    (B : ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) {q : ℕ} (hq0 : q ≠ 0) (C' : ℝ)
    (hlow : ∀ m : ℕ, 1 ≤ m → m < i → ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ m
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (i * q)) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ m (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (i * q) ∂P ≤ C')
    {b : ℝ≥0 → ℝ≥0 → ℝ} (hb : ∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) {j : ℕ}
    {τ : ℕ → ℝ≥0} (hτ : ∀ k < j, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => ((1 + jetLow (jetArr i (flowEuler V b ((List.range (j + 1)).map τ) ω) x)) ^ i) ^ q) P ∧
      ∫ ω, ((1 + jetLow (jetArr i (flowEuler V b ((List.range (j + 1)).map τ) ω) x)) ^ i) ^ q ∂P ≤
        2 ^ (i * q) * (1 + ((i + 1 : ℕ) : ℝ) ^ (i * q - 1) * ((i + 1 : ℕ) * max C' 0)) := by
  classical
  set p := i * q with hp
  set Xf : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j ω => flowEuler V b ((List.range (j + 1)).map τ) ω with hXf
  set Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) × JetArr d i :=
    fun j ω => (Xf j ω x, jetArr i (Xf j ω) x) with hYdef
  set g : ℕ → Ω → ℝ := fun j ω => (1 + jetLow (Y j ω).2) ^ i with hgdef
  have hVi : ∀ u ω, ContDiff ℝ (i : WithTop ℕ∞) (V u ω) := fun u ω =>
    (h.smooth_k u ω).of_le (by exact_mod_cast (by omega : i ≤ k + 2))
  have hg0 : ∀ j ω, 0 ≤ g j ω := fun j ω =>
    pow_nonneg (by linarith [jetLow_nonneg (Y j ω).2]) _
  have hYm : Measurable[𝓕 (τ j)] (Y j) := by
    have hXm : ∀ y, Measurable[𝓕 (τ j)] fun ω => Xf j ω y := fun y =>
      h.toIsFlowDriver.measurable_flowEuler_steps hτ y j le_rfl
    exact (hXm x).prodMk (measurable_jetArr_of (m := 𝓕 (τ j))
      (fun ω => contDiff_flowEuler hVi _ ω) le_rfl (fun y => (hXm y).stronglyMeasurable) x)
  have hgm : Measurable[𝓕 (τ j)] (g j) :=
    ((continuous_const.add (jetLow_continuous.comp continuous_snd)).pow i).measurable.comp hYm
  set xm : Fin (i + 1) → Ω → ℝ := fun m ω =>
    if 0 < (m : ℕ) ∧ (m : ℕ) < i then ‖iteratedFDeriv ℝ m (Xf j ω) x‖ else 0 with hxm
  have hp0 : p ≠ 0 := by rw [hp]; exact mul_ne_zero (by omega) hq0
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 hp0
  have hxmi : ∀ m, Integrable (fun ω => xm m ω ^ p) P ∧ ∫ ω, xm m ω ^ p ∂P ≤ max C' 0 := by
    intro m
    by_cases hc : 0 < (m : ℕ) ∧ (m : ℕ) < i
    · have := hlow m hc.1 hc.2 b hb j τ hτ x
      have hx : ∀ ω, xm m ω = ‖iteratedFDeriv ℝ m (Xf j ω) x‖ := fun ω => by simp only [hxm, hc, and_self, ↓reduceIte]
      simp only [hx]
      exact ⟨this.1, this.2.trans (le_max_left _ _)⟩
    · have hx : ∀ ω, xm m ω = 0 := fun ω => by simp only [hxm, hc, ↓reduceIte]
      simp [hx, hp0]
  have hpt : ∀ ω, g j ω ^ q ≤ 2 ^ p * (1 + ((i + 1 : ℕ) : ℝ) ^ (p - 1) * ∑ m, xm m ω ^ p) :=
    fun ω => by
    have hjl : jetLow (Y j ω).2 ≤ ∑ m, xm m ω := sum_le_sum fun m _ => by
      simp only [hxm, hYdef]
      split_ifs
      · exact flowJet_norm_arr_le _
      · exact le_rfl
    have hx0 : ∀ m ∈ (univ : Finset (Fin (i + 1))), 0 ≤ xm m ω := fun m _ => by
      simp only [hxm]
      split_ifs <;> positivity
    calc g j ω ^ q = (1 + jetLow (Y j ω).2) ^ p := by rw [hgdef, ← pow_mul, hp]
      _ ≤ (1 + ∑ m, xm m ω) ^ p :=
        pow_le_pow_left₀ (by linarith [jetLow_nonneg (Y j ω).2]) (by linarith) p
      _ ≤ _ := by
        have := flowJet_one_add_pow_le univ (fun m => xm m ω) hx0 (p := p)
          hp1
        simpa only [card_univ, Fintype.card_fin] using this
  have hSi : Integrable (fun ω => ∑ m, xm m ω ^ p) P :=
    integrable_finsetSum _ fun m _ => (hxmi m).1
  have hRi : Integrable (fun ω => 2 ^ p * (1 + ((i + 1 : ℕ) : ℝ) ^ (p - 1) *
      ∑ m, xm m ω ^ p)) P :=
    ((integrable_const (1 : ℝ)).add (hSi.const_mul _)).const_mul _
  have hgmeas : Measurable fun ω => g j ω ^ q := ((hgm).mono (h.le _) le_rfl).pow_const q
  have hgi : Integrable (fun ω => g j ω ^ q) P :=
    hRi.mono' hgmeas.aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hg0 j ω) q)]
      exact hpt ω)
  refine ⟨hgi, (integral_mono hgi hRi hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (hSi.const_mul _),
    integral_const_mul, integral_finsetSum _ fun m _ => (hxmi m).1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsm : ∑ m, ∫ ω, xm m ω ^ p ∂P ≤ ((i + 1 : ℕ) : ℝ) * max C' 0 := by
    refine (sum_le_sum fun m _ => (hxmi m).2).trans ?_
    simp
  have hc0 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ (p - 1) := by positivity
  have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
  exact mul_le_mul_of_nonneg_left (by nlinarith) h2

/-- **Time increments of `D^iφ^π`** (`1 ≤ i ≤ k + 1`): if the derivatives of orders `1 ≤ m < i` are
bounded in `L^{iq}` by `C'` and the `i`-th one at the step `N0` in `L^q` by `C'`, then the increment of
the `i`-th derivative between steps `N0 ≤ N` is bounded in `L^q` by `C (τ N - τ N0)^{q/2}`, uniformly
in the multipliers (bounded by `B`), the times and the point. -/
theorem flowMoment_jet_increment_of_top [IsProbabilityMeasure P] (h : IsFlowDriverK k P 𝓕 s₀ Λ V)
    (B : ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) {q : ℕ} (hq : 2 ≤ q) (C' : ℝ)
    (hlow : ∀ m : ℕ, 1 ≤ m → m < i → ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ m
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (i * q)) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ m (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (i * q) ∂P ≤ C') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → ∀ N0 ≤ N, ∀ x : EuclideanSpace ℝ (Fin d),
      (Integrable (fun ω => ‖iteratedFDeriv ℝ i
        (flowEuler V b ((List.range (N0 + 1)).map τ) ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ i (flowEuler V b ((List.range (N0 + 1)).map τ) ω) x‖ ^ q ∂P ≤ C') →
      Integrable (fun ω => ‖iteratedFDeriv ℝ i (flowEuler V b ((List.range (N + 1)).map τ) ω) x -
        iteratedFDeriv ℝ i (flowEuler V b ((List.range (N0 + 1)).map τ) ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ i (flowEuler V b ((List.range (N + 1)).map τ) ω) x -
        iteratedFDeriv ℝ i (flowEuler V b ((List.range (N0 + 1)).map τ) ω) x‖ ^ q ∂P ≤
          C * (((τ N : ℝ≥0) : ℝ) - (τ N0 : ℝ≥0)) ^ ((q : ℝ) / 2) := by
  classical
  have hq0 : q ≠ 0 := by omega
  obtain ⟨c, hc, hjet⟩ := h.exists_lintegral_jetArr_le (i := i) hik q
  set B' := max B 1 with hB'
  have hB'1 : (1 : ℝ) ≤ B' := le_max_right _ _
  set Kf : ℝ := (Fintype.card (Fin i → Fin d) : ℝ) * B' *
    (Fintype.card (OrderedFinpartition i) * ((d : ℝ) + 1) ^ i) with hKf
  have hKf0 : 0 ≤ Kf := by positivity
  set B'' := max 1 Kf with hB''
  have hB''1 : (1 : ℝ) ≤ B'' := le_max_left _ _
  set p := i * q with hp
  obtain ⟨C₁, hC₁, hrec⟩ := flowMoment_recursion_le_of_isometry
    (F := FJ d i) (G := JetArr d i) (H := DirArr d i) P hq
    (K := (2 * B'') ^ q * c) (by positivity) (Λ : ℝ)
  set M : ℝ := 2 ^ p * (1 + ((i + 1 : ℕ) : ℝ) ^ (p - 1) * ((i + 1 : ℕ) * max C' 0)) with hM
  have hM0 : 0 ≤ M := by positivity
  set Mt : ℝ := (Fintype.card (Fin i → Fin d) : ℝ) ^ q * max C' 0 with hMt
  have hMt0 : 0 ≤ Mt := by positivity
  set M₂ : ℝ := 2 ^ (q - 1) * (M + Mt) with hM₂
  have hM₂0 : 0 ≤ M₂ := by positivity
  set CZ : ℝ := C₁ * M₂ with hCZ
  have hCZ0 : 0 ≤ CZ := by positivity
  refine ⟨(Fintype.card (Fin i → Fin d) : ℝ) ^ q * (Fintype.card (Fin i → Fin d) * CZ),
    by positivity, fun b hb N τ hτ N0 hN0 x htop => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN0
  have hVi : ∀ u ω, ContDiff ℝ (i : WithTop ℕ∞) (V u ω) := fun u ω =>
    (h.smooth_k u ω).of_le (by exact_mod_cast (by omega : i ≤ k + 2))
  obtain ⟨𝒢, h𝒢⟩ := h.toIsFlowDriver.exists_filtration_steps hτ
  set Xf : ℕ → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun j ω => flowEuler V b ((List.range (j + 1)).map τ) ω with hXf
  set δ : ℕ → ℝ := fun j => ((τ (j + 1) - τ j : ℝ≥0) : ℝ) with hδdef
  set Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) × JetArr d i :=
    fun j ω => (Xf j ω x, jetArr i (Xf j ω) x) with hYdef
  set Z : ℕ → Ω → DirArr d i := fun j ω => topJet (Y j ω).2 with hZdef
  have hXm : ∀ j ≤ (N0 + n), ∀ y, Measurable[𝓕 (τ j)] fun ω => Xf j ω y := fun j hj y =>
    h.toIsFlowDriver.measurable_flowEuler_steps hτ y j hj
  have hYm' : ∀ j ≤ (N0 + n), Measurable[𝓕 (τ j)] (Y j) := fun j hj =>
    (hXm j hj x).prodMk (measurable_jetArr_of (m := 𝓕 (τ j))
      (fun ω => contDiff_flowEuler hVi _ ω) le_rfl (fun y => (hXm j hj y).stronglyMeasurable) x)
  have hYm : ∀ j < (N0 + n), Measurable[𝓕 (τ j)] (Y j) := fun j hj => hYm' j hj.le
  have hZm : ∀ j < (N0 + n), Measurable[𝓕 (τ j)] (Z j) := fun j hj =>
    (topJet_continuous.comp continuous_snd).measurable.comp (hYm j hj)
  -- the field of the jets of the increments
  set A : ℕ → Ω → EuclideanSpace ℝ (Fin d) × JetArr d i → JetArr d i :=
    fun j ω p => jetArr i (fun z => V (τ (j + 1)) ω z - V (τ j) ω z) p.1 with hAdef
  have hf := fun j => flowDriver_stronglyMeasurable_increment_iSup (V := V) (τ j) (τ (j + 1))
  have hAm1 : ∀ j (y : EuclideanSpace ℝ (Fin d)),
      Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
        MeasurableSpace.comap (fun ω => V (τ (j + 1)) ω x - V (τ j) ω x) inferInstance]
        fun ω => jetArr i (fun z => V (τ (j + 1)) ω z - V (τ j) ω z) y := fun j y =>
    h.measurable_jetArr (by omega) _ _ (hf j) y
  have hfield := fun j (hj : j < (N0 + n)) => h.toIsFlowDriver.measurable_indep_field (hτ j hj).1
    (hτ j hj).2.1 (hτ j hj).2.2 (A := A j) (fun p => hAm1 j p.1)
  have hcont : ∀ j ω, Continuous (A j ω) := fun j ω =>
    (h.continuous_jetArr (by omega) _ _ ω).comp continuous_fst
  set Φ : ℕ → EuclideanSpace ℝ (Fin d) × JetArr d i → JetArr d i →L[ℝ] DirArr d i :=
    fun j p => faaPhi (b (τ j) (τ (j + 1))) p.2 with hΦdef
  -- the recursion
  have hstep : ∀ j ω, Z (j + 1) ω = Z j ω + Φ j (Y j ω) (A j ω (Y j ω)) := by
    intro j ω
    refine PiLp.ext fun a => ?_
    have e : Xf (j + 1) ω = fun y => Xf j ω y + b (τ j) (τ (j + 1)) •
        (V (τ (j + 1)) ω (Xf j ω y) - V (τ j) ω (Xf j ω y)) := by
      funext y
      simp only [hXf]
      rw [flowEuler_map_range_succ]
      rfl
    have hXi : ContDiff ℝ (i : WithTop ℕ∞) (Xf j ω) := contDiff_flowEuler hVi _ ω
    have hΔi : ContDiff ℝ (i : WithTop ℕ∞) fun z => V (τ (j + 1)) ω z - V (τ j) ω z :=
      (hVi _ ω).sub (hVi _ ω)
    change iteratedFDeriv ℝ i (Xf (j + 1) ω) x (basisTuple a) =
      iteratedFDeriv ℝ i (Xf j ω) x (basisTuple a) +
        b (τ j) (τ (j + 1)) • faaTerm a (jetArr i (Xf j ω) x)
          (jetArr i (fun z => V (τ (j + 1)) ω z - V (τ j) ω z) (Xf j ω x))
    rw [e]
    exact iteratedFDeriv_step_basisTuple hXi hΔi x a
  have hΦcont : ∀ j, Continuous (Φ j) := fun j => (faaPhi_continuous _).comp continuous_snd
  -- the forcing term built from the lower jets
  set g : ℕ → Ω → ℝ := fun j ω => (1 + jetLow (Y j ω).2) ^ i with hgdef
  have hg0 : ∀ j ω, 0 ≤ g j ω := fun j ω =>
    pow_nonneg (by linarith [jetLow_nonneg (Y j ω).2]) _
  have hgm : ∀ j < (N0 + n), Measurable[𝓕 (τ j)] (g j) := fun j hj =>
    ((continuous_const.add (jetLow_continuous.comp continuous_snd)).pow i).measurable.comp
      (hYm j hj)
  have hforceg : ∀ j < (N0 + n), Integrable (fun ω => g j ω ^ q) P ∧ ∫ ω, g j ω ^ q ∂P ≤ M :=
    fun j hj => flowJet_forcing_moment h B hi1 hik hq0 C' hlow hb (fun l hl => hτ l (hl.trans hj)) x
  have hZ0m : ∀ j, N0 ≤ j → j < N0 + n → Measurable[𝓕 (τ j)] (Z N0) := fun j h1 h2 => by
    have h3 := hZm N0 (lt_of_le_of_lt h1 h2)
    rw [← h𝒢 N0 (lt_of_le_of_lt h1 h2)] at h3
    rw [← h𝒢 j h2]
    exact h3.mono (𝒢.mono h1) le_rfl
  have hmom : ∀ j, N0 ≤ j → j < (N0 + n) → ∀ m : ℕ, m = 2 ∨ m = q → ∀ H' : Ω → ℝ≥0∞, Measurable[𝒢 j] H' →
      ∫⁻ ω, H' ω * ‖Φ j (Y j ω) (A j ω (Y j ω))‖ₑ ^ m ∂P ≤
        ∫⁻ ω, H' ω * (ENNReal.ofReal ((2 * B'') ^ q * c * δ j ^ ((m : ℝ) / 2)) *
          (‖Z j ω - Z N0 ω‖ₑ ^ m + ‖g j ω + ‖Z N0 ω‖‖ₑ ^ m)) ∂P := by
    intro j hj0 hj m hm H' hH'
    rw [h𝒢 j hj] at hH'
    have hmq : m ≤ q := by omega
    obtain ⟨hu, huu', hu'⟩ := hτ j hj
    have hJ := h.toIsFlowDriver.enorm_field_bound hu huu' hu' (A := A j) (fun p => hAm1 j p.1)
      (hcont j) (m := m) (w := fun _ => ENNReal.ofReal (c * δ j ^ ((m : ℝ) / 2)) * 1)
      (fun p => by rw [mul_one]; exact hjet m hm _ _ hu huu' hu' p.1) (hYm j hj)
    refine flowMoment_lintegral_le (h.le (τ j)) hmq hB''1 hc (δ := δ j ^ ((m : ℝ) / 2))
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (J₁ := fun ω => ‖A j ω (Y j ω)‖ₑ) (J₂ := fun ω => ‖A j ω (Y j ω)‖ₑ)
      (z₁ := fun ω => ‖Z j ω - Z N0 ω‖ₑ) (z₂ := fun ω => ‖g j ω + ‖Z N0 ω‖‖ₑ)
      (W₁ := fun _ => 1) (W₂ := fun _ => 1) (fun ω => ?_) hJ.1 hJ.1
      (continuous_enorm.measurable.comp ((hZm j hj).sub (hZ0m j hj0 hj)))
      (continuous_enorm.measurable.comp ((hgm j hj).add (continuous_norm.measurable.comp (hZ0m j hj0 hj))))
      measurable_const measurable_const hH' hJ.2 hJ.2 (fun ω => by simp)
    have hb' : |b (τ j) (τ (j + 1))| ≤ B' := (hb _ _ hu huu' hu').trans (le_max_left _ _)
    have hn := norm_faaPhi_le (b (τ j) (τ (j + 1))) (Y j ω).2 (A j ω (Y j ω))
    have hcoef : (Fintype.card (Fin i → Fin d) : ℝ) * |b (τ j) (τ (j + 1))| *
        (Fintype.card (OrderedFinpartition i) * ((d : ℝ) + 1) ^ i) ≤ B'' :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by positivity))
        (by positivity)).trans (le_max_right 1 Kf)
    have hnorm : ‖Φ j (Y j ω) (A j ω (Y j ω))‖ ≤ B'' * (‖A j ω (Y j ω)‖ * ‖Z j ω - Z N0 ω‖ +
        ‖A j ω (Y j ω)‖ * (g j ω + ‖Z N0 ω‖)) := by
      refine hn.trans ?_
      have hzz : ‖topJet (Y j ω).2‖ ≤ ‖Z j ω - Z N0 ω‖ + ‖Z N0 ω‖ := by
        have := norm_sub_norm_le (Z j ω) (Z N0 ω)
        simp only [hZdef] at this ⊢
        linarith
      calc _ ≤ B'' * ‖A j ω (Y j ω)‖ * (‖topJet (Y j ω).2‖ + (1 + jetLow (Y j ω).2) ^ i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
              (add_nonneg (norm_nonneg _)
                (pow_nonneg (by linarith [jetLow_nonneg (Y j ω).2]) _))
        _ ≤ B'' * ‖A j ω (Y j ω)‖ * (‖Z j ω - Z N0 ω‖ + ‖Z N0 ω‖ + (1 + jetLow (Y j ω).2) ^ i) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by simp only [hgdef]; ring
    have := flowJet_enorm_le (x := Φ j (Y j ω) (A j ω (Y j ω))) (by positivity) (norm_nonneg _)
      (norm_nonneg _) (add_nonneg (hg0 j ω) (norm_nonneg _)) hnorm
    rwa [ofReal_norm, ofReal_norm, ← Real.enorm_of_nonneg (add_nonneg (hg0 j ω) (norm_nonneg _))] at this
  have hZtop : Integrable (fun ω => ‖Z N0 ω‖ ^ q) P ∧ ∫ ω, ‖Z N0 ω‖ ^ q ∂P ≤ Mt := by
    obtain ⟨hi0, hb0⟩ := htop
    have hpt : ∀ ω, ‖Z N0 ω‖ ^ q ≤ (Fintype.card (Fin i → Fin d) : ℝ) ^ q *
        ‖iteratedFDeriv ℝ i (Xf N0 ω) x‖ ^ q := fun ω => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_toLp_le_sum _).trans ?_) q
      refine (sum_le_sum fun a _ => flowJet_norm_apply_le _ a).trans ?_
      simp
    have hmeasZ : Measurable (Z N0) := by
      have := (topJet_continuous.comp continuous_snd).measurable.comp
        ((hYm' N0 (by omega)).mono (h.le _) le_rfl)
      exact this
    have hI := hi0.const_mul ((Fintype.card (Fin i → Fin d) : ℝ) ^ q)
    refine ⟨hI.mono' (hmeasZ.norm.pow_const q).aestronglyMeasurable (.of_forall fun ω => ?_),
      (integral_mono_of_nonneg (.of_forall fun ω => by positivity) hI (.of_forall hpt)).trans ?_⟩
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hpt ω
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb0.trans (le_max_left _ _)) (by positivity)
  have hg0' : ∀ j ω, 0 ≤ g j ω + ‖Z N0 ω‖ := fun j ω => add_nonneg (hg0 j ω) (norm_nonneg _)
  have hforce : ∀ j, N0 ≤ j → j < N0 + n → Integrable (fun ω => (g j ω + ‖Z N0 ω‖) ^ q) P ∧
      ∫ ω, (g j ω + ‖Z N0 ω‖) ^ q ∂P ≤ M₂ := by
    intro j h1 hj
    obtain ⟨hgi, hgM⟩ := hforceg j hj
    have hpt : ∀ ω, (g j ω + ‖Z N0 ω‖) ^ q ≤ 2 ^ (q - 1) * (g j ω ^ q + ‖Z N0 ω‖ ^ q) :=
      fun ω => add_pow_le (hg0 j ω) (norm_nonneg _) q
    have hI : Integrable (fun ω => (2 ^ (q - 1) : ℝ) * (g j ω ^ q + ‖Z N0 ω‖ ^ q)) P :=
      (hgi.add hZtop.1).const_mul _
    have hmeas : Measurable fun ω => (g j ω + ‖Z N0 ω‖) ^ q :=
      (((hgm j hj).mono (h.le _) le_rfl).add
        (continuous_norm.measurable.comp ((hZ0m j h1 hj).mono (h.le _) le_rfl))).pow_const q
    refine ⟨hI.mono' hmeas.aestronglyMeasurable (.of_forall fun ω => ?_),
      (integral_mono_of_nonneg (.of_forall fun ω => by have := hg0' j ω; positivity) hI
        (.of_forall hpt)).trans ?_⟩
    · rw [Real.norm_of_nonneg (pow_nonneg (hg0' j ω) q)]
      exact hpt ω
    · rw [integral_const_mul, integral_add hgi hZtop.1]
      exact mul_le_mul_of_nonneg_left (add_le_add hgM hZtop.2) (by positivity)
  let 𝒢s : Filtration ℕ mΩ :=
    { seq := fun j => 𝒢 (N0 + j)
      mono' := fun a b hab => 𝒢.mono (Nat.add_le_add_left hab N0)
      le' := fun j => 𝒢.le _ }
  have hτs : ∀ j < n, s₀ ≤ τ (N0 + j) ∧ τ (N0 + j) ≤ τ (N0 + j + 1) ∧ τ (N0 + j + 1) ≤ Λ :=
    fun j hj => hτ (N0 + j) (by omega)
  have hsum : ∑ j ∈ range n, δ (N0 + j) ≤ (Λ : ℝ) :=
    (flowEuler_sum_steps_le (s := s₀) (t := Λ) (τ := fun j => τ (N0 + j)) hτs).trans
      (NNReal.coe_le_coe.2 tsub_le_self)
  have hsumeq : ∑ j ∈ range n, δ (N0 + j) = ((τ (N0 + n) : ℝ≥0) : ℝ) - (τ N0 : ℝ≥0) := by
    have := sum_range_sub (fun j => ((τ (N0 + j) : ℝ≥0) : ℝ)) n
    rw [← Nat.add_zero N0, add_zero] at this
    simp only [Nat.add_zero] at this
    rw [← this]
    refine sum_congr rfl fun j hj => ?_
    simp only [hδdef]
    rw [NNReal.coe_sub (hτ (N0 + j) (by have := mem_range.1 hj; omega)).2.1]
    rfl
  have hZs' : ∀ j ω, Z (N0 + (j + 1)) ω - Z N0 ω = (Z (N0 + j) ω - Z N0 ω) +
      Φ (N0 + j) (Y (N0 + j) ω) (A (N0 + j) ω (Y (N0 + j) ω)) := fun j ω => by
    rw [← add_assoc, hstep (N0 + j) ω]
    abel
  have hfield (j : ℕ) (hj : j < n) := h.toIsFlowDriver.measurable_indep_field (hτs j hj).1
    (hτs j hj).2.1 (hτs j hj).2.2 (A := fun ω (p : FJ d i) => A (N0 + j) ω p.1)
    (fun p => hAm1 (N0 + j) p.1.1)
  have key := hrec 𝒢s (fun j => δ (N0 + j)) n (fun j ω => (Y (N0 + j) ω, Z N0 ω))
    (fun j ω p => A (N0 + j) ω p.1) (fun p => topJet p.1.2 - p.2) (fun j p => Φ (N0 + j) p.1)
    (fun j ω => Z (N0 + j) ω - Z N0 ω) (fun j ω => g (N0 + j) ω + ‖Z N0 ω‖) M₂
    (fun j _ => NNReal.coe_nonneg _) hsum
    ((topJet_continuous.comp (continuous_snd.comp continuous_fst)).sub continuous_snd)
    (fun j _ => (hΦcont _).comp continuous_fst)
    (fun j hj => by
      show Measurable[𝒢 (N0 + j)] _
      rw [h𝒢 _ (by omega)]
      exact (hYm _ (by omega)).prodMk (hZ0m _ (by omega) (by omega)))
    (fun j _ ω => (hcont _ ω).comp continuous_fst)
    (fun j hj y => (hfield j hj).1 y)
    (fun j hj => by
      show Indep _ (𝒢 (N0 + j)) P
      rw [h𝒢 _ (by omega)]
      exact (hfield j hj).2)
    (fun j hj y => h.integral_jetArr hik (hτs j hj).1 (hτs j hj).2.1 (hτs j hj).2.2 y.1.1)
    (fun j _ ω => rfl) (fun j _ ω => hZs' j ω)
    (by simp only [add_zero, sub_self]; exact MemLp.zero)
    (fun j hj => by
      show Measurable[𝒢 (N0 + j)] _
      rw [h𝒢 _ (by omega)]
      exact (hgm _ (by omega)).add (continuous_norm.measurable.comp (hZ0m _ (by omega) (by omega))))
    (fun j _ ω => hg0' _ ω) (fun j hj => (hforce (N0 + j) (by omega) (by omega)).1)
    (fun j hj => (hforce (N0 + j) (by omega) (by omega)).2)
    (fun j hj m hm H' hH' => hmom (N0 + j) (by omega) (by omega) m hm H' hH')
  have hD : (0 : ℝ) ≤ (((τ (N0 + n) : ℝ≥0) : ℝ) - (τ N0 : ℝ≥0)) ^ ((q : ℝ) / 2) :=
    Real.rpow_nonneg (by rw [← hsumeq]; exact sum_nonneg fun j _ => NNReal.coe_nonneg _) _
  have hZq : ∫ ω, ‖Z (N0 + n) ω - Z N0 ω‖ ^ q ∂P ≤
      CZ * (((τ (N0 + n) : ℝ≥0) : ℝ) - (τ N0 : ℝ≥0)) ^ ((q : ℝ) / 2) := by
    refine key.2.trans ?_
    have e : ∫ ω, ‖Z (N0 + 0) ω - Z N0 ω‖ ^ q ∂P = 0 := by simp [hq0]
    rw [e, zero_add, hsumeq, hCZ, mul_assoc, mul_comm M₂]
  have hYmN : Measurable (Y (N0 + n)) := (hYm' _ le_rfl).mono (h.le _) le_rfl
  have hYmN0 : Measurable (Y N0) := (hYm' N0 (by omega)).mono (h.le _) le_rfl
  have hZmN : Measurable fun ω => Z (N0 + n) ω - Z N0 ω :=
    ((topJet_continuous.comp continuous_snd).measurable.comp hYmN).sub
      ((topJet_continuous.comp continuous_snd).measurable.comp hYmN0)
  have hcomp : ∀ a : Fin i → Fin d, MemLp (fun ω => (Z (N0 + n) ω - Z N0 ω) a) q P := fun a =>
    key.1.mono ((PiLp.continuous_apply 2 _ a).measurable.comp hZmN).aestronglyMeasurable
      (.of_forall fun ω => PiLp.norm_apply_le _ _)
  have hLm : Measurable fun ω (a : Fin i → Fin d) =>
      (iteratedFDeriv ℝ i (Xf (N0 + n) ω) x - iteratedFDeriv ℝ i (Xf N0 ω) x) (basisTuple a) :=
    ((measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).comp
        (measurable_snd.comp hYmN)).sub
      ((measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).comp
        (measurable_snd.comp hYmN0))
  have hres := flowMoment_norm_pow_le_sum (P := P) hq0
    (T := fun ω => ‖iteratedFDeriv ℝ i (Xf (N0 + n) ω) x - iteratedFDeriv ℝ i (Xf N0 ω) x‖)
    (Y := fun (a : Fin i → Fin d) ω => (Z (N0 + n) ω - Z N0 ω) a)
    (measurable_norm_of_basisTuple hLm).aestronglyMeasurable
    (fun ω => by rw [norm_norm]; exact flowJet_norm_le _) hcomp
    (β := CZ * (((τ (N0 + n) : ℝ≥0) : ℝ) - (τ N0 : ℝ≥0)) ^ ((q : ℝ) / 2)) fun a =>
      (integral_mono ((hcomp a).integrable_norm_pow hq0) (key.1.integrable_norm_pow hq0) fun ω =>
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) q).trans hZq
  simpa only [norm_norm, mul_assoc] using hres

/-- **Moments of `D^iφ^π`, one order** (`i ≥ 2`): if the lower derivatives of orders `1 ≤ m < i`
are bounded in `L^{iq}` by `C'`, then so is `D^iφ^π` in `L^q`, with a constant independent of the
multipliers (bounded by `B`), the times and the point. -/
theorem flowMoment_jet_steps [IsProbabilityMeasure P] (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (B : ℝ)
    {i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k + 1) {q : ℕ} (hq : 2 ≤ q) (C' : ℝ)
    (hlow : ∀ m : ℕ, 1 ≤ m → m < i → ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ m
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (i * q)) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ m (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ (i * q) ∂P ≤ C') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ≥0 → ℝ≥0 → ℝ,
      (∀ a a', s₀ ≤ a → a ≤ a' → a' ≤ Λ → |b a a'| ≤ B) → ∀ (N : ℕ) (τ : ℕ → ℝ≥0),
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ‖iteratedFDeriv ℝ i
        (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ i (flowEuler V b ((List.range (N + 1)).map τ) ω) x‖ ^ q ∂P ≤ C := by
  obtain ⟨C, hC0, hC⟩ := flowMoment_jet_increment_of_top h B (by omega) hik hq (max C' 0)
    fun m h1 h2 b hb N τ hτ x => ⟨(hlow m h1 h2 b hb N τ hτ x).1,
      (hlow m h1 h2 b hb N τ hτ x).2.trans (le_max_left _ _)⟩
  refine ⟨C * (Λ : ℝ) ^ ((q : ℝ) / 2), by positivity, fun b hb N τ hτ x => ?_⟩
  have h0 (ω : Ω) : iteratedFDeriv ℝ i (flowEuler V b ((List.range (0 + 1)).map τ) ω) x = 0 :=
    flowJet_iteratedFDeriv_id hi2 x
  have hq0 : q ≠ 0 := by omega
  have hsumeq : ∑ j ∈ range N, ((τ (j + 1) - τ j : ℝ≥0) : ℝ) =
      ((τ N : ℝ≥0) : ℝ) - (τ 0 : ℝ≥0) := by
    rw [← sum_range_sub (fun j => ((τ j : ℝ≥0) : ℝ)) N]
    exact sum_congr rfl fun j hj => NNReal.coe_sub (hτ j (mem_range.1 hj)).2.1
  have hsum := (flowEuler_sum_steps_le (s := s₀) (t := Λ) hτ).trans
    (NNReal.coe_le_coe.2 (tsub_le_self (b := s₀)))
  rw [hsumeq] at hsum
  obtain ⟨hi, hle⟩ := hC b hb N τ hτ 0 (Nat.zero_le _) x (by
    simp only [h0, norm_zero, zero_pow hq0, integral_zero]
    exact ⟨integrable_zero _ _ _, le_max_right _ _⟩)
  simp only [h0, sub_zero] at hi hle
  refine ⟨hi, hle.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ (by positivity)) hC0)⟩
  · rw [← hsumeq]; exact sum_nonneg fun j _ => NNReal.coe_nonneg _
  · exact hsum

end MatrixChaos
