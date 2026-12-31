module

public import ScalarMultifractal.Stationary.State.Attainable
public import ScalarMultifractal.Stationary.State.Shells
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Tightness of the averaged laws (Section 10b.1, Step 2)

Source: `sections/10b-heights.tex:28`. The `s`th shells of the cubes of a word are independent with the law
`ρ`. For a compact set `K` with `ρ(Kᶜ)` small, a union bound over the words of length `n` and over the sets of
levels shows that almost surely, for large `n`, no word of length `n` has more than `δ n` shells outside `K`.
So almost surely the averaged laws of the states are tight, uniformly in the law `P` and in the laws
`R_n` which sample the digits. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Set PiNat Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Exports
open scoped ENNReal NNReal

namespace ScalarMultifractal.Stationary

open Classical in
/-- The number of the values `f_0, …, f_{n-1}` in `E` is at least `t` with probability at most `2^n q^t`. -/
private theorem measure_le_card_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    {f : ℕ → Ω → X} (hf : iIndepFun f μ) {E : Set X} (hE : MeasurableSet E) {q : ℝ≥0∞} (hq1 : q ≤ 1)
    (hq : ∀ j, μ (f j ⁻¹' E) ≤ q) (n : ℕ) (t : ℝ) :
    μ {ω | t ≤ ({j ∈ Finset.range n | f j ω ∈ E}.card : ℝ)} ≤ 2 ^ n * q ^ t := by
  let T := (Finset.range n).powerset.filter fun S ↦ t ≤ (S.card : ℝ)
  have hsub : {ω | t ≤ ({j ∈ Finset.range n | f j ω ∈ E}.card : ℝ)} ⊆
      ⋃ S ∈ T, ⋂ j ∈ S, f j ⁻¹' E := fun ω hω ↦ by
    refine mem_iUnion₂.2 ⟨{j ∈ Finset.range n | f j ω ∈ E},
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hω⟩, ?_⟩
    exact mem_iInter₂.2 fun j hj ↦ (Finset.mem_filter.1 hj).2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (q ^ t) fun S hS ↦ ?_).trans ?_
  · rw [hf.measure_inter_preimage_eq_mul S fun _ _ ↦ hE]
    refine (Finset.prod_le_pow_card _ _ q fun j _ ↦ hq j).trans ?_
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_ge hq1 (Finset.mem_filter.1 hS).2
  · rw [nsmul_eq_mul]
    refine mul_le_mul_left ?_ _
    calc (T.card : ℝ≥0∞) ≤ ((Finset.range n).powerset.card : ℕ) := by
          exact_mod_cast Finset.card_filter_le _ _
      _ = 2 ^ n := by rw [Finset.card_powerset, Finset.card_range]; push_cast; rfl

variable {d : ℕ} {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Nonempty A]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Nonempty A] in
private theorem cubeCentre_dependsOn (val : A → Vec d) (k : ℤ) (z : Vec d) (n : ℕ) :
    DependsOn (fun α ↦ cubeCentre val k z α n) (Iio n) := fun _ _ h ↦
  congrArg (z + ·) (Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.1 hj)])

omit [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
open Classical in
/-- **Few exceptional shells.** Almost surely, for all `s` and `δ > 0` there is a compact set `K` of
shells such that for every address and every `n` at most `δ n` of the `s`th shells of the first `n` visited
cubes lie outside `K`. -/
theorem ae_exists_isCompact_card_le (M : ABKModel d) (val : A → Vec d) (k : ℤ) (z : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (s : ℤ) (δ : ℝ), 0 < δ → ∃ K : Set (ShellField d), IsCompact K ∧
      ∀ (n : ℕ) (α : ℕ → A), ({j ∈ Finset.range n |
        cubeShells M.gamma ω (k - (j : ℕ)) (cubeCentre val k z α j) s ∉ K}.card : ℝ) ≤ δ * n := by
  suffices h : ∀ (s : ℤ) (m : ℕ), ∀ᵐ ω ∂M.P.toMeasure, ∃ K : Set (ShellField d), IsCompact K ∧
      ∀ (n : ℕ) (α : ℕ → A), ({j ∈ Finset.range n |
        cubeShells M.gamma ω (k - (j : ℕ)) (cubeCentre val k z α j) s ∉ K}.card : ℝ) ≤ 1 / ((m : ℝ) + 1) * n by
    filter_upwards [ae_all_iff.2 fun s ↦ ae_all_iff.2 (h s)] with ω hω s δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨K, hK, hK'⟩ := hω s m
    exact ⟨K, hK, fun n α ↦ (hK' n α).trans (mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg n))⟩
  intro s m
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let N : ℝ≥0∞ := Fintype.card A
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  let c : ℝ≥0∞ := (4 * N)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (by simp) hNt)
  have hc1 : c ≤ 1 := ENNReal.inv_le_one.2 <| by
    have : (1 : ℕ) ≤ 4 * Fintype.card A := by have := Fintype.card_pos (α := A); lia
    change (1 : ℝ≥0∞) ≤ 4 * (Fintype.card A : ℕ)
    exact_mod_cast this
  set q : ℝ≥0∞ := c ^ δ⁻¹
  have hq0 : 0 < q := ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) (hc1.trans_lt ENNReal.one_lt_top).ne
  have hq1 : q ≤ 1 := ENNReal.rpow_le_one hc1 (by positivity)
  obtain ⟨K, -, hK, hKq⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (μ := (ShellField.zeroShellLaw M.P).toMeasure) (measure_ne_top _ _) hq0.ne'
  rw [← compl_eq_univ_sdiff] at hKq
  obtain ⟨E, hE⟩ : ∃ E, E = Kᶜ := ⟨_, rfl⟩
  have hKm : MeasurableSet E := hE ▸ hK.isClosed.measurableSet.compl
  rw [← hE] at hKq
  let sh (ω : ℤ → ShellField d) (α : ℕ → A) (j : ℕ) : ShellField d :=
    cubeShells M.gamma ω (k - j) (cubeCentre val k z α j) s
  have hsh (ω : ℤ → ShellField d) (j : ℕ) : DependsOn (fun α ↦ sh ω α j) (Iio j) := fun _ _ h ↦
    congrArg (fun y ↦ cubeShells M.gamma ω (k - j) y s) (cubeCentre_dependsOn val k z j h)
  let bad (n : ℕ) (α : ℕ → A) : Set (ℤ → ShellField d) :=
    {ω | δ * n ≤ ({j ∈ Finset.range n | sh ω α j ∈ E}.card : ℝ)}
  have hbad (n : ℕ) (α : ℕ → A) : M.P.toMeasure (bad n α) ≤ (2 * c) ^ n := by
    refine (measure_le_card_le (iIndepFun_cubeShells M M.gamma k s fun j ↦ cubeCentre val k z α j) hKm hq1
      (fun j ↦ ?_) n (δ * n)).trans_eq ?_
    · rw [← Measure.map_apply (measurable_cubeShells _ _ _ _) hKm, map_cubeShells]
      exact hKq.le
    · rw [ENNReal.rpow_mul, ENNReal.rpow_inv_rpow hδ.ne', ENNReal.rpow_natCast, mul_pow]
  have hsum : ∑' n, M.P.toMeasure (⋃ v : Fin n → A, bad n (extendWord v)) ≠ ⊤ := by
    have hle (n : ℕ) : M.P.toMeasure (⋃ v : Fin n → A, bad n (extendWord v)) ≤ 2⁻¹ ^ n := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun v _ ↦ hbad n _).trans_eq ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
      congr 1
      have h2 : (2 * N) ≠ 0 := mul_ne_zero (by simp) hN0
      have h2t : (2 * N) ≠ ⊤ := ENNReal.mul_ne_top (by simp) hNt
      change N * (2 * (4 * N)⁻¹) = 2⁻¹
      rw [show (4 : ℝ≥0∞) * N = 2 * N * 2 by ring, ENNReal.mul_inv (.inl h2) (.inl h2t), ← mul_assoc, ← mul_assoc,
        mul_comm N 2, ENNReal.mul_inv_cancel h2 h2t, one_mul]
    refine ((ENNReal.tsum_le_tsum hle).trans_lt ?_).ne
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  let F : Set (ShellField d) := ⋃ j ∈ Finset.range n₀, range fun α ↦ sh ω α j
  have hF : F.Finite := (Finset.range n₀).finite_toSet.biUnion fun j _ ↦ finite_range_of_dependsOn (hsh ω j)
  obtain ⟨K', hK'⟩ : ∃ K', K' = K ∪ F := ⟨_, rfl⟩
  refine ⟨K', hK' ▸ hK.union hF.isCompact, fun n α ↦ ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · have hj (j : ℕ) (hj : j ∈ Finset.range n) : ¬cubeShells M.gamma ω (k - j) (cubeCentre val k z α j) s ∉ K' := by
      rw [not_not, hK']
      exact .inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 ((Finset.mem_range.1 hj).trans hn), α, rfl⟩)
    rw [Finset.filter_eq_empty_iff.2 hj, Finset.card_empty, Nat.cast_zero]
    positivity
  · have h := hn₀ n hn
    simp only [mem_iUnion, not_exists] at h
    have h1 : _ < δ * n := not_le.1 (h fun i ↦ α i)
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun j hj ↦ ?_)) h1.le
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hj1, ?_⟩
    by_contra hj3
    have e : sh ω (extendWord fun i : Fin n ↦ α i) j = sh ω α j := hsh ω j fun i hi ↦ by
      simp [extendWord, (mem_Iio.1 hi).trans (Finset.mem_range.1 hj1)]
    rw [e, hE] at hj3
    exact hj2 (hK' ▸ .inl (not_not.1 hj3))

/-- **Tightness.** Almost surely the averaged laws of the states at the first `n` visited cubes, for all
`n ≠ 0`, all laws `P` of the address and all laws `R` which sample the digits, are tight. -/
theorem ae_isTightMeasureSet_avgLaw (M : ABKModel d) (val : A → Vec d) (k : ℤ) (z : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure, IsTightMeasureSet {Q : Measure (State A (ℤ → ShellField d)) |
      ∃ (P R : AddressLaw A) (n : ℕ), n ≠ 0 ∧
        Q = avgLaw (fun i ↦ childShells (val i)) (P, cubeShells M.gamma ω k z) R n} := by
  classical
  filter_upwards [ae_exists_isCompact_card_le (A := A) M val k z] with ω hω
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℤ
  choose K hK hKn using fun s ↦ hω s (δ s) (NNReal.coe_pos.2 (hδ s))
  refine ⟨univ ×ˢ Set.pi univ K, isCompact_univ.prod (isCompact_univ_pi hK), ?_⟩
  rintro _ ⟨P, R, n, hn, rfl⟩
  set θ : A → (ℤ → ShellField d) → (ℤ → ShellField d) := fun i ↦ childShells (val i)
  have hsub : (univ ×ˢ Set.pi univ K : Set (State A (ℤ → ShellField d)))ᶜ ⊆ ⋃ s, {x | x.2 s ∉ K s} := by
    intro x hx
    simpa [mem_prod, Set.mem_pi] using hx
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun s ↦ ?_).trans hδε.le))
  have hE : MeasurableSet {x : State A (ℤ → ShellField d) | x.2 s ∉ K s} :=
    (hK s).isClosed.measurableSet.compl.preimage ((measurable_pi_apply s).comp measurable_snd)
  have hs (j : ℕ) := measurable_states θ (P, cubeShells M.gamma ω k z) j hE
  rw [coe_avgLaw θ _ R hn, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)]
  simp only [Measure.map_apply (measurable_states θ _ _) hE, ← lintegral_indicator_one (hs _)]
  rw [← lintegral_finsetSum _ fun j _ ↦ measurable_one.indicator (hs j)]
  refine (lintegral_mono fun α ↦ ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hα := hKn s n α
  simp only [indicator_apply, mem_preimage, mem_ofPred_eq, Pi.one_apply, Finset.sum_boole,
    θ, states_snd_cubeShells]
  have : (({j ∈ Finset.range n | cubeShells M.gamma ω (k - (j : ℕ)) (cubeCentre val k z α j) s ∉ K s}.card : ℝ≥0) :
      ℝ≥0∞) ≤ ((δ s * n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 (by exact_mod_cast hα)
  simpa using this

/-- Almost surely every sequence of averaged laws has a weakly convergent subsequence. -/
theorem ae_exists_subseq_tendsto_avgLaw (M : ABKModel d) (val : A → Vec d) (k : ℤ) (z : Vec d) :
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (P : AddressLaw A) (R : ℕ → AddressLaw A) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∃ (Q : ProbabilityMeasure (State A (ℤ → ShellField d))) (ψ : ℕ → ℕ), StrictMono ψ ∧
        Tendsto (fun l ↦ avgLaw (fun i ↦ childShells (val i)) (P, cubeShells M.gamma ω k z) (R (ψ l)) (φ (ψ l)))
          atTop (𝓝 Q) := by
  filter_upwards [ae_isTightMeasureSet_avgLaw (A := A) M val k z] with ω hω P R φ hφ
  let S : Set (ProbabilityMeasure (State A (ℤ → ShellField d))) :=
    {Q | ∃ R n, n ≠ 0 ∧ Q = avgLaw (fun i ↦ childShells (val i)) (P, cubeShells M.gamma ω k z) R n}
  have hS : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet <| hω.subset <| by
    rintro _ ⟨_, ⟨R, n, hn, rfl⟩, rfl⟩
    exact ⟨P, R, n, hn, rfl⟩
  obtain ⟨Q, -, ψ, hψ, h⟩ := hS.tendsto_subseq'
    (x := fun l ↦ avgLaw (fun i ↦ childShells (val i)) (P, cubeShells M.gamma ω k z) (R l) (φ l))
    (((hφ.eventually_ne_atTop 0).mono fun l hl ↦ subset_closure (show _ ∈ S from ⟨R l, φ l, hl, rfl⟩)).frequently)
  exact ⟨Q, ψ, hψ, h⟩

end ScalarMultifractal.Stationary
