module

public import MatrixChaos.Lengths.GramSde.Stilde.Pieces
public import MatrixChaos.Lengths.GramSde.Stilde.Clamp
import MatrixChaos.Lengths.GramSde.Eq.Step
import MatrixChaos.Lengths.GramSde.Eq.Orth

/-! # A partition sum is close to the cell sum of a fine dyadic grid

Let `O` be orthogonal-valued and adapted, with `E|O_u - O_v|² ≤ ε` for `|u - v| ≤ δ`.  For a partition
`τ_0 ≤ ⋯ ≤ τ_N` of mesh `≤ δ` and a dyadic cell `2^{-m} ≤ δ`, the energy of
`∑_k O_{τ_k}ᵗ ΔS_k O_{τ_k} - ∑_j O_{g_j}ᵗ (S_{c_j τ_N} - S_{c_j τ_0}) O_{g_j}` is at most
`4 d · vr · ε (τ_N - τ_0)`.  Both sums are rewritten over the cells `[τ_k, τ_{k+1}] ∩ [g_j, g_{j+1}]`
(ordered cell by cell, `i = jN + k`), where the difference is a sum of two predictable sandwiches
`(O_{τ_k} - O_{g_j})ᵗ ΔS O_{τ_k} + O_{g_j}ᵗ ΔS (O_{τ_k} - O_{g_j})`; the isometry over pieces with gaps
(`gramPieces_energy_le`) bounds both.
-/

public section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

theorem gramGrid_coe (m j : ℕ) : (gramGrid m j : ℝ) = j / 2 ^ m := by simp [gramGrid]

private theorem gram_sum_range_mul {A : Type*} [AddCommMonoid A] (J N : ℕ) (f : ℕ → A) :
    ∑ i ∈ range (J * N), f i = ∑ j ∈ range J, ∑ k ∈ range N, f (j * N + k) := by
  induction J with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem gram_div_mod {N : ℕ} (hN : 0 < N) (j : ℕ) {k : ℕ} (hk : k < N) :
    (j * N + k) / N = j ∧ (j * N + k) % N = k := by
  exact (Nat.div_mod_unique hN).2 ⟨by ring, hk⟩

theorem gram_measurable_transpose {m : MeasurableSpace Ω}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable[m] A) : Measurable[m] fun ω => (A ω)ᵀ := by
  let := m
  refine Measurable.of_eval_matrix _ fun i j => ?_
  exact hA.eval_matrix (i := j) (j := i)

open EulerL2 in
theorem gram_close_final {V₁ V₂ f : Ω → Matrix (Fin d) (Fin d) ℝ} {B : ℝ}
    (h₁ : ∀ i j, MemLp (fun ω => V₁ ω i j) 2 P) (h₂ : ∀ i j, MemLp (fun ω => V₂ ω i j) 2 P)
    (e₁ : energy P V₁ ≤ B) (e₂ : energy P V₂ ≤ B) (hf : ∀ ω, f ω = V₁ ω + V₂ ω) :
    (∀ i j, MemLp (fun ω => f ω i j) 2 P) ∧ energy P f ≤ 4 * B := by
  have hf' : f = fun ω => V₁ ω + V₂ ω := funext hf
  subst hf'
  exact ⟨fun i j => (h₁ i j).add (h₂ i j), (energy_add_le h₁ h₂).trans (by linarith)⟩

open EulerL2 in
/-- **A partition sum is close to the fine cell sum.** See the module docstring. -/
theorem gram_partition_close (hB : IsEulerDriver P Λ C₀ S Sig)
    (hSa : ∀ t ≤ Λ, Measurable[𝓕 t] (S t))
    (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
      Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
    {O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1)
    (hOa : ∀ t, Measurable[𝓕 t] (O t)) {T : ℝ≥0} (hT : T ≤ Λ) {ε δ : ℝ}
    (hmod : ∀ u ≤ T, ∀ v ≤ T, |(u : ℝ) - v| ≤ δ → energy P (fun ω => O u ω - O v ω) ≤ ε)
    {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (N m J : ℕ) (hJ : τ N ≤ gramGrid m J)
    (hJT : gramGrid m J ≤ T) (hmesh : ∀ k < N, (τ (k + 1) : ℝ) - τ k ≤ δ)
    (hm : (1 / 2 : ℝ) ^ m ≤ δ) :
    (∀ i j, MemLp (fun ω => (gramSum S O τ N ω - gramZ S O m J (τ 0) (τ N) ω) i j) 2 P) ∧
      energy P (fun ω => gramSum S O τ N ω - gramZ S O m J (τ 0) (τ N) ω) ≤
        4 * d * varianceRate d C₀ * ε * ((τ N : ℝ) - τ 0) := by
  classical
  have := hB.isProbabilityMeasure
  have hgJ : ∀ k ≤ N, τ k ≤ gramGrid m J := fun k hk => (hτ hk).trans hJ
  have hgT : ∀ j ≤ J, gramGrid m j ≤ T := fun j hj => (gramGrid_mono m hj).trans hJT
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz (ω : Ω) : gramSum S O τ 0 ω - gramZ S O m J (τ 0) (τ 0) ω = 0 := by
      simp [gramSum, gramZ]
    simp only [hz, Matrix.zero_apply]
    exact ⟨fun _ _ => memLp_const _, by simp [energy, frobNorm, frob]⟩
  -- the pieces `i = j N + k`
  let lo (i : ℕ) : ℝ≥0 := gramCell m (i / N) (τ (i % N))
  let hi (i : ℕ) : ℝ≥0 := gramCell m (i / N) (τ (i % N + 1))
  have hlh (i : ℕ) : lo i ≤ hi i := gramCell_mono m _ (hτ (Nat.le_succ _))
  have hgap (i : ℕ) : hi i ≤ lo (i + 1) := by
    by_cases h : i % N + 1 < N
    · have e : i + 1 = i / N * N + (i % N + 1) := by
        have := Nat.div_add_mod i N; rw [mul_comm] at this; linarith
      have h' := gram_div_mod hN (i / N) h
      rw [← e] at h'
      simp only [lo, hi, h'.1, h'.2]; exact le_rfl
    · have hk : i % N + 1 = N := by have := Nat.mod_lt i hN; omega
      have e : i + 1 = (i / N + 1) * N + 0 := by
        have := Nat.div_add_mod i N; rw [mul_comm] at this; rw [Nat.add_zero]; nlinarith
      have h' := gram_div_mod hN (i / N + 1) hN
      rw [← e] at h'
      simp only [lo, hi, h'.1, h'.2, hk]
      exact (gramCell_le m _ _).trans (le_gramCell m _ _)
  have hloN : lo (J * N) ≤ Λ := by
    have h' := gram_div_mod hN J hN
    rw [Nat.add_zero] at h'
    simp only [lo, h'.1, h'.2]
    have : gramCell m J (τ 0) = gramGrid m J := by
      unfold gramCell gramClamp
      exact max_eq_left ((min_le_left _ _).trans (hgJ 0 (Nat.zero_le _)))
    rw [this]; exact (hgT J le_rfl).trans hT
  -- nonempty pieces: the weights are close
  have hne (i : ℕ) (hi' : i < J * N) (hlt : lo i < hi i) :
      τ (i % N) ≤ gramGrid m (i / N + 1) ∧ τ (i % N) ≤ T ∧ gramGrid m (i / N) ≤ T ∧
        |(τ (i % N) : ℝ) - gramGrid m (i / N)| ≤ δ := by
    have hj : i / N < J := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi')
    have hk : i % N < N := Nat.mod_lt i hN
    have h1 : τ (i % N) < gramGrid m (i / N + 1) := by
      by_contra h
      replace h := not_lt.mp h
      have e1 := gramCell_of_ge m (i / N) h
      have e2 := gramCell_of_ge m (i / N) (h.trans (hτ (Nat.le_succ (i % N))))
      exact absurd hlt (by simp only [lo, hi, e1, e2, lt_self_iff_false, not_false_eq_true])
    have h2 : gramGrid m (i / N) < τ (i % N + 1) := by
      by_contra h
      replace h := not_lt.mp h
      have e1 := gramCell_of_le m (i / N) ((hτ (Nat.le_succ (i % N))).trans h)
      have e2 := gramCell_of_le m (i / N) h
      exact absurd hlt (by simp only [lo, hi, e1, e2, lt_self_iff_false, not_false_eq_true])
    refine ⟨h1.le, (hτ (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hk))).trans (hgJ N le_rfl) |>.trans hJT,
      hgT _ hj.le, ?_⟩
    have hstep : (gramGrid m (i / N + 1) : ℝ) - gramGrid m (i / N) = (1 / 2 : ℝ) ^ m := by
      rw [gramGrid_coe, gramGrid_coe, _root_.one_div_pow, Nat.cast_add, Nat.cast_one]; ring
    have hm1 := hmesh (i % N) hk
    have hδ : 0 ≤ δ := le_trans (by positivity) hm
    rw [abs_le]
    by_cases hc : gramGrid m (i / N) ≤ τ (i % N)
    · refine ⟨by have : (gramGrid m (i / N) : ℝ) ≤ τ (i % N) := hc; linarith, ?_⟩
      have : (τ (i % N) : ℝ) < gramGrid m (i / N + 1) := h1
      linarith
    · replace hc := not_le.mp hc
      have : (τ (i % N) : ℝ) < gramGrid m (i / N) := hc
      have h2' : (gramGrid m (i / N) : ℝ) < τ (i % N + 1) := h2
      constructor <;> linarith
  -- weights, zero unless the cell lies after `τ_k`
  let w (F : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (i : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
    if τ (i % N) ≤ gramGrid m (i / N + 1) then F i ω else 0
  let Oτ (i : ℕ) (ω : Ω) := O (τ (i % N)) ω
  let Og (i : ℕ) (ω : Ω) := O (gramGrid m (i / N)) ω
  let Z := w fun i ω => Oτ i ω - Og i ω
  have hwa (F : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
      (hF : ∀ i, τ (i % N) ≤ gramGrid m (i / N + 1) → Measurable[𝓕 (lo i)] (F i)) (i : ℕ) :
      Measurable[𝓕 (lo i)] (w F i) := by
    by_cases h : τ (i % N) ≤ gramGrid m (i / N + 1)
    · simpa only [w, h, ite_true] using hF i h
    · simp only [w, h, ite_false]; exact measurable_const
  have hOτ (i : ℕ) (h : τ (i % N) ≤ gramGrid m (i / N + 1)) : Measurable[𝓕 (lo i)] (Oτ i) := by
    refine (hOa _).mono (𝓕.mono ?_) le_rfl
    unfold lo gramCell gramClamp
    rw [min_eq_left h]; exact le_max_right _ _
  have hOg (i : ℕ) : Measurable[𝓕 (lo i)] (Og i) :=
    (hOa _).mono (𝓕.mono (le_gramCell m _ _)) le_rfl
  have hsub {m' : MeasurableSpace Ω} {A B : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable[m'] A)
      (hB : Measurable[m'] B) : Measurable[m'] fun ω => A ω - B ω := euler_measurable_sub hA hB
  have hidx {j k : ℕ} (hk : k < N) :
      lo (j * N + k) = gramCell m j (τ k) ∧ hi (j * N + k) = gramCell m j (τ (k + 1)) ∧
        (τ ((j * N + k) % N) ≤ gramGrid m ((j * N + k) / N + 1) ↔ τ k ≤ gramGrid m (j + 1)) := by
    obtain ⟨h1, h2⟩ := gram_div_mod hN j hk
    simp [lo, hi, h1, h2]
  have hD0 {j k : ℕ} (h : ¬ τ k ≤ gramGrid m (j + 1)) (ω : Ω) :
      S (gramCell m j (τ (k + 1))) ω - S (gramCell m j (τ k)) ω = 0 := by
    have h' := (not_le.mp h).le
    rw [gramCell_of_ge m j h', gramCell_of_ge m j (h'.trans (hτ (Nat.le_succ k))), sub_self]
  have hid (ω : Ω) : gramSum S O τ N ω - gramZ S O m J (τ 0) (τ N) ω =
      ∑ i ∈ range (J * N), (w (fun i ω => (Oτ i ω - Og i ω)ᵀ) i ω *
          (S (hi i) ω - S (lo i) ω) * w Oτ i ω +
        w (fun i ω => (Og i ω)ᵀ) i ω * (S (hi i) ω - S (lo i) ω) * Z i ω) := by
    have h1 : gramSum S O τ N ω = ∑ j ∈ range J, ∑ k ∈ range N, (O (τ k) ω)ᵀ *
        (S (gramCell m j (τ (k + 1))) ω - S (gramCell m j (τ k)) ω) * O (τ k) ω := by
      unfold gramSum
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      exact (gramClamp_telescope (fun t => S t ω) m J (hgJ k (mem_range.1 hk).le)
        (hgJ (k + 1) (mem_range.1 hk))).symm
    have h2 : gramZ S O m J (τ 0) (τ N) ω = ∑ j ∈ range J, ∑ k ∈ range N, (O (gramGrid m j) ω)ᵀ *
        (S (gramCell m j (τ (k + 1))) ω - S (gramCell m j (τ k)) ω) * O (gramGrid m j) ω := by
      unfold gramZ
      refine sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      exact (Finset.sum_range_sub (fun k => S (gramCell m j (τ k)) ω) N).symm
    rw [h1, h2, ← sum_sub_distrib, gram_sum_range_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨e1, e2, e3⟩ := hidx (j := j) (mem_range.1 hk)
    by_cases hc : τ k ≤ gramGrid m (j + 1)
    · have hc' := e3.2 hc
      simp only [Z, w, e1, e2, hc', ite_true, Oτ, Og]
      obtain ⟨h1, h2⟩ := gram_div_mod hN j (mem_range.1 hk)
      simp only [h1, h2, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    · have hc' : ¬ τ ((j * N + k) % N) ≤ gramGrid m ((j * N + k) / N + 1) := fun h => hc (e3.1 h)
      simp only [Z, w, hc', ite_false, e1, e2, hD0 hc, Matrix.mul_zero, Matrix.zero_mul, sub_self,
        add_zero]
  have hOb (t : ℝ≥0) (ω : Ω) : frobNorm (O t ω) ≤ Real.sqrt d := by
    have := frobNorm_sq_of_orth (hOrth t ω)
    exact (Real.abs_le_sqrt this.le).trans' (le_abs_self _)
  have hZ₂ (i : ℕ) (hi' : i < J * N) (a b : Fin d) : MemLp (fun ω => Z i ω a b) 2 P := by
    refine MemLp.of_bound ((((hwa _ (fun i h => hsub (hOτ i h) (hOg i)) i).mono (𝓕.le _) le_rfl).eval_matrix
      (i := a) (j := b)).aestronglyMeasurable) (2 * Real.sqrt d) (.of_forall fun ω => ?_)
    by_cases h : τ (i % N) ≤ gramGrid m (i / N + 1)
    · simp only [Z, w, h, ite_true, Matrix.sub_apply, Oτ, Og, Real.norm_eq_abs]
      have h1 := (abs_apply_le_frobNorm (O (τ (i % N)) ω) a b).trans (hOb _ ω)
      have h2 := (abs_apply_le_frobNorm (O (gramGrid m (i / N)) ω) a b).trans (hOb _ ω)
      exact (abs_sub _ _).trans (by linarith)
    · simp only [Z, w, h, ite_false, Matrix.zero_apply, norm_zero]; positivity
  have hb1 (i : ℕ) (ω : Ω) : frobNorm (w (fun i ω => (Oτ i ω - Og i ω)ᵀ) i ω) ^ 2 * frobNorm (w Oτ i ω) ^ 2 ≤
      (d : ℝ) * frobNorm (Z i ω) ^ 2 := by
    by_cases h : τ (i % N) ≤ gramGrid m (i / N + 1)
    · simp only [Z, w, h, ite_true, gram_frobNorm_transpose, Oτ]
      rw [frobNorm_sq_of_orth (hOrth _ _)]; exact le_of_eq (by ring)
    · simp [Z, w, h, frobNorm, frob]
  have hb2 (i : ℕ) (ω : Ω) : frobNorm (w (fun i ω => (Og i ω)ᵀ) i ω) ^ 2 * frobNorm (Z i ω) ^ 2 ≤
      (d : ℝ) * frobNorm (Z i ω) ^ 2 := by
    by_cases h : τ (i % N) ≤ gramGrid m (i / N + 1)
    · simp only [w, h, ite_true, gram_frobNorm_transpose, Og]
      rw [frobNorm_sq_of_orth (hOrth _ _)]
    · simp [Z, w, h, frobNorm, frob]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k1 := gramPieces_energy_le hB hSa hind hlh hgap (J * N) hloN
    (w fun i ω => (Oτ i ω - Og i ω)ᵀ) (w Oτ) Z hd0
    (fun i _ => hwa _ (fun i h => gram_measurable_transpose (hsub (hOτ i h) (hOg i))) i)
    (fun i _ => hwa _ hOτ i) (fun i _ => hwa _ (fun i h => hsub (hOτ i h) (hOg i)) i) hZ₂
    (fun i _ ω => hb1 i ω)
  have k2 := gramPieces_energy_le hB hSa hind hlh hgap (J * N) hloN
    (w fun i ω => (Og i ω)ᵀ) Z Z hd0
    (fun i _ => hwa _ (fun i _ => gram_measurable_transpose (hOg i)) i)
    (fun i _ => hwa _ (fun i h => hsub (hOτ i h) (hOg i)) i)
    (fun i _ => hwa _ (fun i h => hsub (hOτ i h) (hOg i)) i) hZ₂ (fun i _ ω => hb2 i ω)
  have hsumlen : ∑ i ∈ range (J * N), ((hi i : ℝ) - lo i) = (τ N : ℝ) - τ 0 := by
    rw [gram_sum_range_mul]
    have : ∀ j ∈ range J, ∑ k ∈ range N, ((hi (j * N + k) : ℝ) - lo (j * N + k)) =
        (gramCell m j (τ N) : ℝ) - gramCell m j (τ 0) := by
      intro j _
      rw [← Finset.sum_range_sub (fun k => (gramCell m j (τ k) : ℝ)) N]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨e1, e2, -⟩ := hidx (j := j) (mem_range.1 hk)
      rw [e1, e2]
    rw [sum_congr rfl this]
    exact gramClamp_telescope (fun t : ℝ≥0 => (t : ℝ)) m J (hgJ 0 (Nat.zero_le _)) (hgJ N le_rfl)
  have hvr : 0 ≤ varianceRate d C₀ := varianceRate_nonneg
  have hterm (i : ℕ) (hi' : i < J * N) :
      (d : ℝ) * (varianceRate d C₀ * ((hi i : ℝ) - lo i)) * energy P (Z i) ≤
        d * varianceRate d C₀ * ε * ((hi i : ℝ) - lo i) := by
    have hnn : (0 : ℝ) ≤ (hi i : ℝ) - lo i := sub_nonneg.2 (by exact_mod_cast hlh i)
    by_cases hlt : lo i < hi i
    · obtain ⟨hc, hτT, hgT', hdist⟩ := hne i hi' hlt
      have hZe : Z i = fun ω => O (τ (i % N)) ω - O (gramGrid m (i / N)) ω := by
        funext ω; simp [Z, w, hc, Oτ, Og]
      have := hmod _ hτT _ hgT' hdist
      rw [hZe]
      calc _ ≤ (d : ℝ) * (varianceRate d C₀ * ((hi i : ℝ) - lo i)) * ε :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    · have : (hi i : ℝ) - lo i = 0 := by
        have := le_antisymm (hlh i) (not_lt.mp hlt)
        rw [this, sub_self]
      simp [this]
  have hE (E : ℝ) (hE : E ≤ ∑ k ∈ range (J * N), (d : ℝ) * (varianceRate d C₀ *
      ((hi k : ℝ) - lo k)) * energy P (Z k)) : E ≤ d * varianceRate d C₀ * ε * ((τ N : ℝ) - τ 0) := by
    refine hE.trans ?_
    rw [← hsumlen, Finset.mul_sum]
    exact sum_le_sum fun i hi' => hterm i (mem_range.1 hi')
  have hfin := gram_close_final (f := fun ω => gramSum S O τ N ω - gramZ S O m J (τ 0) (τ N) ω)
    k1.1 k2.1 (hE _ k1.2) (hE _ k2.2) (fun ω => by rw [hid, sum_add_distrib])
  refine ⟨hfin.1, hfin.2.trans (le_of_eq ?_)⟩
  ring

end MatrixChaos
