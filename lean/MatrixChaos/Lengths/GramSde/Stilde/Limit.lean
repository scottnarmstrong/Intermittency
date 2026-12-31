module

public import MatrixChaos.Lengths.GramSde.Stilde.Process
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Lengths.GramSde.Eq.Step

/-! # Existence of the integral process

Under the standing hypotheses (`S` a Brownian driver on every `[0, Λ]` adapted to `𝓕` with increments
independent of the past, `O` orthogonal, `𝓕`-adapted, almost surely continuous), the cell sums
`gramZ S O m (gramJ m t) 0 t` converge in `L²` as `m → ∞`, for every `t`, and the limit `M` has the
increments `M_t - M_s = lim_n ∑_k O_{τ_k}ᵗ ΔS_k O_{τ_k}` over the uniform partitions of `[s, t]`.
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {C₀ : ℝ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

section
variable (hB : ∀ Λ : ℝ≥0, IsEulerDriver P Λ C₀ S Sig) (hSa : ∀ t, Measurable[𝓕 t] (S t))
  (hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
  (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))
  (hOc : ∀ᵐ ω ∂P, Continuous fun t => O t ω)

include hOrth in
theorem gram_frobNorm_orth_le (t : ℝ≥0) (ω : Ω) : frobNorm (O t ω) ≤ Real.sqrt d :=
  (Real.abs_le_sqrt (frobNorm_sq_of_orth (hOrth t ω)).le).trans' (le_abs_self _)

include hB hSa hind hOrth hOa in
/-- The cell sums are square integrable. -/
theorem gram_memLp_cell (m J : ℕ) {s t : ℝ≥0} (ht : t ≤ gramGrid m J) (hst : s ≤ t) :
    ∀ i j, MemLp (fun ω => gramZ S O m J s t ω i j) 2 P := by
  have hs : s ≤ gramGrid m J := hst.trans ht
  have key := gramPieces_energy_le (𝓕 := 𝓕) (hB (gramGrid m J)) (fun t _ => hSa t)
    (fun s t hst _ => hind s t hst) (lo := fun j => gramCell m j s) (hi := fun j => gramCell m j t)
    (fun j => gramCell_mono m j hst) (fun j => (gramCell_le m j t).trans (le_gramCell m (j + 1) s)) J
    (by rw [gramCell_of_le m J hs]) (fun j ω => (O (gramGrid m j) ω)ᵀ) (fun j ω => O (gramGrid m j) ω)
    (fun j ω => O (gramGrid m j) ω) (K := d) (Nat.cast_nonneg d)
    (fun j _ => gram_measurable_transpose ((hOa _).mono (𝓕.mono (le_gramCell m j s)) le_rfl))
    (fun j _ => (hOa _).mono (𝓕.mono (le_gramCell m j s)) le_rfl)
    (fun j _ => (hOa _).mono (𝓕.mono (le_gramCell m j s)) le_rfl)
    (fun j _ a b => MemLp.of_bound ((((hOa _).mono (𝓕.le _) le_rfl).eval_matrix (i := a)
      (j := b)).aestronglyMeasurable) (Real.sqrt d) (.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_frobNorm _ a b).trans (gram_frobNorm_orth_le hOrth _ ω)))
    (fun j _ ω => by
      rw [gram_frobNorm_transpose, frobNorm_sq_of_orth (hOrth _ _)])
  exact key.1

include hB hSa hind hOrth hOa hOc in
/-- The partition sums are `L²`-close to the cell sums once the mesh and the cells are fine. -/
theorem gram_close_sums {s t : ℝ≥0} (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (τ : ℕ → ℝ≥0) (N m : ℕ), Monotone τ → τ 0 = s → τ N = t →
      (∀ k < N, (τ (k + 1) : ℝ) - τ k ≤ δ) → (1 / 2 : ℝ) ^ m ≤ δ →
      (∀ i j, MemLp (fun ω => (gramSum S O τ N ω - gramZ S O m (gramJ m t) s t ω) i j) 2 P) ∧
        energy P (fun ω => gramSum S O τ N ω - gramZ S O m (gramJ m t) s t ω) ≤ ε := by
  have hOm (u : ℝ≥0) : Measurable (O u) := (hOa u).mono (𝓕.le u) le_rfl
  have hvr : 0 ≤ varianceRate d C₀ := varianceRate_nonneg
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst)
  have hD : (0 : ℝ) < 4 * d * varianceRate d C₀ * ((t : ℝ) - s) + 1 := by positivity
  obtain ⟨δ₀, hδ₀, hmod⟩ := gram_modulus hOm (gram_frobNorm_orth_le hOrth) hOc (t + 1)
    (show 0 < ε / (4 * d * varianceRate d C₀ * ((t : ℝ) - s) + 1) by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun τ N m hτ h0 hN hmesh hm => ?_⟩
  have hJT : gramGrid m (gramJ m t) ≤ t + 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (gramGrid_gramJ_le m t).trans (by linarith [hm.trans (min_le_right δ₀ 1)])
  have h := gram_partition_close (hB (t + 1)) (fun u _ => hSa u) (fun a b hab _ => hind a b hab)
    hOrth hOa (T := t + 1) le_rfl (ε := ε / (4 * d * varianceRate d C₀ * ((t : ℝ) - s) + 1))
    (δ := min δ₀ 1) (fun u hu v hv huv => hmod u hu v hv (huv.trans (min_le_left _ _))) hτ N m
    (gramJ m t) (hN ▸ le_gramGrid_gramJ m t) hJT hmesh hm
  rw [h0, hN] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have : 4 * (d : ℝ) * varianceRate d C₀ * (ε / (4 * d * varianceRate d C₀ * ((t : ℝ) - s) + 1)) *
      ((t : ℝ) - s) = ε * ((4 * d * varianceRate d C₀ * ((t : ℝ) - s)) /
        (4 * d * varianceRate d C₀ * ((t : ℝ) - s) + 1)) := by ring
  rw [this]
  exact mul_le_of_le_one_right hε.le ((div_le_one hD).2 (by linarith))

include hB hSa hind hOrth hOa hOc in
/-- The cell sums over the dyadic grids of `[0, t]` converge in `L²`. -/
theorem gram_exists_cell_limit (t : ℝ≥0) :
    ∃ L : Ω → Matrix (Fin d) (Fin d) ℝ, Measurable L ∧
      TendstoInL2 P (fun m => gramZ S O m (gramJ m t) 0 t) atTop L := by
  have hA (m : ℕ) := gram_memLp_cell hB hSa hind hOrth hOa m (gramJ m t) (le_gramGrid_gramJ m t)
    (zero_le : (0 : ℝ≥0) ≤ t)
  refine gram_exists_tendstoInL2 hA fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := gram_close_sums hB hSa hind hOrth hOa hOc (zero_le : (0 : ℝ≥0) ≤ t)
    (show 0 < ε / 4 by positivity)
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ (t : ℝ) / N ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
    refine ⟨N, ?_, ?_⟩
    · have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      exact_mod_cast this
    · have hNp : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
      rw [div_le_iff₀ hNp]
      rw [div_lt_iff₀ hδ] at hN
      linarith
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m₀, fun n hn m hm => ?_⟩
  have hp (k : ℕ) (hk : m₀ ≤ k) : (1 / 2 : ℝ) ^ k ≤ δ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hm₀.le
  have hmesh (k : ℕ) (_ : k < N) : (gramUnif 0 t N (k + 1) : ℝ) - gramUnif 0 t N k ≤ δ := by
    rw [gramUnif_step zero_le]; simpa using hN
  have a1 := h (gramUnif 0 t N) N n (gramUnif_mono N) (gramUnif_zero _ _ _)
    (gramUnif_last zero_le hN0) hmesh (hp n hn)
  have a2 := h (gramUnif 0 t N) N m (gramUnif_mono N) (gramUnif_zero _ _ _)
    (gramUnif_last zero_le hN0) hmesh (hp m hm)
  have hfin := gram_close_final (f := fun ω => gramZ S O n (gramJ n t) 0 t ω - gramZ S O m (gramJ m t) 0 t ω)
    (V₁ := fun ω => gramSum S O (gramUnif 0 t N) N ω - gramZ S O m (gramJ m t) 0 t ω)
    (V₂ := fun ω => (-1 : ℝ) • (gramSum S O (gramUnif 0 t N) N ω - gramZ S O n (gramJ n t) 0 t ω))
    (B := ε / 4) a2.1 (fun i j => by
      simpa only [Matrix.smul_apply, smul_eq_mul] using (a1.1 i j).const_mul (-1 : ℝ))
    a2.2 (by rw [gram_energy_smul]; simpa using a1.2) (fun ω => by simp)
  exact hfin.2.trans (le_of_eq (by ring))

end

end MatrixChaos
