module

public import MatrixChaos.Lengths.GramSde.Stilde.Limit
import MatrixChaos.Lengths.GramSde.Eq.Orth

/-! # The increments of the integral process are the limits of the Riemann sums

`M_t - M_s = lim_n ∑_k O_{τ_k}ᵗ ΔS_k O_{τ_k}` in `L²`, over the uniform partitions `τ` of `[s, t]` into
`2^n` steps (the sums of `stochSum`, `θ = 0`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {C₀ : ℝ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

omit [IsProbabilityMeasure P] in
/-- Differences of `L²` limits. -/
theorem gram_tendstoInL2_sub {ι : Type*} {l : Filter ι} {A B : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {L L' : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ n i j, MemLp (fun ω => A n ω i j) 2 P)
    (hB : ∀ n i j, MemLp (fun ω => B n ω i j) 2 P) (h : TendstoInL2 P A l L)
    (h' : TendstoInL2 P B l L') :
    TendstoInL2 P (fun n ω => A n ω - B n ω) l (fun ω => L ω - L' ω) := by
  refine gram_tendstoInL2_of_energy (fun i j => (h.1 i j).sub (h'.1 i j))
    (.of_forall fun n i j => (hA n i j).sub (hB n i j)) fun ε hε => ?_
  filter_upwards [gram_energy_of_tendstoInL2 hA h (ε / 4) (by positivity),
    gram_energy_of_tendstoInL2 hB h' (ε / 4) (by positivity)] with n h1 h2
  have := gram_close_final (f := fun ω => A n ω - B n ω - (L ω - L' ω))
    (V₁ := fun ω => A n ω - L ω) (V₂ := fun ω => (-1 : ℝ) • (B n ω - L' ω)) (B := ε / 4)
    (fun i j => (hA n i j).sub (h.1 i j))
    (fun i j => by
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Pi.sub_apply] using
        ((hB n i j).sub (h'.1 i j)).const_mul (-1 : ℝ))
    h1 (by rw [gram_energy_smul]; simpa using h2) (fun ω => by simp; abel)
  exact this.2.trans (le_of_eq (by ring))

section
variable (hB : ∀ Λ : ℝ≥0, IsEulerDriver P Λ C₀ S Sig) (hSa : ∀ t, Measurable[𝓕 t] (S t))
  (hind : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P)
  (hOrth : ∀ t ω, (O t ω)ᵀ * O t ω = 1) (hOa : ∀ t, Measurable[𝓕 t] (O t))
  (hOc : ∀ᵐ ω ∂P, Continuous fun t => O t ω)

include hB hSa hind hOrth hOa hOc in
/-- **The integral process.** -/
theorem gram_exists_process :
    ∃ M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ t, Measurable (M t)) ∧
      (∀ᵐ ω ∂P, M 0 ω = 0) ∧ ∀ s t, s ≤ t →
        TendstoInL2 P (fun n : ℕ => fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω)
          atTop (fun ω => M t ω - M s ω) := by
  choose L hLm hL using gram_exists_cell_limit hB hSa hind hOrth hOa hOc
  have hZ (m : ℕ) (s t : ℝ≥0) (hst : s ≤ t) := gram_memLp_cell hB hSa hind hOrth hOa m (gramJ m t)
    (le_gramGrid_gramJ m t) hst
  refine ⟨L, hLm, ?_, fun s t hst => ?_⟩
  · have h0 := hL 0
    have hz : (fun (m : ℕ) (ω : Ω) => gramZ S O m (gramJ m 0) 0 0 ω) = fun _ _ => 0 := by
      funext m ω; simp [gramZ]
    rw [hz] at h0
    have : ∀ i j, ∀ᵐ ω ∂P, L 0 ω i j = 0 := fun i j => by
      have h1 := h0.2 i j
      rw [tendsto_const_nhds_iff] at h1
      simp only [Matrix.zero_apply, zero_sub] at h1
      have h2 := (eLpNorm_eq_zero_iff (f := fun ω => -L 0 ω i j) two_ne_zero).1 h1
      filter_upwards [h2] with ω hω
      simpa using hω
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (this i)] with ω hω
    exact funext fun i => funext fun j => hω i j
  · -- the cell sums over `[s, t]` converge to `L t - L s`
    have hcell : TendstoInL2 P (fun m => gramZ S O m (gramJ m t) s t) atTop (fun ω => L t ω - L s ω) := by
      have hdiff (m : ℕ) (ω : Ω) : gramZ S O m (gramJ m t) s t ω =
          gramZ S O m (gramJ m t) 0 t ω - gramZ S O m (gramJ m s) 0 s ω := by
        rw [gramZ_add S O m (gramJ m t) 0 s t ω,
          gramZ_extend S O (gramJ_mono m hst) zero_le (le_gramGrid_gramJ m s) ω]
        abel
      have hfun : (fun m => gramZ S O m (gramJ m t) s t) =
          fun m ω => gramZ S O m (gramJ m t) 0 t ω - gramZ S O m (gramJ m s) 0 s ω :=
        funext fun m => funext fun ω => hdiff m ω
      rw [hfun]
      exact gram_tendstoInL2_sub (fun m => hZ m 0 t zero_le) (fun m => hZ m 0 s zero_le) (hL t) (hL s)
    have hZst (m : ℕ) := hZ m s t hst
    have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        (∀ i j, MemLp (fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω i j) 2 P) ∧
        energy P (fun ω => stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω -
          (L t ω - L s ω)) ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := gram_close_sums hB hSa hind hOrth hOa hOc hst (show 0 < ε / 4 by positivity)
      obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, ((t : ℝ) - s) / ((2 ^ n : ℕ) : ℝ) ≤ δ := by
        refine ⟨⌈((t : ℝ) - s) / δ⌉₊, fun n hn => ?_⟩
        have h1 : ((t : ℝ) - s) / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        have h2 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hδ] at h1
        nlinarith [h1, h2, hδ]
      obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      have hcellE := gram_energy_of_tendstoInL2 hZst hcell (ε / 4) (by positivity)
      obtain ⟨m, hm1, hm2⟩ := (hcellE.and (eventually_ge_atTop m₁)).exists
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hmesh (k : ℕ) (_ : k < 2 ^ n) :
          (gramUnif s t (2 ^ n) (k + 1) : ℝ) - gramUnif s t (2 ^ n) k ≤ δ := by
        rw [gramUnif_step hst]; exact hn₀ n hn
      have a := h (gramUnif s t (2 ^ n)) (2 ^ n) m (gramUnif_mono _) (gramUnif_zero _ _ _)
        (gramUnif_last hst (by positivity)) hmesh
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2).trans hm₁.le)
      have hsm (ω : Ω) : stochSum 0 S (fun u ω => (O u ω)ᵀ) O s t (2 ^ n) ω =
          gramSum S O (gramUnif s t (2 ^ n)) (2 ^ n) ω := gramSum_eq_stochSum S O s t (2 ^ n) ω
      simp only [hsm]
      have hfin := gram_close_final
        (f := fun ω => gramSum S O (gramUnif s t (2 ^ n)) (2 ^ n) ω - (L t ω - L s ω))
        (V₁ := fun ω => gramSum S O (gramUnif s t (2 ^ n)) (2 ^ n) ω - gramZ S O m (gramJ m t) s t ω)
        (V₂ := fun ω => gramZ S O m (gramJ m t) s t ω - (L t ω - L s ω)) (B := ε / 4)
        a.1 (fun i j => (hZst m i j).sub (hcell.1 i j)) a.2 hm1 (fun ω => by abel)
      refine ⟨fun i j => ?_, hfin.2.trans (le_of_eq (by ring))⟩
      convert (hfin.1 i j).add (hcell.1 i j) using 1
      funext ω
      simp only [Pi.add_apply, Matrix.sub_apply]
      ring
    exact gram_tendstoInL2_of_energy (fun i j => ((hL t).1 i j).sub ((hL s).1 i j))
      ((key 1 one_pos).mono fun n hn => hn.1) fun ε hε => (key ε hε).mono fun n hn => hn.2
end

end MatrixChaos
