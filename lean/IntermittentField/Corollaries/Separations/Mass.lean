module

public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Corollaries.Nested.Cells
public import IntermittentField.Corollaries.Separations.Pair
import IntermittentField.Frozen.tendsto_sub_atTop_of_height
import IntermittentField.Genealogy.Descent.Strip

/-! # The mass of `A_r` (Corollary 3.11)

`A_r` is the set of `x ∈ □_{m-2}` with `x + r_j ∈ □_{m-2}` for every `j`. Its relative volume tends
to one as `max_j |r_j| 3^{-(m-2)} → 0` (`06-genealogy.tex:148`).
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- If every `v j` has norm at most `ρ`, the points `x` with `x + v j ∈ □_M` for all `j` have relative
volume at least `(1 - 2ρ/3^M)^d`. -/
private theorem crsepn_unif_ge {ι : Type} (M : ℤ) {ρ : ℝ} (v : ι → Vec d) (hv : ∀ j, ‖v j‖ ≤ ρ)
    (hρ : 2 * ρ ≤ (3 : ℝ) ^ M) (h0 : ∃ j, v j = 0) :
    ENNReal.ofReal ((1 - 2 * ρ / (3 : ℝ) ^ M) ^ d) ≤
      crsepnUnif d M {x | ∀ j, x + v j ∈ cube 0 M} := by
  unfold crsepnUnif
  obtain ⟨j₀, hj₀⟩ := h0
  set A : Set (Vec d) := {x | ∀ j, x + v j ∈ cube 0 M} with hA
  set B : Set (Vec d) := Set.univ.pi fun _ ↦
    Set.Ioo (-((3 : ℝ) ^ M / 2 - ρ)) ((3 : ℝ) ^ M / 2 - ρ) with hB
  have hBA : B ⊆ A := by
    intro x hx j
    rw [gndesc_strip_cube, Set.mem_univ_pi]
    intro i
    have h1 := hx i (Set.mem_univ _)
    have h2 : |v j i| ≤ ρ := (norm_le_pi_norm (v j) i).trans (hv j)
    rw [abs_le] at h2
    simp only [Set.mem_Ioo, Pi.add_apply] at h1 ⊢
    constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
  have hAc : A ⊆ cube 0 M := fun x hx ↦ by simpa [hj₀] using hx j₀
  have hmeas : MeasurableSet (cube (0 : Vec d) M) := by
    rw [gndesc_strip_cube]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hBc : B ⊆ cube 0 M := hBA.trans hAc
  rw [Measure.smul_apply, smul_eq_mul]
  have hX : 0 ≤ (3 : ℝ) ^ M - 2 * ρ := by linarith
  have h3 : (0 : ℝ) < (3 : ℝ) ^ M := by positivity
  calc ENNReal.ofReal ((1 - 2 * ρ / (3 : ℝ) ^ M) ^ d)
      = ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * M))) * volume B := by
        rw [hB, volume_pi_pi]
        simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [show (3 : ℝ) ^ M / 2 - ρ - -((3 : ℝ) ^ M / 2 - ρ) = (3 : ℝ) ^ M - 2 * ρ by ring,
          ← ENNReal.ofReal_pow hX, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : (1 - 2 * ρ / (3 : ℝ) ^ M) = ((3 : ℝ) ^ M)⁻¹ * ((3 : ℝ) ^ M - 2 * ρ) := by
          field_simp
        rw [this, mul_pow, inv_pow, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
        ring_nf
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [Measure.restrict_apply' hmeas]
        exact measure_mono (Set.subset_inter hBA hBc)

/-- **`|A_r| / |□_{m-2}| → 1`** (`06-genealogy.tex:148`). -/
theorem crsepn_mass_tendsto {r : ℕ} (hr : 2 ≤ r) {cstar : ℝ} (hc : 0 < cstar) {ν γ : ℕ → ℝ}
    (hν : ∀ N, 0 ≤ ν N) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0)) {m : ℕ → ℤ}
    {s : ℕ → Fin (r - 1) → ℤ} (hs : ∀ N l, s N l + 2 ≤ m N) {θ : Fin (r - 1) → ℝ}
    (hθ : ∀ l, 0 < θ l)
    (hlim : ∀ l, Tendsto (fun N ↦ height (ν N) (γ N) cstar (m N) (s N l)) atTop (𝓝 (θ l)))
    (G : Fin (r - 1) → Vec d) :
    Tendsto (fun N ↦ (crsepnUnif d (m N - 2)
      {x | ∀ j : Fin r, x + crsepnOff (s N) G j ∈ cube 0 (m N - 2)}).toReal) atTop (𝓝 1) := by
  have hratio : ∀ l, Tendsto (fun N ↦ (3 : ℝ) ^ (s N l - (m N - 2))) atTop (𝓝 0) := fun l ↦ by
    have h := tendsto_sub_atTop_of_height cstar hc ν γ hν hγ hγ0 m (fun N ↦ s N l)
      (fun N ↦ hs N l) (θ l) (hθ l) (hlim l)
    exact crsepn_tendsto_zpow (tendsto_atBot.2 fun K ↦
      (tendsto_atTop.1 h (2 - K)).mono fun N hN ↦ by omega)
  set ρ : ℕ → ℝ := fun N ↦ Real.sqrt 2 * ∑ l, (3 : ℝ) ^ s N l * ‖G l‖ with hρ
  have hρ0 : Tendsto (fun N ↦ 2 * ρ N / (3 : ℝ) ^ (m N - 2)) atTop (𝓝 0) := by
    have : ∀ N, 2 * ρ N / (3 : ℝ) ^ (m N - 2) =
        2 * Real.sqrt 2 * ∑ l, ‖G l‖ * (3 : ℝ) ^ (s N l - (m N - 2)) := fun N ↦ by
      simp only [hρ, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0) (s N l) (m N - 2)]; ring
    simp_rw [this]
    simpa using (tendsto_finsetSum Finset.univ fun l _ ↦
      (hratio l).const_mul ‖G l‖).const_mul
        (2 * Real.sqrt 2)
  have hv : ∀ N j, ‖crsepnOff (s N) G j‖ ≤ ρ N := fun N j ↦ by
    unfold crsepnOff
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
      (Real.sqrt_nonneg _)
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · simp; positivity
  have hq : Tendsto (fun N ↦ (1 - 2 * ρ N / (3 : ℝ) ^ (m N - 2)) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ0).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds ?_ ?_
  · filter_upwards [hρ0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hq.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N h1 h2
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (m N - 2) := by positivity
    have h5 : 2 * ρ N ≤ (3 : ℝ) ^ (m N - 2) := by
      rw [div_lt_iff₀ h3] at h1; linarith
    have := crsepn_unif_ge (d := d) (m N - 2) (fun j : Fin r ↦ crsepnOff (s N) G j) (hv N) h5
      ⟨⟨0, by omega⟩, by simp [crsepnOff]⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      prob_le_one)).1 this
  · refine Filter.Eventually.of_forall fun N ↦ ?_
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := crsepnUnif d (m N - 2))
        (s := {x | ∀ j : Fin r, x + crsepnOff (s N) G j ∈ cube 0 (m N - 2)}))

end

end IntermittentField
