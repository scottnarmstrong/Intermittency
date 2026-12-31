module

public import MatrixChaos.Spectra.Defs
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.Variational.Direction

/-! # The admissible tilts (`12-spectra.tex:114`)

For `z_θ ∈ W` the first `m` coordinates of `z_θ` have the largest sum of `m` coordinates, for every
`m`; for `θ = q θ_e` with `q ≥ -(1 + 1/k)/2` this holds for `m = 1` up to `1`. In both cases the
tilt changes by at most `C κ` if the lengths change so that these prefix sums change by at most
`κ`. -/

public section

open Matrix Set

namespace MatrixChaos.Spectra

variable {d : ℕ}

private theorem prefixSum_add_one (z : Fin d → ℝ) (i : Fin d) :
    prefixSum (i + 1) i.isLt z = prefixSum i i.isLt.le z + z i := by
  classical
  have h : Finset.univ.filter (fun j : Fin d => (j : ℕ) < i + 1) =
      insert i (Finset.univ.filter fun j : Fin d => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [prefixSum, h, Finset.sum_insert (by simp), add_comm]
  rfl

private theorem card_prefix {m : ℕ} (hm : m ≤ d) :
    (Finset.univ.filter fun i : Fin d => (i : ℕ) < m).card = m := by
  rw [Fin.card_filter_val_lt, min_eq_right hm]

private theorem nonempty_subsets {m : ℕ} (hm : m ≤ d) :
    Nonempty {s : Finset (Fin d) // s.card = m} := ⟨⟨_, card_prefix hm⟩⟩

/-- For decreasing coordinates the first `m` have the largest sum. -/
theorem topSum_le_prefixSum {z : Fin d → ℝ} (hz : Antitone z) {m : ℕ} (hm : m ≤ d) :
    topSum m hm z ≤ prefixSum m hm z := by
  classical
  have := nonempty_subsets hm
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  let p := Finset.univ.filter fun i : Fin d => (i : ℕ) < m
  change ∑ i ∈ s, z i ≤ ∑ i ∈ p, z i
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Finset.card_eq_zero.1 hs]
    simp [p]
  let c := z ⟨m - 1, by omega⟩
  have hcard : (s \ p).card = (p \ s).card :=
    Finset.card_sdiff_comm (hs.trans (card_prefix hm).symm)
  rw [← Finset.sum_inter_add_sum_sdiff s p, ← Finset.sum_inter_add_sum_sdiff p s,
    Finset.inter_comm p s]
  refine add_le_add_right ?_ _
  calc
    _ ≤ (s \ p).card • c := Finset.sum_le_card_nsmul _ _ _ fun i hi => hz (Fin.le_def.2 (by
      have := (Finset.mem_sdiff.1 hi).2
      simp only [p, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp only
      omega))
    _ = (p \ s).card • c := by rw [hcard]
    _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ fun i hi => hz (Fin.le_def.2 (by
      have := (Finset.mem_sdiff.1 hi).1
      simp only [p, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp only
      omega))

theorem topSum_one_le [NeZero d] (h : 1 ≤ d) (z : Fin d → ℝ) : topSum 1 h z ≤ ⨆ i, z i := by
  have := nonempty_subsets h
  refine ciSup_le fun ⟨s, hs⟩ => ?_
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs
  simpa only [Finset.sum_singleton] using le_ciSup (finite_range z).bddAbove i

/-- If all prefix sums change by at most `κ`, then a linear form `θ` changes by at most
`2 κ Σ |θ_i|`. -/
theorem abs_dotProduct_sub_le_of_prefixSum (θ L L' : Fin d → ℝ) {κ : ℝ}
    (h : ∀ (m : ℕ) (hm : m ≤ d), |prefixSum m hm L - prefixSum m hm L'| ≤ κ) :
    |θ ⬝ᵥ (L - L')| ≤ (2 * ∑ i, |θ i|) * κ := by
  have hi (i : Fin d) : |L i - L' i| ≤ 2 * κ := by
    have h₁ := abs_le.1 (h (i + 1) i.isLt)
    have h₀ := abs_le.1 (h i i.isLt.le)
    rw [prefixSum_add_one, prefixSum_add_one] at h₁
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₀.1, h₀.2]
  calc
    _ ≤ ∑ i, |θ i * (L - L') i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |θ i| * (2 * κ) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The two properties of the tilts in `𝒟_ξ` used in the comparison of the coarse bands. -/
theorem dirTiltDomain_comparison [NeZero d] (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) {θ : Fin d → ℝ}
    (hθ : θ ∈ dirTiltDomain d hd v hv) :
    (topSum 1 (by omega) (tiltPoint d hd v θ hθ.1) -
      prefixSum 1 (by omega) (tiltPoint d hd v θ hθ.1) ≤ 1) ∧
    ∀ L ∈ sumZero d, ∀ L' ∈ sumZero d, ∀ κ : ℝ, |L 0 - L' 0| ≤ κ →
      |θ ⬝ᵥ (L - L')| ≤ (2 * ∑ i, |θ i|) * κ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h0, q, hq, _, rfl⟩ := hθ
  have hk := spectraK_pos hd hv
  constructor
  · rw [prefixSum_one]
    refine (sub_le_sub_right (topSum_one_le _ _) _).trans
      ((tiltPoint_thetaE_gap hd hv q).trans_le ?_)
    have h : -1 - 2 * q ≤ 1 / spectraK d hd v := by linarith
    calc
      _ ≤ spectraK d hd v * (1 / spectraK d hd v) :=
        mul_le_mul_of_nonneg_left (max_le (by positivity) h) hk.le
      _ = 1 := mul_one_div_cancel hk.ne'
  · intro L hL L' hL' κ hκ
    have hθ0 : (q • thetaE d) 0 = q * (2 - 2 / d) := by
      simp [thetaE, projSumZero]
    have hsum : |q| ≤ ∑ i, |(q • thetaE d) i| := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => |(q • thetaE d) i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ 0))
      have h1 : 2 / (d : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd'
      rw [hθ0, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - 2 / d)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    rw [dotProduct_sub, smul_dotProduct, smul_dotProduct, thetaE_dotProduct_of_sumZero _ hL,
      thetaE_dotProduct_of_sumZero _ hL', smul_eq_mul, smul_eq_mul,
      show q * (2 * L 0) - q * (2 * L' 0) = 2 * q * (L 0 - L' 0) by ring, abs_mul, abs_mul, abs_two]
    exact mul_le_mul (by linarith) hκ (abs_nonneg _) (by positivity)

end MatrixChaos.Spectra
