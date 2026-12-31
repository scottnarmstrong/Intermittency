module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidSolution
import QuenchedIntermittency.Flat.Cube.Energy
import QuenchedIntermittency.Flat.Cube.Tail
import QuenchedIntermittency.Flat.Gram.Close
import QuenchedIntermittency.Flat.Gram.Quad
import QuenchedIntermittency.Flat.Gram.Zero
import IntermittentField.Inviscid.Limit.Solution
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! Proof of `QuenchedIntermittency.flat_zone_prob_le` (Proposition 3.4, `07-flat.tex:25-27`).

On the flat event `det G_Q(u) = 0` (Lemma 9.1(a)), so by Lemma 9.1(c) the fields `u_a = u^0_0[e_a]`
are not `L²`-close to the coordinates; as `u^ν → u^0` uniformly, the homogenization error exceeds
`τ = c_0 ℓ^{1+d/2}` for all small `ν`, an event whose probability is bounded uniformly in `ν`.
The paper uses Fatou's lemma; here continuity of the measure along the increasing intersections
needs no measurability. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Proposition 3.4 (flat zones are rare, `01-statements.tex:155–160`). -/
theorem flat_zone_prob_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c γA : ℝ, 0 < c ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x₀ : Vec d) (ℓ : ℝ), 0 < ℓ → ℓ ≤ 1 / 9 → Metric.ball x₀ (ℓ / 2) ⊆ cube 0 (-2) →
        M.P.toMeasure {ω | ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
            ∃ a : ℝ, ∀ x ∈ Metric.ball x₀ (ℓ / 2), inviscidSolution 0 ξ ω x = a} ≤
          ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(c * ℓ ^ (2 + d) / γ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ch, hCh, HE⟩ := qiflatcube_affine_L2_le d hd
  obtain ⟨Ce, γ₀, hCe, hγ₀, HT⟩ := qiflatcube_error_tail d cstar hcstar.1
  obtain ⟨γL, hγL, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  set c0 := (12 * Real.sqrt 3 * d * Ch)⁻¹ with hc0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
  have hden : 1 ≤ 12 * Real.sqrt 3 * d * Ch :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h3) hd1) hCh
  have hc0pos : 0 < c0 := inv_pos.2 (zero_lt_one.trans_le hden)
  have hCh0 : 0 < Ch := zero_lt_one.trans_le hCh
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  refine ⟨c0 ^ 2 / (1024 * Ce ^ 2), min γ₀ γL, by positivity, lt_min hγ₀ hγL,
    fun γ hγ hle M hM hrot x₀ ℓ hℓ hℓ9 hQ ↦ ?_⟩
  obtain ⟨α, -, HL⟩ := HL γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨hlim, hlin⟩ := HL M hM hrot
  set τ := c0 * ℓ ^ (1 + (d : ℝ) / 2) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hden)).trans
      (Real.rpow_le_one hℓ.le (hℓ9.trans (by norm_num)) (by positivity))
  let ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun k ↦ (ν k).2⟩)
  let E : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    homogErrorS (1 / 16) 1 0 0 (coeffField (ν k).1 0 ω)
      (sigmaBar { M with nu := (ν k).1, nu_pos := (ν k).2 } 0)
  have hD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := compare_cube_mono 0 (by norm_num)
  have hQD : Metric.ball x₀ (ℓ / 2) ⊆ cube 0 0 := hQ.trans hD
  have hsub : ∀ᵐ ω ∂M.P.toMeasure, (∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧
      ∃ a : ℝ, ∀ x ∈ Metric.ball x₀ (ℓ / 2), inviscidSolution 0 ξ ω x = a) →
        ∃ n, ∀ k, n ≤ k → τ < E k ω := by
    filter_upwards [hlim, hlin] with ω hω hlinω
    rintro ⟨ξ, hξ, a, ha⟩
    rw [← eventually_atTop]
    by_contra hfreq
    simp only [not_eventually, not_lt] at hfreq
    set U : Fin d → Vec d → ℝ := fun i ↦ inviscidSolution 0 (Pi.single i 1) ω with hUdef
    have hU : ∀ i, IsInviscidLimit 0 (Pi.single i 1) ω (U i) := fun i ↦ (hω 0 _).1
    let L : Vec d →ₗ[ℝ] (Vec d → ℝ) :=
      { toFun := fun η ↦ inviscidSolution 0 η ω
        map_add' := fun x y ↦ by simpa using hlinω 0 1 1 x y
        map_smul' := fun c x ↦ by simpa using hlinω 0 c 0 x 0 }
    have hcomb : ∀ x, inviscidSolution 0 ξ ω x = ∑ i, ξ i * U i x := fun x ↦ by
      have h : L ξ = ∑ i, ξ i • U i := by
        conv_lhs => rw [pi_eq_sum_univ' ξ]
        simp only [map_sum, map_smul]
        rfl
      have hx := congrFun h x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
      exact hx
    have hQ0 : volume (Metric.ball x₀ (ℓ / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume x₀ (by positivity)).ne'
    have hQt : volume (Metric.ball x₀ (ℓ / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    have hUmem : ∀ i, MemLp (U i) 2 (volume.restrict (Metric.ball x₀ (ℓ / 2))) := fun i ↦ by
      have := Flat.qigram_isFinite hQt
      obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ (ℓ / 2)).exists_bound_of_continuousOn
        (hU i).1.continuousOn
      refine MemLp.of_bound (hU i).1.aestronglyMeasurable K ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hK x (Metric.ball_subset_closedBall hx)
    have hdet : (Flat.qigramMatrix (Metric.ball x₀ (ℓ / 2)) U).det = 0 := by
      refine (Flat.qigram_det_eq_zero_iff hQ0 hQt hUmem).2 ⟨ξ, ?_, a, ?_⟩
      · have h := Book.Ch02.vecNorm_sq_eq_vecNormSq ξ
        rw [hξ, one_pow] at h
        simpa [vecNormSq, vecDot, sq] using h.symm
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [← hcomb, ha x hx]
    have hunit : ∀ i : Fin d, Book.Ch02.vecNorm (Pi.single i 1 : Vec d) = 1 := fun i ↦ by
      have h := Book.Ch02.vecNorm_sq_eq_vecNormSq (Pi.single i 1 : Vec d)
      have h1 : vecNormSq (Pi.single i 1 : Vec d) = 1 := by
        simp [vecNormSq, vecDot, Pi.single_apply]
      rw [h1] at h
      exact (sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
    let S : ℕ → Fin d → Vec d → ℝ := fun k i ↦
      TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField (ν k).1 0 ω)
        (coeffField_isUniformlyElliptic (ν k).2 0 ω (cube_isDomain 0 0).2.1) (Pi.single i 1) 0
    have hnear : ∑ i, eLpNorm (fun x ↦ U i x - x i) 2
        (volume.restrict (Metric.ball x₀ (ℓ / 2))) ≤
        ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2)) := by
      have hlimit : Tendsto (fun k ↦ ∑ i : Fin d,
          (eLpNorm (fun x ↦ S k i x - U i x) ⊤ (volume.restrict (cube 0 0)) +
            ENNReal.ofReal (3 * Ch * τ))) atTop
          (𝓝 (∑ _i : Fin d, (0 + ENNReal.ofReal (3 * Ch * τ)))) :=
        tendsto_finsetSum _ fun i _ ↦ ((hU i).2.2.comp hν).add_const _
      have hval : ∑ _i : Fin d, (0 + ENNReal.ofReal (3 * Ch * τ)) =
          ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2)) := by
        rw [Finset.sum_const, zero_add, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), hτ, hc0]
        congr 1
        have : (d : ℝ) ≠ 0 := (zero_lt_one.trans_le hd1).ne'
        field_simp
        ring
      rw [← hval]
      refine ge_of_tendsto_of_frequently hlimit (hfreq.mono fun k hk ↦
        Finset.sum_le_sum fun i _ ↦ ?_)
      have hvol : volume (cube (0 : Vec d) 0) = 1 :=
        (ENNReal.toReal_eq_one_iff _).1 (by simpa using (compare_cube_domain (0 : Vec d) 0).2.2.2)
      have : IsProbabilityMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
        ⟨by rw [Measure.restrict_apply_univ, hvol]⟩
      have hE0 : 0 ≤ E k ω := homogErrorS_nonneg (by norm_num) ..
      have hflat : eLpNorm (fun x ↦ S k i x - x i) 2 (volume.restrict (cube 0 0)) ≤
          ENNReal.ofReal (3 * Ch * τ) := by
        have h := HE M (ν k) ω (Pi.single i 1) (hunit i)
        have hdot : ∀ x : Vec d, vecDot (Pi.single i 1) x = x i := fun x ↦ by
          simp [vecDot, Pi.single_apply]
        simp only [hdot] at h
        refine h.trans (ENNReal.ofReal_le_ofReal ?_)
        change Ch * E k ω * (1 + 2 * E k ω) ≤ 3 * Ch * τ
        calc Ch * E k ω * (1 + 2 * E k ω) ≤ Ch * τ * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk hCh0.le) (by linarith)
                (by positivity) (by positivity)
          _ = 3 * Ch * τ := by ring
      calc eLpNorm (fun x ↦ U i x - x i) 2 (volume.restrict (Metric.ball x₀ (ℓ / 2)))
          ≤ eLpNorm (fun x ↦ U i x - x i) 2 (volume.restrict (cube 0 0)) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono hQD le_rfl)
        _ = eLpNorm ((fun x ↦ S k i x - x i) - fun x ↦ S k i x - U i x) 2
              (volume.restrict (cube 0 0)) := by
            congr 1
            ext x
            simp
        _ ≤ eLpNorm (fun x ↦ S k i x - x i) 2 (volume.restrict (cube 0 0)) +
              eLpNorm (fun x ↦ S k i x - U i x) 2 (volume.restrict (cube 0 0)) :=
            eLpNorm_sub_le one_le_two
        _ ≤ ENNReal.ofReal (3 * Ch * τ) +
              eLpNorm (fun x ↦ S k i x - U i x) ⊤ (volume.restrict (cube 0 0)) :=
            add_le_add hflat (eLpNorm_le_eLpNorm_of_exponent_le le_top)
        _ = _ := add_comm _ _
    have hpos := Flat.qigram_det_ge x₀ hℓ hnear
    rw [hdet] at hpos
    exact absurd hpos (not_le.2 (by positivity))
  have hbound : τ ^ 2 / (1024 * Ce ^ 2 * γ) = c0 ^ 2 / (1024 * Ce ^ 2) * ℓ ^ (2 + d) / γ := by
    have h : (ℓ ^ (1 + (d : ℝ) / 2)) ^ 2 = ℓ ^ (2 + d) := by
      rw [← Real.rpow_mul_natCast hℓ.le, ← Real.rpow_natCast ℓ (2 + d)]
      congr 1
      push_cast
      ring
    rw [hτ, mul_pow, h]
    field_simp
  rw [← hbound]
  have hmono : Monotone fun n ↦ ⋂ k, ⋂ (_ : n ≤ k), {ω | τ < E k ω} := fun m n h ↦
    Set.subset_iInter₂ fun k hk ↦ Set.iInter₂_subset k (h.trans hk)
  refine (measure_mono_ae (t := ⋃ n, ⋂ k, ⋂ (_ : n ≤ k), {ω | τ < E k ω}) ?_).trans ?_
  · filter_upwards [hsub] with ω hω h
    obtain ⟨n, hn⟩ := hω h
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 hn⟩
  · rw [hmono.measure_iUnion]
    exact iSup_le fun n ↦ (measure_mono (Set.iInter₂_subset n le_rfl)).trans
      (HT γ M hM hrot hγ (hle.trans (min_le_left _ _)) (ν n) τ hτ0 hτ1)

end

end QuenchedIntermittency.Provider
