module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Limit.Conv
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Ext.Local.Poincare
import Mathlib.Topology.UrysohnsLemma
import QuenchedIntermittency.Zero.Limits.Lower
import ScalarMultifractal.Forced.Limit.FaceGrad
import ScalarMultifractal.Forced.LowerEvent.Numbers
import ScalarMultifractal.Forced.Measure.Escape
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Spectrum.Cell

/-!
# One cube at zero viscosity (proof of Proposition 13.6)

Source: `sections/14-forced.tex:191-197, 209-211`. Along `ν_j ↓ 0` let the viscous resolvents
converge locally uniformly to `θ` and let `∫ χ ν_j|∇θ^{ν_j}|² → ∫ χ dμ` for all `χ ∈ C_c`, for one
sample. If the errors of a cube are at most `Z` for infinitely many `ν_j` and cutoffs, then the
bounds for the energy and the mean gradient of the cube pass to the limit: `μ(Q̄)` is bounded by the
oscillation of `θ` on the enlarged cube, and `|(∇θ)_Q|²` by `μ(Q̄)/|Q|`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- A test function equal to one on the compact set `F`, supported in `O`, with integral at most
`μ(F) + ε`. -/
private theorem exists_test {μ : Measure (Vec d)} [IsFiniteMeasure μ] {F O : Set (Vec d)}
    (hF : IsCompact F)
    (hO : IsOpen O) (hFO : F ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Vec d → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ (∀ y, F.indicator 1 y ≤ ψ y) ∧
      (∀ y, ψ y ≤ O.indicator 1 y) ∧ μ.real F ≤ ∫ y, ψ y ∂μ ∧ ∫ y, ψ y ∂μ ≤ μ.real F + ε := by
  obtain ⟨V, hFV, hV, hμV⟩ := F.exists_isOpen_lt_add (μ := μ) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.2 hε).ne'
  have hW : IsOpen (V ∩ O) := hV.inter hO
  obtain ⟨ψ, h1, h0, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hF hW.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.2 (Set.subset_inter hFV hFO))
  have hlow (y : Vec d) : F.indicator 1 y ≤ ψ y := by
    by_cases hy : y ∈ F
    · rw [Set.indicator_of_mem hy, h1 hy]
    · rw [Set.indicator_of_notMem hy]; exact (h01 y).1
  have hup {W : Set (Vec d)} (hW' : V ∩ O ⊆ W) (y : Vec d) : ψ y ≤ W.indicator 1 y := by
    by_cases hy : y ∈ W
    · rw [Set.indicator_of_mem hy]; exact (h01 y).2
    · rw [Set.indicator_of_notMem hy, h0 fun h ↦ hy (hW' h)]; rfl
  have hi : Integrable ψ μ := ψ.continuous.integrable_of_hasCompactSupport hc
  refine ⟨ψ, ψ.continuous, hc, hlow, hup Set.inter_subset_right, ?_, ?_⟩
  · rw [← integral_indicator_one hF.measurableSet]
    exact integral_mono ((integrable_const (1 : ℝ)).indicator hF.measurableSet) hi hlow
  · refine (integral_mono hi ((integrable_const (1 : ℝ)).indicator hV.measurableSet)
      (hup Set.inter_subset_left)).trans ?_
    change ∫ y, V.indicator 1 y ∂μ ≤ _
    rw [integral_indicator_one hV.measurableSet, measureReal_def, measureReal_def,
      ← ENNReal.toReal_ofReal hε.le, ← ENNReal.toReal_add (measure_ne_top _ _)
        ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (by finiteness) hμV.le

/-- Oscillations on a cube converge under locally uniform convergence. -/
private theorem tendsto_oscillation [NeZero d] {v : ℕ → Vec d → ℝ} {θ : Vec d → ℝ}
    (hv : ∀ j, Continuous (v j))
    (hθ : Continuous θ) (h : TendstoLocallyUniformly v θ atTop) (x : Vec d) (r : ℤ) :
    Tendsto (fun j ↦ cubeOscillation (cube x r) r (v j)) atTop
      (𝓝 (cubeOscillation (cube x r) r θ)) := by
  have hQ := cube_isDomain x r
  have hK : IsCompact (closure (cube x r)) := hQ.2.1.isCompact_closure
  refine exosc_tendsto_oscillation hQ.1.measurableSet
    (ENNReal.toReal_pos (hQ.1.measure_pos volume hQ.2.2).ne' hQ.2.1.measure_lt_top.ne)
      hQ.2.1.measure_lt_top.ne
    subset_rfl r (fun j ↦ exosc_memLp_of_continuous hQ.1.measurableSet hQ.2.1 (hv j))
    (exosc_memLp_of_continuous hQ.1.measurableSet hQ.2.1 hθ) ?_
  have hu : TendstoUniformlyOn v θ atTop (closure (cube x r)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 h.tendstoLocallyUniformlyOn
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ (by exact_mod_cast hδ)] with j hj
  rw [eLpNorm_exponent_top (by exact ((hv j).sub hθ).aestronglyMeasurable)]
  refine (eLpNormEssSup_le_of_ae_bound (C := δ) ?_).trans
    ((ENNReal.ofReal_coe_nnreal).le.trans hδε.le)
  refine (ae_restrict_iff' hQ.1.measurableSet).2 (.of_forall fun y hy ↦ ?_)
  have := hj y (subset_closure hy)
  rw [dist_comm, Real.dist_eq] at this
  exact this.le

/-- **One cube at zero viscosity.** -/
theorem limit_cell_bounds (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))), (∀ᵐ x, |f x| ≤ c) →
    ∀ (ν : ℕ → {v : ℝ // 0 < v}), Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) →
    ∀ (u : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    (∀ j, isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ (ν j) lam f (u j)) →
    ∀ (v : ℕ → Vec d → ℝ) (θ : Vec d → ℝ), (∀ j, Continuous (v j)) → (∀ j, (u j).1 =ᵐ[volume] v j) →
      Continuous θ →
    TendstoLocallyUniformly v θ atTop → ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ],
    (∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Tendsto (fun j ↦ ∫ x, χ x * ((ν j).1 * ‖(u j).2 x‖ ^ 2)) atTop (𝓝 (∫ x, χ x ∂μ))) →
    ∀ (x : Vec d) (n : ℤ) (Z : ℝ), 0 ≤ Z →
      ((∃ᶠ j in atTop, ∃ᶠ K : ℤ in atTop,
          1 + cubeError { M with nu := (ν j).1, nu_pos := (ν j).2 } K x (n + 3) (1 / 32) ω ≤ Z) →
        μ.real (closure (cube x n)) ≤ (volume (cube x (n + 1))).toReal * (C * Z ^ 7 *
          ((Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * ((n + 3 : ℤ) : ℝ))) *
            (cubeOscillation (cube x (n + 3)) (n + 3) θ ^ 2 +
            (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * ((n + 3 : ℤ) : ℝ)) * c) ^ 2))) ∧
      ((∃ᶠ j in atTop, ∃ᶠ K : ℤ in atTop,
          1 + cubeError { M with nu := (ν j).1, nu_pos := (ν j).2 } K x n (1 / 32) ω ≤ Z) →
        vecNormSq (cubeFaceGrad x n θ) ≤ C * Z ^ 4 * (Real.sqrt γ * (3 : ℝ) ^ (-(γ * (n : ℝ))) *
          ((volume (cube x n)).toReal⁻¹ * μ.real (closure (cube x n))) +
            (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (n : ℝ)) * c) ^ 2)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, γ₁, hC, hγ₁, H⟩ := viscousResolvent_cell_bounds d hd hcstar
  obtain ⟨K₀, γ₂, hK₀, hγ₂, HK⟩ := sigmaBar_power_bounds d hd hcstar
  refine ⟨C * (1 + K₀), min γ₁ γ₂, by positivity, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ0 hγ ω hω lam c hlam hc f hf ν hν u hu v θ hv huv hθ hvθ μ _ hconv x n Z hZ0
  have hsq := Real.sqrt_pos.2 hγ.1
  let Mν (j : ℕ) : ABKModel d := { M with nu := (ν j).1, nu_pos := (ν j).2 }
  have H (j : ℕ) := H (Mν j) hM (hγ0.trans (min_le_left _ _)) hγ hω hlam hc f hf (u j) (hu j)
  have HK (j : ℕ) := HK γ hγ.1 (hγ0.trans (min_le_right _ _)) (Mν j) hM
  have hF : IsCompact (closure (cube x n)) := (cube_isDomain x n).2.1.isCompact_closure
  have hFO : closure (cube x n) ⊆ cube x (n + 1) := by
    rw [IntermittentField.Dimension.closure_cube_eq, IntermittentField.Dimension.cube_eq_ball]
    refine Metric.closedBall_subset_ball ?_
    rw [zpow_add_one₀ (by norm_num)]
    linarith only [show (0 : ℝ) < 3 ^ n by positivity]
  have he0 (j : ℕ) (y : Vec d) : 0 ≤ (ν j).1 * ‖(u j).2 y‖ ^ 2 :=
    mul_nonneg (ν j).2.le (sq_nonneg _)
  have hei (j : ℕ) := (integral_dissipation (ν j).1 (u j).2).1
  -- the energies of a set and of a test function
  have hψi {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (j : ℕ) :
      Integrable fun y ↦ ψ y * ((ν j).1 * ‖(u j).2 y‖ ^ 2) := by
    obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support hψc
    exact (hei j).bdd_mul hψ.aestronglyMeasurable (.of_forall hB)
  have hind (S : Set (Vec d)) (j : ℕ) (y : Vec d) :
      S.indicator (fun y ↦ (ν j).1 * ‖(u j).2 y‖ ^ 2) y = S.indicator 1 y *
        ((ν j).1 * ‖(u j).2 y‖ ^ 2) := by
    by_cases hy : y ∈ S <;> simp [hy]
  constructor
  · intro hfr
    obtain ⟨ψ, hψ, hψc, -, hψO, hψμ, -⟩ := exists_test (μ := μ) hF (cube_isDomain x (n + 1)).1
      hFO one_pos
    refine hψμ.trans ?_
    have hosc := tendsto_oscillation hv hθ hvθ x (n + 3)
    have hmol := hν.eventually ((Zero.qizero_tendsto_molecularRatio γ cstar (n + 3)).eventually
      (ge_mem_nhds zero_lt_one))
    refine le_of_tendsto_of_tendsto_of_frequently (hconv ψ hψ hψc)
      ((((hosc.pow 2).add_const _).const_mul _).const_mul _)
        ((hfr.and_eventually hmol).mono fun j ⟨hj, hj'⟩ ↦ ?_)
    have h := (H j x (n + 3) Z hj).1
    rw [show n + 3 - 2 = n + 1 by ring,
      TwoLevel.twoLevel_cubeOscillation_congr _ (ae_restrict_of_ae (huv j))] at h
    have hO : (0 : ℝ) < (volume (cube x (n + 1))).toReal :=
      ENNReal.toReal_pos
        ((cube_isDomain x (n + 1)).1.measure_pos volume (cube_isDomain x (n + 1)).2.2).ne'
        (cube_isDomain x (n + 1)).2.1.measure_lt_top.ne
    calc ∫ y, ψ y * ((ν j).1 * ‖(u j).2 y‖ ^ 2) ≤ ∫ y in cube x (n + 1), (ν j).1 *
           ‖(u j).2 y‖ ^ 2 := by
          rw [← integral_indicator (cube_isDomain x (n + 1)).1.measurableSet]
          refine integral_mono (hψi hψ hψc j)
            ((hei j).indicator (cube_isDomain x (n + 1)).1.measurableSet) fun y ↦ ?_
          rw [hind]
          exact mul_le_mul_of_nonneg_right (hψO y) (he0 j y)
      _ = (volume (cube x (n + 1))).toReal * volumeAverage (cube x (n + 1)) fun y ↦
        (ν j).1 * ‖(u j).2 y‖ ^ 2 := by
          rw [volumeAverage, mul_inv_cancel_left₀ hO.ne']
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) hO.le
          have hσ := (HK j).2.2 (n + 3) (n + 3) le_rfl hj'
          set A := cubeOscillation (cube x (n + 3)) (n + 3) (v j) ^ 2 +
            (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * ((n + 3 : ℤ) : ℝ)) * c) ^ 2
          have hA : 0 ≤ A := by positivity
          set s : ℝ := (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * ((n + 3 : ℤ) : ℝ)) with hs
          have hs0 : 0 ≤ s := by positivity
          calc C * Z ^ 7 * (sigmaBar (Mν j) (n + 3) * A) ≤ C * Z ^ 7 * ((K₀ * s) * A) := by
                rw [mul_assoc K₀] at hσ
                gcongr
            _ ≤ C * Z ^ 7 * (((1 + K₀) * s) * A) := by gcongr; linarith only
            _ = _ := by ring
  · intro hfr
    -- the bound by one test function
    have key {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
        (hψF : ∀ y, (closure (cube x n)).indicator 1 y ≤ ψ y) : vecNormSq (cubeFaceGrad x n θ) ≤
          C * (1 + K₀) * Z ^ 4 *
          (Real.sqrt γ * (3 : ℝ) ^ (-(γ * (n : ℝ))) * ((volume (cube x n)).toReal⁻¹ * ∫ y, ψ y ∂μ) +
            (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (n : ℝ)) * c) ^ 2) := by
      have hnorm : Continuous fun v : Vec d ↦ vecNormSq v := by unfold vecNormSq vecDot; fun_prop
      refine le_of_tendsto_of_tendsto_of_frequently
        ((hnorm.tendsto _).comp (tendsto_cubeFaceGrad (.of_forall hv) hθ hvθ x n))
        (((((hconv ψ hψ hψc).const_mul _).const_mul _).add_const _).const_mul _)
          (hfr.mono fun j hj ↦ ?_)
      have h := (H j x n Z hj).2
      obtain ⟨w, hw₁, hw₂⟩ := exists_h1Function_viscousResolvent (hu j)
      have hface : cubeFaceGrad x n (v j) = volumeAverageVec (cube x n) fun y ↦
        WithLp.ofLp ((u j).2 y) := by
        rw [exlocal_faceGrad_eq x n (w.restrict (cube_isDomain x n).1 (Set.subset_univ _)) (hv j)]
        · exact congrArg _ hw₂
        · exact ae_restrict_of_ae ((EventuallyEq.of_eq hw₁).trans (huv j))
      rw [← hface] at h
      have hσ : 0 < sigmaBar (Mν j) n := (Annealed.sigmaBar (Mν j) n).2
      have hσ' := (HK j).2.1 n
      set Φ := (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (n : ℝ)) * c) ^ 2
      have hΦ : 0 ≤ Φ := by positivity
      have hE : volumeAverage (cube x n) (fun y ↦ (ν j).1 * ‖(u j).2 y‖ ^ 2) ≤
          (volume (cube x n)).toReal⁻¹ * ∫ y, ψ y * ((ν j).1 * ‖(u j).2 y‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
        rw [← integral_indicator (cube_isDomain x n).1.measurableSet]
        refine integral_mono ((hei j).indicator (cube_isDomain x n).1.measurableSet)
          (hψi hψ hψc j) fun y ↦ ?_
        rw [hind]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (hψF y)) (he0 j y)
        exact Set.indicator_le_indicator_of_subset subset_closure (fun _ ↦ zero_le_one) y
      set I := (volume (cube x n)).toReal⁻¹ * ∫ y, ψ y * ((ν j).1 * ‖(u j).2 y‖ ^ 2)
      have hI : 0 ≤ I :=
        le_trans (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg (he0 j))) hE
      set s : ℝ := Real.sqrt γ * (3 : ℝ) ^ (-(γ * (n : ℝ))) with hs
      have hs0 : 0 ≤ s := by positivity
      rw [mul_assoc K₀] at hσ'
      calc vecNormSq (cubeFaceGrad x n (v j)) = (sigmaBar (Mν j) n)⁻¹ *
            (sigmaBar (Mν j) n * vecNormSq (cubeFaceGrad x n (v j))) := by
              rw [inv_mul_cancel_left₀ hσ.ne']
        _ ≤ (sigmaBar (Mν j) n)⁻¹ * (C * Z ^ 4 * (I + sigmaBar (Mν j) n * Φ)) := by
            refine mul_le_mul_of_nonneg_left (h.trans ?_) (inv_nonneg.2 hσ.le)
            gcongr
        _ = C * Z ^ 4 * ((sigmaBar (Mν j) n)⁻¹ * I + Φ) := by field_simp
        _ ≤ C * Z ^ 4 * ((K₀ * s) * I + Φ) := by gcongr
        _ ≤ C * Z ^ 4 * ((1 + K₀) * (s * I) + (1 + K₀) * Φ) := by
            have h1 : 0 ≤ s * I := by positivity
            have h2 : 0 ≤ K₀ * Φ := by positivity
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith only [h1, h2]
        _ = _ := by ring
    have hlim : Tendsto (fun ε : ℝ ↦ C * (1 + K₀) * Z ^ 4 *
      (Real.sqrt γ * (3 : ℝ) ^ (-(γ * (n : ℝ))) *
        ((volume (cube x n)).toReal⁻¹ * (μ.real (closure (cube x n)) + ε)) +
          (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (n : ℝ)) * c) ^ 2)) (𝓝[>] 0)
        (𝓝 (C * (1 + K₀) * Z ^ 4 * (Real.sqrt γ * (3 : ℝ) ^ (-(γ * (n : ℝ))) *
        ((volume (cube x n)).toReal⁻¹ * (μ.real (closure (cube x n)) + 0)) +
          (Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (n : ℝ)) * c) ^ 2))) :=
      ((by fun_prop : Continuous fun ε : ℝ ↦ _).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    obtain ⟨ψ, hψ, hψc, hψF, -, -, hψμ⟩ :=
      exists_test (μ := μ) hF (cube_isDomain x (n + 1)).1 hFO hε
    refine (key hψ hψc hψF).trans ?_
    gcongr

end ScalarMultifractal.Forced
