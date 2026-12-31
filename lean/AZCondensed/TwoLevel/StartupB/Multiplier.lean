module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.TwoLevel.StartupB.Grid
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Section3.Provider.Corrector.FreshShellDecorrelation
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section5.Support.ZeroTraceSupNorm

/-! # The short-gap observation moment and the fresh clock -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal

namespace AZCondensed.Startup

private theorem startup_child_geometry {d : ℕ} [NeZero d] {n : ℤ} {g : ℕ}
    (a : Fin d → ℤ) (ha : a ∈ cellIndex d n (n + (g : ℤ))) :
    let m : ℤ := n + 2 + g
    let V := cube (triadicLatticePoint n a) n
    V ⊆ cube (0 : Vec d) m ∧ 0 < volume V ∧
    (∀ x ∈ V, ∀ b ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - b)) ∧
    ∀ x ∈ V, ∀ y ∈ V, Book.Ch02.vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ (m - (g : ℤ)) := by
  intro m V
  have H (z : Vec d) (i : ℤ) : cube z i = cubeSetAt z i := by
    ext x
    rw [Prelim.mem_cube_iff_coord, mem_cubeSetAt_iff_forall_coord]
    simp only [abs_lt]
    constructor <;> intro hx j <;> obtain ⟨hl, hr⟩ := hx j <;>
      exact ⟨by linarith only [hl], by linarith only [hr]⟩
  have hsub : V ⊆ cube 0 (m - 2) := by
    apply (Prelim.cube_subset_cube_iff (show n ≤ m - 2 by dsimp [m]; omega) _ _).2
    rw [sub_zero, show m - 2 = n + (g : ℤ) by dsimp [m]; omega]
    exact Prelim.latticePoint_margin (by omega) ha
  have hpow : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
    rw [show m = 2 + (m - 2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hV : 0 < volume V := by
    have hv : 0 < (volume V).toReal := by
      change 0 < (volume (cube (triadicLatticePoint n a) n)).toReal
      rw [Prelim.volume_cube_toReal]
      positivity
    exact (ENNReal.toReal_pos_iff.1 hv).1
  refine ⟨hsub.trans ?_, hV, ?_, ?_⟩
  · rw [Prelim.cube_subset_cube_iff (by omega), sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · intro x hx b hb
    have hx' := hsub hx
    rw [H, Algsuperdiff.Section5.Support.mem_cubeSetAt_iff_norm_sub_lt, sub_zero] at hx'
    rw [H, Algsuperdiff.Section5.Support.mem_frontier_cubeSetAt_iff, sub_zero] at hb
    have h := norm_sub_norm_le b x
    rw [norm_sub_rev] at h
    exact (show (3 : ℝ) ^ m / 4 ≤ ‖x - b‖ by linarith only [hx', hb, h, hpow,
      (show 0 ≤ (3 : ℝ) ^ (m - 2) by positivity)]).trans
      (Provider.Corrector.norm_le_vecNorm _)
  · intro x hx y hy
    calc
      _ ≤ Real.sqrt d * ‖x - y‖ := Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        change x ∈ cube (triadicLatticePoint n a) n at hx
        change y ∈ cube (triadicLatticePoint n a) n at hy
        rw [H, Algsuperdiff.Section5.Support.mem_cubeSetAt_iff_norm_sub_lt] at hx hy
        have ht : ‖x - y‖ ≤ (3 : ℝ) ^ n := by
          have h := norm_sub_le (x - triadicLatticePoint n a) (y - triadicLatticePoint n a)
          rw [sub_sub_sub_cancel_right] at h
          linarith only [h, hx, hy]
        exact ht.trans (by
          rw [show m - (g : ℤ) = n + 2 by dsimp [m]; omega]
          have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show n ≤ n + 2 by omega)
          linarith only [hp])

private theorem startup_conditional_clock {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (F : Ω → ℝ) (hF : @AEStronglyMeasurable Ω ℝ _ mΩ mΩ F μ) (hF₀ : ∀ ω, 0 ≤ F ω) (A B : ℝ)
    (h : ∀ᵐ ω ∂μ, let e := condLExp m μ (fun ω ↦ ENNReal.ofReal (F ω)) ω
      e < ⊤ ∧ |e.toReal - A| ≤ B) :
    Integrable F μ ∧ |(∫ ω, F ω ∂μ) - A| ≤ B := by
  let _ : MeasurableSpace Ω := mΩ
  let e := condLExp m μ (fun ω ↦ ENNReal.ofReal (F ω))
  have he : AEStronglyMeasurable (fun ω ↦ (e ω).toReal) μ :=
    ((measurable_condLExp' m μ (fun ω ↦ ENNReal.ofReal (F ω))).ennreal_toReal).aestronglyMeasurable
  have hei : Integrable (fun ω ↦ (e ω).toReal) μ :=
    (integrable_const (A + B)).mono' he (h.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      linarith only [(abs_le.1 hω.2).2])
  have he_ofReal : (fun ω ↦ ENNReal.ofReal (e ω).toReal) =ᵐ[μ] e :=
    h.mono fun _ hω ↦ ENNReal.ofReal_toReal hω.1.ne
  have hlin := lintegral_condLExp hm μ (fun ω ↦ ENNReal.ofReal (F ω))
  have hfin : HasFiniteIntegral F μ := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hF₀)).2 (by
    rw [← hlin, ← lintegral_congr_ae he_ofReal]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).1 hei.hasFiniteIntegral)
  have heq : (∫ ω, F ω ∂μ) = ∫ ω, (e ω).toReal ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF₀) hF,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) he,
      lintegral_congr_ae he_ofReal, hlin]
  refine ⟨⟨hF, hfin⟩, ?_⟩
  rw [heq]
  have hi := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω ↦ (e ω).toReal - A)
    (C := B) (h.mono fun _ hω ↦ by simpa only [Real.norm_eq_abs] using hω.2)
  rw [integral_sub hei (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    Real.norm_eq_abs] at hi
  simpa only [mul_one] using hi

private theorem startup_measurePreserving_completion {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω μ) Ω inferInstance m id μ.completion μ := by
  have hm : @Measurable (NullMeasurableSpace Ω μ) Ω inferInstance m id :=
    fun _ hs ↦ hs.nullMeasurableSet
  exact ⟨hm, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply hm hs]
    rfl⟩

private theorem startup_sigmaLE_le_completion {d : ℕ} (M : ABKModel d) (L : ℤ) :
    sigmaLE M L ≤ (inferInstance :
      MeasurableSpace (NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure)) := by
  unfold sigmaLE
  exact sup_le ((Cutoff.shellIndexSigma_le_borel _).trans fun _ hs ↦ hs.nullMeasurableSet)
    (MeasurableSpace.generateFrom_le fun _ hs ↦ NullMeasurableSet.of_null hs)

/-- Equation (7.45). The mean of the positive short-gap observation differs from the deterministic
fresh clock by the observation error and the integrated conditional error. -/
theorem startup_multiplier_of_inputs (d : ℕ) (J : ℕ) (cstar : ℝ)
    (e_obs_moment_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 1 ≤ C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      ∀ a ∈ cellIndex d n (n + (g : ℤ)),
        let m := n + 2 + (g : ℤ)
        let y := triadicLatticePoint n a
        let η := observationVector M n e' obs 0 m y
        let H := fun ω ↦ matVecMul (matTranspose
          (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        let F := fun ω ↦ Book.Ch02.vecNorm (η ω) ^ p - Book.Ch02.vecNorm (H ω) ^ p
        Integrable F M.P.toMeasure ∧ (∫ ω, |F ω| ∂M.P.toMeasure) ≤ C * p * Real.sqrt γ)
    (e_g_fresh_moments :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))
    (e_g_fm_child :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, Book.Ch02.vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ η : (ℤ → ShellField d) → Vec d, Measurable[sigmaLE M L] η →
    let X := condLExp (sigmaLE M L) M.P.toMeasure.completion
      (fun ω ↦ ENNReal.ofReal
        (Book.Ch02.vecNorm (matVecMul (matTranspose
          (1 + volumeAverageMat U (freshTensor M 0 m g ω))) (η ω)) ^ p))
    ∀ᵐ ω ∂M.P.toMeasure.completion,
      X ω < ⊤ ∧
      |(X ω).toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ)) * Book.Ch02.vecNorm (η ω) ^ p| ≤
        C * (1 + lam) * p ^ 2 * γ * Book.Ch02.vecNorm (η ω) ^ p) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    let S := observationMoment M n e' obs p (n + 2 + g) 0
    S < ⊤ ∧ |S.toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))| ≤
      C * p * Real.sqrt γ + C * p ^ 2 * γ ∧
      C * p * Real.sqrt γ + C * p ^ 2 * γ ≤ (2 * C) * p * Real.sqrt γ := by
  obtain ⟨C₀, B, β, hC₀, hB, hβ, _, hb⟩ := e_obs_moment_comparison
  obtain ⟨_, _, ε, _, _, hε, _, hM⟩ := e_g_fresh_moments
  obtain ⟨K, δ, _, hδ, _, hm⟩ := e_g_fm_child
  have hCpos : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hC₀)
  refine ⟨C₀, hC₀, fun lam hlam ↦ ?_⟩
  let C := max B (K * (1 + lam))
  have hC : 1 ≤ C := hB.trans (le_max_left _ _)
  let γ₀ := min C₀⁻¹ (min β (min ε δ))
  refine ⟨C, γ₀, hC, lt_min (inv_pos.mpr hCpos) (lt_min hβ (lt_min hε hδ)), min_le_left _ _, ?_⟩
  intro γ hγ hγ₀ p hp hrange M hs hR n e' hunit obs g hg hgap hrho S
  have := neZero_of_model M
  have hγ' := hγ₀.trans (min_le_right _ _)
  have hεδ := hγ'.trans (min_le_right _ _)
  have hg' : (g : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by exact_mod_cast hgap
  have hclock : p ^ 2 * γ * (g : ℝ) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hg' (show 0 ≤ p ^ 2 * γ by positivity)
    have hJ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC₀) (inv_nonneg.mpr hCpos.le)
    rw [mul_inv_cancel₀ hCpos.ne'] at hJ
    calc
      _ ≤ (p ^ 2 * γ * blockLength γ) * (3 * (J : ℝ)) := hmul.trans_eq (by ring)
      _ ≤ C₀⁻¹ * (3 * (J : ℝ)) := mul_le_mul_of_nonneg_right hrange (by positivity)
      _ ≤ 1 := by rw [mul_comm]; exact hJ
  let m : ℤ := n + 2 + g
  let A := (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))
  let I := latticeCubeFinset d n (m - 2)
  let F (a : Fin d → ℤ) (ω : ℤ → ShellField d) :=
    Book.Ch02.vecNorm (observationVector M n e' obs 0 m (triadicLatticePoint n a) ω) ^ p
  let D := (3 : ℝ) ^ (d * (m - 2 - n).toNat)
  have hD : 0 < D := by positivity
  have hcard : (I.card : ℝ) = D := by
    dsimp only [I, D]
    rw [latticeCubeFinset_card (show n ≤ m - 2 by dsimp [m]; omega), ← Nat.pow_mul, Nat.cast_pow]
    norm_num
  have hpoint (a : Fin d → ℤ) (ha : a ∈ I) :
      Integrable (F a) M.P.toMeasure ∧
      |(∫ ω, F a ω ∂M.P.toMeasure) - A| ≤ C * p * Real.sqrt γ + C * p ^ 2 * γ := by
    have ha' := (mem_latticeCubeFinset_iff (show n ≤ m - 2 by dsimp [m]; omega) a).1 ha
    rw [show m - 2 = n + (g : ℤ) by dsimp [m]; omega] at ha'
    let U := cube (triadicLatticePoint n a) n
    let L : ℤ := m - g
    obtain ⟨hsub, hvol, hint, hdiam⟩ := startup_child_geometry a ha'
    have hUm : NullMeasurableSet U volume :=
      (Model.cube_isDomain (triadicLatticePoint n a) n).1.measurableSet.nullMeasurableSet
    have hratio : molecularRatio M.nu γ cstar L ≤ lam / blockLength γ := by
      simpa only [L, m, add_sub_cancel_right] using hrho
    let G (ω : ℤ → ShellField d) :=
      Book.Ch02.vecNorm (matVecMul (matTranspose
        (1 + volumeAverageMat U (freshTensor M 0 m g ω))) e') ^ p
    have hmat := (hM γ hγ (hεδ.trans (min_le_left _ _)) M hs hR 0 m g U hUm hsub hvol hint 1 le_rfl).1
    have hG : AEStronglyMeasurable G M.P.toMeasure := by
      have hvec : Continuous (fun X : Mat d ↦ matVecMul (matTranspose (1 + X)) e') :=
        (continuous_const.add continuous_id).matrix_transpose.matrix_mulVec continuous_const
      have hc : Continuous (fun X : Mat d ↦ Book.Ch02.vecNorm
          (matVecMul (matTranspose (1 + X)) e') ^ p) :=
        (((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp hvec).norm.rpow_const
          (fun _ ↦ Or.inr (by linarith only [hp])))
      exact hc.comp_aestronglyMeasurable hmat
    have hG₀ (ω : ℤ → ShellField d) : 0 ≤ G ω := Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
    have hc := hm lam hlam γ hγ (hεδ.trans (min_le_right _ _)) M hs hR m g hg hgap p hp hclock
      hratio U hUm hsub hvol hdiam hint (fun _ ↦ e') measurable_const
    let μ := M.P.toMeasure
    let μc := μ.completion
    have hμc : IsProbabilityMeasure μc := ⟨show μ Set.univ = 1 from measure_univ⟩
    let E := condLExp (sigmaLE M L) μc (fun ω ↦ ENNReal.ofReal (G ω))
    have hCe : ∀ᵐ ω ∂μc, E ω < ⊤ ∧ |(E ω).toReal - A| ≤ K * (1 + lam) * p ^ 2 * γ := by
      simpa only [E, G, μc, μ, L, A, hunit, Real.one_rpow, mul_one] using hc
    let Iden (ω : NullMeasurableSpace (ℤ → ShellField d) μ) : ℤ → ShellField d := ω
    have hmp : @MeasurePreserving (NullMeasurableSpace (ℤ → ShellField d) μ)
        (ℤ → ShellField d) inferInstance inferInstance Iden μc μ :=
      startup_measurePreserving_completion μ
    have hGc : AEStronglyMeasurable (G ∘ Iden) μc :=
      hG.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    obtain ⟨hIGc, hMGc⟩ := @startup_conditional_clock
      (NullMeasurableSpace (ℤ → ShellField d) μ) inferInstance μc hμc (sigmaLE M L)
      (startup_sigmaLE_le_completion M L) (G ∘ Iden) hGc hG₀ A _ hCe
    have hIG : Integrable G μ := (hmp.integrable_comp hG).1 hIGc
    have hmap : AEStronglyMeasurable G (Measure.map Iden μc) := hmp.map_eq.symm ▸ hG
    have hInt := integral_map hmp.measurable.aemeasurable hmap
    rw [hmp.map_eq] at hInt
    have hMG : |(∫ ω, G ω ∂μ) - A| ≤ K * (1 + lam) * p ^ 2 * γ := by
      rw [hInt]
      exact hMGc
    obtain ⟨hI, he⟩ := hb γ hγ (hγ'.trans (min_le_left _ _)) p hp hrange M hs hR n e' hunit obs g hgap a ha'
    change Integrable (fun ω ↦ F a ω - G ω) M.P.toMeasure at hI
    change (∫ ω, |F a ω - G ω| ∂M.P.toMeasure) ≤ _ at he
    have hIF : Integrable (F a) M.P.toMeasure := by
      have h := hI.add hIG
      change Integrable (fun ω ↦ (F a ω - G ω) + G ω) M.P.toMeasure at h
      simpa only [sub_add_cancel] using h
    have hdiff := norm_integral_le_integral_norm (μ := M.P.toMeasure) (fun ω ↦ F a ω - G ω)
    rw [integral_sub hIF hIG, Real.norm_eq_abs] at hdiff
    refine ⟨hIF, (abs_sub_le _ _ _).trans (add_le_add (hdiff.trans (he.trans ?_)) (hMG.trans ?_))⟩
    · gcongr
      exact le_max_left _ _
    · gcongr
      exact le_max_right _ _
  have hS : S = ∫⁻ ω, ENNReal.ofReal ((∑ a ∈ I, F a ω) / D) ∂M.P.toMeasure := by
    have hz : (3 : ℝ) ^ (m - 2) • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = (0 : Vec d) := by
      funext i
      simp
    simp only [S, observationMoment, hz, TwoLevel.latticeAverage_eq_sum (show n ≤ m - 2 by dsimp [m]; omega),
      zero_add, Nat.cast_pow, Nat.cast_ofNat, m, I, F, D]
  have hInt : Integrable (fun ω ↦ (∑ a ∈ I, F a ω) / D) M.P.toMeasure :=
    (integrable_finsetSum I fun a ha ↦ (hpoint a ha).1).div_const _
  have hnonneg : ∀ ω, 0 ≤ (∑ a ∈ I, F a ω) / D := fun _ ↦ div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _) hD.le
  have hfin : S < ⊤ := by
    rw [hS]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)).1 hInt.hasFiniteIntegral
  refine ⟨hfin, ?_, ?_⟩
  · rw [hS, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hInt.aestronglyMeasurable,
      integral_div, integral_finsetSum I (fun a ha ↦ (hpoint a ha).1)]
    change |(∑ a ∈ I, ∫ ω, F a ω ∂M.P.toMeasure) / D - A| ≤ _
    rw [show A = D * A / D by field_simp, ← sub_div]
    have hconst : (∑ _a ∈ I, A) = D * A := by simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [← hconst, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hD]
    apply (div_le_iff₀ hD).2
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      calc
        _ ≤ ∑ _a ∈ I, (C * p * Real.sqrt γ + C * p ^ 2 * γ) :=
          Finset.sum_le_sum fun a ha ↦ (hpoint a ha).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm])
  · have hh : 1 ≤ (blockLength γ : ℝ) := by exact_mod_cast
      (show 1 ≤ blockLength γ by
        by_contra! h
        have hw := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ 3 * (J : ℤ) by positivity)
          (show blockLength γ ≤ 0 by omega)
        omega)
    have hpγ : p ^ 2 * γ ≤ 1 := calc
      _ ≤ p ^ 2 * γ * blockLength γ := le_mul_of_one_le_right (by positivity) hh
      _ ≤ C₀⁻¹ := hrange
      _ ≤ 1 := inv_le_one_of_one_le₀ (by have := (le_max_left (256 : ℝ) _).trans hC₀; linarith)
    have hroot : p * Real.sqrt γ ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow, Real.sq_sqrt hγ.le, one_pow]
      exact hpγ
    have herror := mul_le_mul_of_nonneg_left hroot (show 0 ≤ C * p * Real.sqrt γ by positivity)
    rw [mul_one] at herror
    rw [show C * p * Real.sqrt γ * (p * Real.sqrt γ) = C * p ^ 2 * γ by
      calc
        _ = C * p ^ 2 * (Real.sqrt γ) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hγ.le]] at herror
    linarith only [herror]

end AZCondensed.Startup
