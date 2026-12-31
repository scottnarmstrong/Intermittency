module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.topMeanMoment
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.sigmaLE
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AZCondensed.Induction.Step2.Admissibility
import AZCondensed.Induction.Step2.ObservationMoment
import AZCondensed.Induction.Step.ConditionalAverage
import AZCondensed.Induction.Step.FiniteAverages
import AZCondensed.Induction.Step.Past
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Slopes.SecondRemainder.Expectation
import AZCondensed.Slopes.SecondRemainder.FreshMeasurable
import AZCondensed.TwoLevel.StartupB.Grid
import AZCondensed.TwoLevel.StartupB.Measurable
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # Integrating the fresh multiplier at an induction rung -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Pointwise

namespace AZCondensed.Induction

private theorem integrable_growth_of_conditional_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace (NullMeasurableSpace Ω μ)}
    (hm : m ≤ NullMeasurableSpace.instMeasurableSpace (μ := μ))
    {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : Integrable g μ)
    (hf₀ : ∀ ω, 0 ≤ f ω) {A : ℝ} (hA : 0 ≤ A)
    (hupper : ∀ᵐ ω ∂μ.completion,
      condLExp m μ.completion (fun ω ↦ ENNReal.ofReal (f ω)) ω ≤ ENNReal.ofReal (A * g ω)) :
    Integrable f μ := by
  have : IsFiniteMeasure μ.completion := ⟨measure_lt_top μ Set.univ⟩
  apply (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hf₀)).mp
  rw [← Slopes.remainder_lintegral_completion_eq μ (fun ω ↦ ENNReal.ofReal (f ω)), ← lintegral_condLExp hm]
  apply ne_top_of_le_ne_top _ (lintegral_mono_ae hupper)
  rw [Slopes.remainder_lintegral_completion_eq μ (fun ω ↦ ENNReal.ofReal (A * g ω))]
  simp_rw [ENNReal.ofReal_mul hA]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt hg.hasFiniteIntegral |>.ne)

private theorem integrable_cell_of_lattice_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {n L : ℤ} (hnL : n ≤ L) (z : Vec d)
    {G : Vec d → Ω → ℝ} (hG : ∀ y ω, 0 ≤ G y ω)
    (hfin : (∫⁻ ω, ENNReal.ofReal (latticeAverage z n L (fun y ↦ G y ω)) ∂μ) < ⊤)
    {i : Fin d → ℤ} (hi : i ∈ cellIndex d n L)
    (hm : Measurable (G (z + triadicLatticePoint n i))) :
    Integrable (G (z + triadicLatticePoint n i)) μ := by
  let N := (3 : ℝ) ^ (d * (L - n).toNat)
  have hN : 0 < N := by positivity
  have hi' := (mem_latticeCubeFinset_iff hnL i).2 hi
  have hle : ∀ ω, G (z + triadicLatticePoint n i) ω ≤
      N * latticeAverage z n L (fun y ↦ G y ω) := by
    intro ω
    rw [TwoLevel.latticeAverage_eq_sum hnL]
    push_cast
    rw [mul_div_cancel₀ _ hN.ne']
    exact Finset.single_le_sum (f := fun j ↦ G (z + triadicLatticePoint n j) ω) (fun _ _ ↦ hG _ ω) hi'
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ (hG _))).mp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle ω))
  simp_rw [ENNReal.ofReal_mul hN.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne

/-- Equation (9.6). The conditional multiplier integrates to the fresh clock times the child moment,
with an error controlled by that moment. -/
theorem growth_multiplier_from_fresh_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_multiplier : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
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
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let g := ladderScale g₀ h
      let m := g k
      let L := m - h
      let L' := m - ((J : ℤ) + 1) * h
      let x := fun i ↦ observationMoment M n e' obs p (g i) 0
      (∀ i < k, 0 < x i ∧ x i < ⊤) →
      Integrable (topMeanIntegrand M n e' obs p m L L') M.P.toMeasure ∧
      |topMeanMoment M n e' obs p m L L' -
          Real.exp (Real.log 3 * growthExponent d p * γ * h) * (x (k - 1)).toReal| ≤
        C * p ^ 2 * γ * (x (k - 1)).toReal := by
  obtain ⟨Cf, δ, hCf, hδ, _, hfresh⟩ := fresh_multiplier d hd J hJ cstar hcstar
  let C₀ := max (256 : ℝ) (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le (le_max_left _ _)
  have hCinv : C₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    ((by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left _ _))
  refine ⟨C₀, le_rfl, fun lam hlam ↦ ?_⟩
  let C := Cf * (1 + lam)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith only [hCf, hlam, mul_nonneg (show 0 ≤ Cf by linarith) hlam]
  obtain ⟨δh, hδh, hhlarge⟩ := induction_blockLength_large (C + 1)
  refine ⟨C, min (min δ δh) C₀⁻¹, hC, lt_min (lt_min hδ hδh) (inv_pos.mpr hC₀),
    min_le_right _ _, ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n hρ e' he' obs g₀ hg₀ _ k hk h g m L L' x hx
  have hγC₀ := hγmax.trans (min_le_right _ _)
  have hγf := hγmax.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγh := hγmax.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hL, hL', hh, hJh, hpr, hρL, _, ha⟩ :=
    fresh_child_admissibility hJ hcstar.1 (le_refl C₀) hγ hγC₀ hr M n g₀ hg₀ hρ e' he' obs k hk
  have hL : L = g (k - 1) := hL
  have hL' : L' = g (k - 1 - J) := hL'
  have hh : 1 ≤ h := hh
  have hLn : n + 2 ≤ L' := by
    rw [show L' = ladderScale g₀ h (k - 1 - J) from hL', ladderScale]
    exact hg₀.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (↑(k - 1 - J) : ℤ) * h))
  have hcL : L' ≤ L := by
    dsimp only [L, L']
    rw [add_mul, one_mul]
    have := mul_nonneg (Int.natCast_nonneg J) (show 0 ≤ h by omega)
    omega
  have hLm : L ≤ m := sub_le_self _ (by omega)
  have hn' : n ≤ L - 2 := by omega
  have hn'' : n ≤ L' - 2 := by omega
  have hc' : L' - 2 ≤ L - 2 := by omega
  have hLm' : L - 2 ≤ m - 2 := by omega
  let μ := M.P.toMeasure
  let E := Real.exp (Real.log 3 * growthExponent d p * γ * h)
  let A := C * p ^ 2 * γ
  have hE : 1 ≤ E := Real.one_le_exp (by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have hhp : (0 : ℝ) ≤ (h : ℝ) := Int.cast_nonneg (by omega)
    have hpp : 0 ≤ p := by linarith
    unfold growthExponent
    positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hEA : 0 < E - A := by
    have hhR : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hA' : A * (h : ℝ) ≤ C := by
      have hmul := mul_le_mul_of_nonneg_left (hr.trans hCinv) (show 0 ≤ C by linarith)
      change C * (p ^ 2 * γ * (h : ℝ)) ≤ C * 1 at hmul
      dsimp only [A]
      rw [mul_one, ← mul_assoc, ← mul_assoc] at hmul
      exact hmul
    have hsmall : A < 1 := by
      rw [← mul_lt_mul_iff_left₀ hhR]
      have hlt : C < (h : ℝ) := by linarith only [hhlarge γ hγ hγh]
      nlinarith only [hA', hlt]
    linarith only [hE, hsmall]
  have hclock : (3 : ℝ) ^ (growthExponent d p * γ * (h : ℝ)) = E := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  have hhn : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
  have hhR : (h.toNat : ℝ) = (h : ℝ) := by exact_mod_cast hhn
  have hstep : m - (h.toNat : ℤ) = L := by rw [hhn]
  have hfresh' := hfresh lam hlam γ hγ hγf M hM hR m h.toNat (by omega) (by rwa [hhn]) p hp
    (by rwa [hhR])
  dsimp only at hfresh'
  rw [hstep] at hfresh'
  have hpmax : p ≤ (γ * (h : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hhpos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hγh := mul_pos hγ hhpos
    have hsq : (p * Real.sqrt (γ * (h : ℝ))) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hγh.le, one_pow, ← mul_assoc]
      exact hpr
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hγh)).mpr (le_of_sq_le_sq hsq (by norm_num))
  let F (z y : Vec d) ω := vecNorm (topObservationW M n e' obs m L z y ω) ^ p
  let G (z y : Vec d) ω := vecNorm (observationVector M n e' obs z L y ω) ^ p
  let Gavg (z : Vec d) ω := latticeAverage z n (L - 2) fun y ↦ G z y ω
  let Favg (z : Vec d) ω := latticeAverage z n (L - 2) fun y ↦ F z y ω
  have hF (z y : Vec d) ω : 0 ≤ F z y ω := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hG (z y : Vec d) ω : 0 ≤ G z y ω := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hcell : ∀ zi ∈ cellIndex d (L - 2) (m - 2),
      let z := triadicLatticePoint (L - 2) zi
      Integrable (Favg z) μ ∧
      |(∫ ω, Favg z ω ∂μ) - E * (x (k - 1)).toReal| ≤ A * (x (k - 1)).toReal := by
    intro zi hzi z
    obtain ⟨hU, hs, hv, hdiam, hdist, hη⟩ := ha zi hzi
    have hnorm : (∫⁻ ω, ENNReal.ofReal (Gavg z ω) ∂μ) = x (k - 1) := by
      change observationMoment M n e' obs p L zi = _
      rw [hL]
      exact (observationMoment_eq_at_lattice_center M hM hR n (g (k - 1))
        (hL ▸ hLn.trans hcL) p hp hpmax e' he' obs zi).1
    have hfin := hnorm ▸ (hx (k - 1) (by omega)).2
    have hpoint : ∀ i ∈ cellIndex d n (L - 2),
        let y := z + triadicLatticePoint n i
        Integrable (F z y) μ ∧ Integrable (G z y) μ ∧
        |(∫ ω, F z y ω ∂μ) - E * ∫ ω, G z y ω ∂μ| ≤ A * ∫ ω, G z y ω ∂μ := by
      intro i hi y
      have hyz : y ∈ cube z (L - 2) := by
        rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
        exact hi
      have hygrid : ∃ j : Fin d → ℤ, y = triadicLatticePoint n j := by
        have hmem : y ∈ Set.range (triadicLatticePoint n) := by
          rw [← Prelim.range_latticePoint_add_eq hn' zi]
          exact ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hmem
        exact ⟨j, hj.symm⟩
      have hηm := hη y hygrid hyz
      have hmb : sigmaLE M L ≤ NullMeasurableSpace.instMeasurableSpace (μ := μ) := by
        refine sup_le ?_ (MeasurableSpace.generateFrom_le fun _ h ↦ NullMeasurableSet.of_null h)
        exact fun _ h ↦ (Cutoff.shellIndexSigma_le_borel _ _ h).nullMeasurableSet
      have hηa := TwoLevel.measurable_startup_observation_of_inner M n L z y e' obs
        (hLn.trans hcL) hyz he'
      have hGc : Measurable[sigmaLE M L] (G z y) := (continuous_vecNorm.measurable.comp hηm).pow_const _
      have hGi : Integrable (G z y) μ :=
        integrable_cell_of_lattice_moment hn' z (hG z) hfin hi ((continuous_vecNorm.measurable.comp hηa).pow_const _)
      have hFa : Measurable (F z y) := by
        apply Measurable.pow_const _ p
        apply continuous_vecNorm.measurable.comp
        exact ((continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable.comp
          ((Slopes.measurable_freshPairMatrix_centered M z m L hs).prodMk hηa))
      have hc := hfresh' (hρL.trans hρ) _ hU hs hv hdiam hdist _ hηm
      have hcond : let X := condLExp (sigmaLE M L) μ.completion (fun ω ↦ ENNReal.ofReal (F z y ω))
          ∀ᵐ ω ∂μ.completion, X ω < ⊤ ∧ |(X ω).toReal - E * G z y ω| ≤ A * G z y ω := by
        rw [hhR, hclock] at hc
        unfold F topObservationW freshPairMatrix
        rw [show (m - L).toNat = h.toNat by dsimp only [L]; rw [sub_sub_cancel]]
        exact hc
      have hFi := integrable_growth_of_conditional_upper hmb hFa.aemeasurable hGi (hF z y)
        (show 0 ≤ E + A by linarith only [hE, hA]) (by
          filter_upwards [hcond] with ω hω
          exact (ENNReal.ofReal_toReal hω.1.ne).symm.le.trans
            (ENNReal.ofReal_le_ofReal (by linarith only [(abs_le.mp hω.2).2])))
      exact ⟨hFi, hGi, (integral_conditional_growth_error hmb hFi hGc (hF z y) (hG z y) hEA hA hcond).2⟩
    obtain ⟨hfi, hfe⟩ := integral_latticeAverage_growth hn' z (F z) (fun i hi ↦ (hpoint i hi).1)
    obtain ⟨hgi, hge⟩ := integral_latticeAverage_growth hn' z (G z) (fun i hi ↦ (hpoint i hi).2.1)
    have hG₀ (ω : ℤ → ShellField d) : 0 ≤ Gavg z ω := by
      rw [show Gavg z ω = latticeAverage z n (L - 2) (fun y ↦ G z y ω) from rfl,
        TwoLevel.latticeAverage_eq_sum hn']
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ hG _ _ _) (by positivity)
    have hGint : (∫ ω, Gavg z ω ∂μ) = (x (k - 1)).toReal := by
      rw [← hnorm, ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hG₀),
        ENNReal.toReal_ofReal (integral_nonneg hG₀)]
    refine ⟨hfi, ?_⟩
    rw [← hGint]
    change |(∫ ω, latticeAverage z n (L - 2) (fun y ↦ F z y ω) ∂μ) - _| ≤ _
    change _ ≤ A * ∫ ω, latticeAverage z n (L - 2) (fun y ↦ G z y ω) ∂μ
    rw [hfe, hge]
    exact abs_latticeAverage_sub_le_mul_growth hn' z _ _ E A (fun i hi ↦ (hpoint i hi).2.2)
  have htop : topMeanIntegrand M n e' obs p m L L' =
      fun ω ↦ latticeAverage 0 (L - 2) (m - 2) (fun z ↦ Favg z ω) := by
    funext ω
    dsimp only [topMeanIntegrand, tripleAverage, Favg, F]
    simp_rw [latticeAverage_growth_nested hn'' hc']
  obtain ⟨hit, het⟩ := integral_latticeAverage_growth hLm' (0 : Vec d) Favg
    (fun zi hzi ↦ by simpa only [zero_add] using (hcell zi hzi).1)
  refine ⟨htop ▸ hit, ?_⟩
  rw [topMeanMoment, htop, het, ← latticeAverage_growth_const hLm' (0 : Vec d) (x (k - 1)).toReal]
  exact abs_latticeAverage_sub_le_mul_growth hLm' 0 _ _ E A
    (fun zi hzi ↦ by simpa only [zero_add] using (hcell zi hzi).2)

end AZCondensed.Induction
