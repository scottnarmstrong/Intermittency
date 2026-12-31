module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Block.Defect3.EnergyTail
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Observables
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.TwoLevel.ChainB.Geometry
import Algsuperdiff.Frozen.Section4.AnomalousRegularity
import Algsuperdiff.Section4.Provider.ExcessDecay.ForceTransport
import Algsuperdiff.Section4.Provider.ExcessDecay.TranslationTransport
import Algsuperdiff.Section4.Provider.Regularity.StepNineOffGridTransfer
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderAssembly
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Energy on the top cube and its boundary windows

AZ (e.blk.energy), sections/10-block.tex:131–139.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

namespace AnomalousScaling.Block

open AnomalousScaling.TwoLevel

private theorem blk_energy_cube_eq_translate {d : ℕ} (x : Vec d) (m : ℤ) :
    cube x m = translateSet x (openCubeSet (originCube d m)) := by
  ext y
  rw [cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    neg_add_eq_sub]

private theorem blk_energy_volume_bound {d : ℕ} {x y : Vec d} {l m : ℤ}
    (hy : y ∈ cube x m) (hl : l ≤ m) :
    let V := cube x m
    let W := cube y l ∩ V
    let D : ℝ := 2 ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * ((m : ℝ) - l) / 2)
    0 < volume W ∧ volume W ≠ ∞ ∧ volume V ≤ ENNReal.ofReal D ^ (2 : ℕ) * volume W := by
  intro V W D
  have hm := chain_volume_cube_inter_ge hy l
  have h3 : (3 : ℝ) ^ l / 2 ≤ 3 ^ m := by
    refine (div_le_self (by positivity) (by norm_num)).trans ?_
    exact zpow_le_zpow_right₀ (by norm_num) hl
  rw [min_eq_left h3] at hm
  have hW0 : 0 < (volume W).toReal := (by positivity : 0 < ((3 : ℝ) ^ l / 2) ^ d).trans_le hm
  refine ⟨ENNReal.toReal_pos_iff.1 hW0 |>.1, (ENNReal.toReal_pos_iff.1 hW0).2.ne, ?_⟩
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hde : D ^ 2 = 2 ^ d * ((3 : ℝ) ^ (m - l)) ^ d := by
    dsimp only [D]
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num only [Nat.cast_ofNat]
    rw [show ((d : ℝ) / 2) * 2 = d by ring,
      show ((d : ℝ) * ((m : ℝ) - l) / 2) * 2 = ((m - l : ℤ) : ℝ) * d by push_cast; ring,
      Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_intCast,
      Real.rpow_natCast]
  rw [← ENNReal.ofReal_toReal (chain_volume_cube_ne_top x m),
    ← ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.1 hW0).2.ne, ← ENNReal.ofReal_pow hD,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [chain_volume_cube, hde]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [div_pow, mul_comm ((2 : ℝ) ^ d), mul_assoc,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ d ≠ 0), ← mul_pow,
    ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]

private theorem blk_energy_bound_below_minimum {d : ℕ} {x y : Vec d} {l m : ℤ}
    (hy : y ∈ cube x m) (hl : l ≤ m) {N : ℕ} (hN : (m - l).toNat ≤ N)
    (F : Vec d → ℝ) :
    eLpNorm F 2 (normalizedVolumeMeasureOn (cube y l ∩ cube x m)) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * N / 2)) *
        eLpNorm F 2 (normalizedVolumeMeasureOn (cube x m)) := by
  obtain ⟨hW0, hWfin, hvol⟩ := blk_energy_volume_bound hy hl
  have hV0 : volume (cube x m) ≠ 0 := by
    have := (compare_cube_domain x m).2.2.2
    intro h
    rw [h, ENNReal.toReal_zero] at this
    exact (by positivity : 0 < ((3 : ℝ) ^ m) ^ d).ne' this.symm
  refine (eLpNormTwo_normalizedVolumeMeasureOn_le_of_volume_le F Set.inter_subset_right
    hW0.ne' hWfin hV0 (chain_volume_cube_ne_top x m) hvol).trans ?_
  have h : ((m : ℝ) - l) ≤ N := by
    have hint : m - l ≤ (N : ℤ) := by omega
    exact_mod_cast hint
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) zero_le_two

private theorem blk_energy_cast_h1 {d : ℕ} {U W : Set (Vec d)} (h : U = W)
    (u : H1Function U) :
    (h ▸ u : H1Function W).toFun = u.toFun ∧ (h ▸ u : H1Function W).grad = u.grad := by
  subst W
  exact ⟨rfl, rfl⟩

private theorem blk_energy_cast_h10 {d : ℕ} {U W : Set (Vec d)} (h : U = W)
    (u : H10Function U) :
    (h ▸ u : H10Function W).toH1Function.toFun = u.toH1Function.toFun ∧
      (h ▸ u : H10Function W).toH1Function.grad = u.toH1Function.grad := by
  subst W
  exact ⟨rfl, rfl⟩

private theorem blk_energy_cast_weak {d : ℕ} {U W : Set (Vec d)} (h : U = W)
    {u : H1Function U} {a : CoeffField d} (hu : IsDivFormWeakSolutionOn a U u 0) :
    IsDivFormWeakSolutionOn a W (h ▸ u : H1Function W) 0 := by
  subst W
  exact hu

/-- The good-scale part of the block energy estimate transported from the centred ABK cube.
The same random scale works for every weak affine Dirichlet solution and every window. -/
theorem blk_exists_boundary_energy_scale (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ K : ℝ, 0 < γ₀ ∧ 0 < K ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ α : ℝ, 0 < α → α ≤ 1 - K * Real.sqrt γ →
        ∀ (x : Vec d) (m : ℤ), ∃ X : (ℤ → ShellField d) → ℕ∞, Measurable X ∧
          (∀ N : ℕ, M.P.toMeasure {ω | (N : ℕ∞) ≤ X ω} ≤
            ENNReal.ofReal (K * Real.exp (-((1 - α) ^ 2 * ((N : ℝ) - K)) / (K * γ)))) ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
            let V := cube x m
            ∀ (ℓ : H1Function V), (∀ z, ℓ.toFun z = vecDot ξ z) →
              (∀ z, ℓ.grad z = ξ) → ∀ f : H10Function V,
              let u := ℓ + f.toH1Function
              IsDivFormWeakSolutionOn (coeffField M.nu m ω) V u 0 →
              ∀ y ∈ V, ∀ l : ℤ, l ≤ m → X ω ≤ ((m - l).toNat : ℕ∞) →
                AnomalousScaling.FirstOrder.foEnergy (Annealed.sigmaBar M m) M.nu (cube y l ∩ V) u.grad ≤
                  K * (3 : ℝ) ^ ((1 - α) * ((m : ℝ) - l)) *
                    (AnomalousScaling.FirstOrder.foEnergy (Annealed.sigmaBar M m) M.nu V u.grad + 1) := by
  obtain ⟨γ₀, K, hγ₀, hK, hreg⟩ :=
    Algsuperdiff.Frozen.Section4.anomalous_regularity d cstar hcstar
  refine ⟨γ₀, K, hγ₀, hK, ?_⟩
  intro γ M hM hrot hγ α hα hαu x m
  have ha := hreg M hM.2.1 (hM.1.symm ▸ hγ) α hα (hM.1.symm ▸ hαu) m
  obtain ⟨X₀, hX₀, htail, hreg⟩ := ha
  obtain ⟨T, hT, hframe⟩ := Prelim.exists_homogFrameSample M hrot
    (R := 1) (one_mem _) x
  refine ⟨X₀ ∘ T, hX₀.comp hT.measurable, ?_, ?_⟩
  · intro N
    have hm : MeasurableSet {ω | (N : ℕ∞) ≤ X₀ ω} :=
      hX₀ (t := Set.Ici _) (Set.to_countable _).measurableSet
    change M.P.toMeasure (T ⁻¹' {ω | (N : ℕ∞) ≤ X₀ ω}) ≤ _
    rw [← Measure.map_apply hT.measurable hm, hT.map_eq, ← hM.1]
    exact htail N
  filter_upwards [hframe, hT.quasiMeasurePreserving.ae hreg] with ω hframe hreg
  intro ξ hξ V ℓ hℓfun hℓgrad f u hu y hy l hl hX
  let Q : Set (Vec d) := openCubeSet (originCube d m)
  have heq : V = translateSet x Q := blk_energy_cube_eq_translate x m
  let v : H1Function Q := (heq ▸ u : H1Function (translateSet x Q)).untranslate x
  let h : H1Function Q := (heq ▸ ℓ : H1Function (translateSet x Q)).untranslate x
  let w : H10Function Q := (heq ▸ f : H10Function (translateSet x Q)).untranslate x
  have hvfun z : v.toFun z = u.toFun (z + x) := by
    simp only [v, H1Function.untranslate_toFun, (blk_energy_cast_h1 heq u).1]
  have hvgrad z : v.grad z = u.grad (z + x) := by
    simp only [v, H1Function.untranslate_grad, (blk_energy_cast_h1 heq u).2]
  have hhfun z : h.toFun z = vecDot ξ (z + x) := by
    simp only [h, H1Function.untranslate_toFun, (blk_energy_cast_h1 heq ℓ).1, hℓfun]
  have hhgrad z : h.grad z = ξ := by
    simp only [h, H1Function.untranslate_grad, (blk_energy_cast_h1 heq ℓ).2, hℓgrad]
  have hv : IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu m (T ω)).toFun
      (originCube d m) v h 0 := by
    refine ⟨⟨w, ?_⟩, ?_⟩
    · constructor <;> intro z
      · simp only [hvfun, hhfun, w, H10Function.untranslate_toH1Function,
          H1Function.untranslate_toFun, (blk_energy_cast_h10 heq f).1, u, H1Function.add_toFun,
          hℓfun]
      · simp only [hvgrad, hhgrad, w, H10Function.untranslate_toH1Function,
          H1Function.untranslate_grad, (blk_energy_cast_h10 heq f).2, u, H1Function.add_grad,
          hℓgrad]
    · have hfield : (Cutoff.coefficientCutoff M.nu m (T ω)).toFun =
          fun z ↦ coeffField M.nu m ω (z + x) := by
        rw [hframe m]
        funext z
        change (1 : Mat d).transpose * coeffField M.nu m ω ((1 : Mat d).mulVec (z + x)) * 1 = _
        rw [Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mul, Matrix.mul_one]
      rw [hfield]
      exact isDivFormWeakSolutionOn_untranslate x (blk_energy_cast_weak heq hu)
  let Kh : ℝ := ((3 : ℝ) ^ ((m : ℝ) / 2))⁻¹
  have hgh : HolderSeminormBoundOn Q (1 / 2) 0 (0 : Vec d → Vec d) := by
    intro a ha b hb
    simp
  have hhh : HolderSeminormBoundOn Q (1 / 2) Kh h.grad := by
    intro a ha b hb
    simp only [hhgrad, sub_self, norm_zero]
    positivity
  have hn_eq (G : Vec d) : Real.sqrt (vecNormSq G) = vecNorm G := by
    rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  have hhbounded : ∀ z ∈ Q, ‖h.grad z‖ ≤ (3 : ℝ) ^ ((m : ℝ) / 2) * Kh := by
    intro z _
    rw [hhgrad, mul_inv_cancel₀ (by positivity)]
    have hn := Algsuperdiff.Section4.Provider.Schauder.sq_norm_le_vecNormSq ξ
    exact ((Real.le_sqrt (norm_nonneg _) (vecNormSq_nonneg _)).2 hn).trans_eq
      ((hn_eq ξ).trans hξ)
  have hhclassical : HasGradientOn Q h.toFun h.grad := by
    intro z _
    rw [hhgrad, funext hhfun]
    simpa only [Function.comp_def, id_eq, slopeCLM_apply, ContinuousLinearMap.comp_id] using
      (((slopeCLM ξ).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const x)).hasFDerivWithinAt
        (s := Q))
  have hy' : y - x ∈ Q := (mem_translateSet_iff_sub_mem.1 (heq ▸ hy))
  have hR := (hreg m le_rfl v h 0 0 Kh hv hgh hhh hhbounded hhclassical (y - x) hy'
    l hl hX).1
  have hwindow : translateSet x (((fun z ↦ (y - x) + z) ''
      openCubeSet (originCube d l)) ∩ Q) = cube y l ∩ V := by
    rw [heq, blk_energy_cube_eq_translate y l, image_add_eq_translateSet,
      translateSet_inter, translateSet_translateSet, sub_add_cancel]
  have hL : eLpNorm (fun z ↦ Real.sqrt (vecNormSq (v.grad z))) 2
      (normalizedVolumeMeasureOn (((fun z ↦ (y - x) + z) ''
        openCubeSet (originCube d l)) ∩ Q)) =
      eLpNorm (fun z ↦ vecNorm (u.grad z)) 2 (normalizedVolumeMeasureOn (cube y l ∩ V)) := by
    rw [← hwindow, eLpNorm_normalizedVolumeMeasureOn_translateSet x _ (by norm_num) (by norm_num)]
    congr 1
    funext z
    rw [hvgrad, hn_eq]
  have hTop : eLpNorm (fun z ↦ Real.sqrt (vecNormSq (v.grad z))) 2
      (normalizedVolumeMeasureOn Q) =
      eLpNorm (fun z ↦ vecNorm (u.grad z)) 2 (normalizedVolumeMeasureOn V) := by
    conv_rhs => rw [show normalizedVolumeMeasureOn V =
      normalizedVolumeMeasureOn (translateSet x Q) from congrArg normalizedVolumeMeasureOn heq,
      eLpNorm_normalizedVolumeMeasureOn_translateSet x _ (by norm_num) (by norm_num)]
    congr 1
    funext z
    rw [hvgrad, hn_eq]
  rw [hL, hTop, mul_zero, ENNReal.ofReal_zero, add_zero,
    show Real.sqrt (Annealed.sigmaBar M m : ℝ) * Real.rpow 3 ((m : ℝ) / 2) * Kh =
        Real.sqrt (Annealed.sigmaBar M m : ℝ) by
      change _ * (3 : ℝ) ^ ((m : ℝ) / 2) * ((3 : ℝ) ^ ((m : ℝ) / 2))⁻¹ = _
      rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', mul_one]] at hR
  have hσ : 0 < (Annealed.sigmaBar M m : ℝ) := (Annealed.sigmaBar M m).2
  have hW := blk_energy_volume_bound hy hl
  have hV0 : 0 < volume V := hW.1.trans_le (measure_mono Set.inter_subset_right)
  have hVfin : volume V ≠ ∞ := chain_volume_cube_ne_top _ _
  have hmem : MemLp (fun z ↦ vecNorm (u.grad z)) 2 (volume.restrict V) := by
    simpa only [hn_eq] using memLp_two_sqrt_vecNormSq_grad u
  have hmemW := hmem.mono_measure
    (Measure.restrict_mono (Set.inter_subset_right (s := cube y l)) le_rfl)
  have hLpfin := eLpNormTwo_normalizedVolumeMeasureOn_ne_top hV0.ne' hmem
  let D : ℝ := K * (3 : ℝ) ^ ((1 - α) * ((m : ℝ) - l))
  let σ : ℝ := Annealed.sigmaBar M m
  let F : Vec d → ℝ := fun z ↦ vecNorm (u.grad z)
  have hreal := ENNReal.toReal_mono (b := ENNReal.ofReal D *
    (ENNReal.ofReal (Real.sqrt M.nu) * eLpNorm F 2 (normalizedVolumeMeasureOn V) +
      ENNReal.ofReal (Real.sqrt σ)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLpfin, ENNReal.ofReal_ne_top⟩)) hR
  change (ENNReal.ofReal (Real.sqrt M.nu) *
    eLpNorm F 2 (normalizedVolumeMeasureOn (cube y l ∩ V))).toReal ≤ _ at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top hLpfin) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ D by dsimp only [D]; positivity),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg M.nu), ENNReal.toReal_ofReal (Real.sqrt_nonneg σ),
    ← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hV0 hVfin hmem,
    ← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hW.1 hW.2.1 hmemW] at hreal
  change (Real.sqrt σ)⁻¹ * (Real.sqrt M.nu * normalizedL2On (cube y l ∩ V) F) ≤
    D * ((Real.sqrt σ)⁻¹ * (Real.sqrt M.nu * normalizedL2On V F) + 1)
  calc
    _ ≤ (Real.sqrt σ)⁻¹ * (D * (Real.sqrt M.nu * normalizedL2On V F + Real.sqrt σ)) :=
      mul_le_mul_of_nonneg_left hreal (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = _ := by
      rw [mul_left_comm, mul_add, inv_mul_cancel₀ (Real.sqrt_pos.2 hσ).ne']

private theorem blk_energy_below_minimum {d : ℕ} {x y : Vec d} {l m : ℤ}
    (hy : y ∈ cube x m) (hl : l ≤ m) {N : ℕ} (hN : (m - l).toNat ≤ N)
    (u : H1Function (cube x m)) {σ ν : ℝ} :
    AnomalousScaling.FirstOrder.foEnergy σ ν (cube y l ∩ cube x m) u.grad ≤
      (2 ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * N / 2)) *
        AnomalousScaling.FirstOrder.foEnergy σ ν (cube x m) u.grad := by
  let V := cube x m
  let W := cube y l ∩ V
  let F : Vec d → ℝ := fun z ↦ vecNorm (u.grad z)
  have hW := blk_energy_volume_bound hy hl
  have hV0 : 0 < volume V := hW.1.trans_le (measure_mono Set.inter_subset_right)
  have hVfin : volume V ≠ ∞ := chain_volume_cube_ne_top _ _
  have hn_eq (G : Vec d) : Real.sqrt (vecNormSq G) = vecNorm G := by
    rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  have hmem : MemLp F 2 (volume.restrict V) := by
    simpa only [hn_eq] using memLp_two_sqrt_vecNormSq_grad u
  have hmemW : MemLp F 2 (volume.restrict W) := hmem.mono_measure
    (Measure.restrict_mono Set.inter_subset_right le_rfl)
  let D : ℝ := 2 ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * N / 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (eLpNormTwo_normalizedVolumeMeasureOn_ne_top hV0.ne' hmem))
    (blk_energy_bound_below_minimum hy hl hN F)
  change (eLpNorm F 2 (normalizedVolumeMeasureOn W)).toReal ≤
    (ENNReal.ofReal D * eLpNorm F 2 (normalizedVolumeMeasureOn V)).toReal at h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD,
    ← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hV0 hVfin hmem,
    ← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn hW.1 hW.2.1 hmemW] at h
  unfold AnomalousScaling.FirstOrder.foEnergy
  calc
    _ ≤ (Real.sqrt σ)⁻¹ * (Real.sqrt ν * (D * normalizedL2On V F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
        (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = _ := by ring

private theorem blk_energy_majorant_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X E : Ω → ℝ} (hXm : Measurable X) (hEm : Measurable E)
    {q K B : ℝ} (hq : 2 ≤ q) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hX : eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B)
    (hE : eLpNorm E (ENNReal.ofReal q) μ ≤ 1) :
    eLpNorm (fun ω ↦ K * (1 + X ω) * (2 + 2 * E ω)) (ENNReal.ofReal (q / 2)) μ ≤
      ENNReal.ofReal (K * (1 + B) * 4) := by
  let p := ENNReal.ofReal q
  let r := ENNReal.ofReal (q / 2)
  have hqp : 0 < q := by linarith only [hq]
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.2 (by linarith only [hq])
  have : ENNReal.HolderTriple p p r := by
    refine ⟨?_⟩
    dsimp only [p, r]
    rw [← ENNReal.ofReal_inv_of_pos hqp, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < q / 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hadd {f : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a)
      (hf : eLpNorm f p μ ≤ ENNReal.ofReal a) :
      eLpNorm (fun ω ↦ 1 + f ω) p μ ≤ ENNReal.ofReal (1 + a) := by
    have hc : eLpNorm (fun _ : Ω ↦ (1 : ℝ)) p μ = 1 := by
      rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp)) (IsProbabilityMeasure.ne_zero μ)]
      simp
    rw [ENNReal.ofReal_add zero_le_one ha, ENNReal.ofReal_one]
    exact (eLpNorm_add_le hp).trans (add_le_add (le_of_eq hc) hf)
  have hXE := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p) (r := r)
    (μ := μ) (φ := fun ω ↦ 1 + X ω) (f := fun ω ↦ 1 + E ω)
    (measurable_const.add hXm).aestronglyMeasurable (measurable_const.add hEm).aestronglyMeasurable
  have heq : (fun ω ↦ K * (1 + X ω) * (2 + 2 * E ω)) =
      (2 * K) • ((fun ω ↦ 1 + X ω) • fun ω ↦ 1 + E ω) := by
    funext ω
    change _ = (2 * K) * ((1 + X ω) * (1 + E ω))
    ring
  have hd : 0 ≤ 2 * K := by positivity
  rw [heq, eLpNorm_const_smul, Real.enorm_of_nonneg hd]
  refine (mul_le_mul_right (hXE.trans (mul_le_mul' (hadd hB hX)
    (hadd zero_le_one (by simpa only [ENNReal.ofReal_one] using hE)))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + B), ← ENNReal.ofReal_mul hd]
  congr 1
  ring

/-- AZ (e.blk.energy): a single measurable majorant controls every clipped window of
every affine Dirichlet solution, and has bounded `L^{512p}` norm. The exponent is
`1 - α = √(A p γ)` with `A` chosen independently of `p` and `γ`. -/
theorem blk_exists_energy_majorant_of_one_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C A γ₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < γ₀ ∧
      ∀ (γ p : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        0 < γ → γ ≤ γ₀ → 1 ≤ p → A * p * γ ≤ 1 / 4 → 1024 * p ≤ (C * γ)⁻¹ →
        ∀ (x : Vec d) (m : ℤ), ∃ Θ : (ℤ → ShellField d) → ℝ,
          Measurable Θ ∧ eLpNorm Θ (ENNReal.ofReal (512 * p)) M.P.toMeasure ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
            let V := cube x m
            ∀ (ℓ : H1Function V), (∀ z, ℓ.toFun z = vecDot ξ z) →
              (∀ z, ℓ.grad z = ξ) → ∀ f : H10Function V,
              let u := ℓ + f.toH1Function
              IsDivFormWeakSolutionOn (coeffField M.nu m ω) V u 0 →
              ∀ y ∈ V, ∀ l : ℤ, l ≤ m →
                AnomalousScaling.FirstOrder.foEnergy (Annealed.sigmaBar M m) M.nu (cube y l ∩ V) u.grad ≤
                  (3 : ℝ) ^ (Real.sqrt (A * p * γ) * ((m : ℝ) - l)) * Θ ω := by
  obtain ⟨δ, K, hδ, hK, hreg⟩ := blk_exists_boundary_energy_scale d cstar hcstar
  obtain ⟨H, η, hH, hη, hmoment⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  let b : ℝ := (d : ℝ) / 2 * Real.log 3
  have hb : 0 < b := mul_pos
    (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)) two_pos)
    (Real.log_pos (by norm_num))
  let D : ℝ := max K (2 ^ ((d : ℝ) / 2))
  let B : ℝ := Real.exp (b * (K + 1)) * (1 + K)
  let C : ℝ := max (256 * H ^ 2) (D * (1 + B) * 4)
  let A : ℝ := max (K ^ 2) (2048 * b * K)
  have hD : 0 < D := hK.trans_le (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hHC : H ≤ C := by
    refine le_trans ?_ (le_max_left _ _)
    nlinarith only [hH, mul_nonneg hH0.le (sub_nonneg.mpr hH)]
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, A, min (min δ η) (1 / 128), hC0, hA0,
    lt_min (lt_min hδ hη.1) (by norm_num), ?_⟩
  intro γ p M hM hrot hγ hg hp hsmall hqC x m
  let β := Real.sqrt (A * p * γ)
  let α := 1 - β
  have hβ : 0 ≤ β := Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = A * p * γ := Real.sq_sqrt (by positivity)
  have hα : 0 < α := by
    have : β ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 (hsmall.trans_eq (by norm_num))
    dsimp only [α]
    linarith only [this]
  have hαb : α ≤ 1 - K * Real.sqrt γ := by
    apply sub_le_sub_left
    apply (sq_le_sq₀ (by positivity) hβ).1
    rw [hβ2, mul_pow, Real.sq_sqrt hγ.le]
    refine mul_le_mul_of_nonneg_right ((le_max_left (K ^ 2) (2048 * b * K)).trans ?_) hγ.le
    exact le_mul_of_one_le_right hA0.le (by linarith only [hp])
  obtain ⟨X, hXm, htail, hpath⟩ :=
    hreg γ M hM hrot (hg.trans ((min_le_left _ _).trans (min_le_left _ _))) α hα hαb x m
  have ht (N : ℕ) : M.P.toMeasure {ω | (N : ℕ∞) ≤ X ω} ≤
      ENNReal.ofReal (K * Real.exp (-(A * p / K * ((N : ℝ) - K)))) := by
    refine (htail N).trans_eq ?_
    have hβeq : 1 - α = β := by dsimp only [α]; ring
    rw [hβeq, hβ2]
    congr 2
    field_simp
  have hrate : 2 * (1024 * p) * b ≤ A * p / K := by
    rw [le_div_iff₀ hK]
    calc
      _ = (2048 * b * K) * p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨hXfin, hXn⟩ := blk_minimal_scale_exp_moment hXm hK.le hK.le hb
    (by linarith only [hp]) hrate ht
  let G : (ℤ → ShellField d) → ℝ := fun ω ↦ Real.exp (b * (X ω).toNat)
  have hGm : Measurable G :=
    (((measurable_of_countable (fun n : ℕ∞ ↦ (n.toNat : ℝ))).comp hXm).const_mul b).exp
  let σ : ℝ := Annealed.sigmaBar M m
  let a := fun ω ↦ (coeffField M.nu m ω : CoeffField d)
  let E := fun ω ↦ homogErrorS (1 / 16) 1 x m (a ω) σ
  have hσ : 0 < σ := (Annealed.sigmaBar M m).2
  have ha ω : IsUniformlyElliptic (cube x m) (a ω) :=
    coeffField_isUniformlyElliptic M.nu_pos m ω (compare_cube_domain x m).1.isBoundedDomain.isBounded
  have hE0 ω : 0 ≤ E ω := homogErrorS_nonneg (by norm_num) ..
  have hEm : Measurable E := by
    refine measurable_homogErrorS_of M.nu_pos (one_mem _) x m
      (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j)
      (coeffField_add_swap M.nu m)
      (fun _ _ _ z _ i j ↦ (measurable_apply_entry z i j).comp (measurable_coeffField M.nu m))
      (fun ω ↦ ?_) (by norm_num) hσ
    rw [compare_rotCube_one]
    exact ha ω
  have hEn : eLpNorm E (ENNReal.ofReal (1024 * p)) M.P.toMeasure ≤ 1 := by
    have hI : (1 / 16 : ℝ) ∈ Set.Icc (8 * γ) 1 :=
      ⟨by linarith only [hg.trans (min_le_right _ _)], by norm_num⟩
    have hq : 0 < 1024 * p := by linarith only [hp]
    have hqH : 1024 * p ≤ (H * γ)⁻¹ :=
      hqC.trans (inv_anti₀ (mul_pos hH0 hγ) (mul_le_mul_of_nonneg_right hHC hγ.le))
    have h := (hmoment γ M hM hrot (hg.trans ((min_le_left _ _).trans (min_le_right _ _)))
      m (1 / 16) hI 1 (one_mem _) x).2 (1024 * p) (by linarith only [hp]) hqH
    have hbound : H * (1 / 16)⁻¹ * Real.sqrt (1024 * p * γ) ≤ 1 := by
      have hcap : 1024 * p * (C * γ) ≤ 1 :=
        (le_div_iff₀ (mul_pos hC0 hγ)).mp (by rwa [one_div])
      have h16 : (H * (1 / 16)⁻¹ * Real.sqrt (1024 * p * γ)) ^ 2 =
          256 * H ^ 2 * (1024 * p * γ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      refine (sq_le_sq₀ (by positivity) zero_le_one).1 ?_
      rw [h16, one_pow]
      calc
        _ ≤ C * (1024 * p * γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ 1 := by linarith only [hcap, show C * (1024 * p * γ) = 1024 * p * (C * γ) by ring]
    have h := h.trans (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal hbound) hq.le)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hq).ne'
      ENNReal.ofReal_ne_top hEm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
    simp only [Real.enorm_of_nonneg (hE0 _), ENNReal.ofReal_one, ENNReal.one_rpow] at h ⊢
    exact (ENNReal.rpow_le_rpow h (by positivity)).trans_eq (ENNReal.one_rpow _)
  let Θ : (ℤ → ShellField d) → ℝ := fun ω ↦ D * (1 + G ω) * (2 + 2 * E ω)
  refine ⟨Θ, (measurable_const.mul (measurable_const.add hGm)).mul
    (measurable_const.add (hEm.const_mul 2)), ?_, ?_⟩
  · have hq : (1024 * p : ℝ) / 2 = 512 * p := by ring
    rw [← hq]
    exact (blk_energy_majorant_norm hGm hEm (by linarith only [hp]) hD.le hB hXn hEn).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  filter_upwards [hXfin, hpath] with ω hXw hpath
  intro ξ hξ V ℓ hℓfun hℓgrad f u hu y hy l hl
  let F := AnomalousScaling.FirstOrder.foEnergy σ M.nu V u.grad
  have hF : 0 ≤ F := by dsimp only [F, AnomalousScaling.FirstOrder.foEnergy, normalizedL2On]; positivity
  have ha' : IsUniformlyElliptic (rotCube (1 : Mat d) x m) (a ω) := by
    rw [compare_rotCube_one]
    exact ha ω
  let ur : H1Function (rotCube (1 : Mat d) x m) := (compare_rotCube_one x m).symm ▸ u
  have hu' : IsDivFormWeakSolutionOn (a ω) (rotCube (1 : Mat d) x m) ur 0 :=
    blk_energy_cast_weak (compare_rotCube_one x m).symm hu
  have hbc : ∃ w : H10Function (rotCube (1 : Mat d) x m),
      w.toH1Function.toFun =ᵐ[volume.restrict (rotCube (1 : Mat d) x m)]
        fun z ↦ ur.toFun z - vecDot ξ z := by
    refine ⟨(compare_rotCube_one x m).symm ▸ f, .of_forall fun z ↦ ?_⟩
    rw [(blk_energy_cast_h10 (compare_rotCube_one x m).symm f).1,
      show ur.toFun = u.toFun from (blk_energy_cast_h1 (compare_rotCube_one x m).symm u).1]
    simp only [u, H1Function.add_toFun, hℓfun]
    ring
  have htop := compare_energy_affine_le (one_mem _) ha' hσ ξ _ hu' hbc
    (t := 1 / 16) (by norm_num)
  rw [show ur.grad = u.grad from (blk_energy_cast_h1 (compare_rotCube_one x m).symm u).2,
    hξ, mul_one] at htop
  have heq : 0 ≤ (Real.sqrt σ)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have htop' : F ≤ 1 + 2 * E ω := by
    have he : Real.sqrt (volumeAverage V fun z ↦ vecDot (u.grad z) (matVecMul (a ω z) (u.grad z))) ≤
        (1 + 2 * E ω) * Real.sqrt σ := by
      simpa only [compare_rotCube_one] using htop
    have hsymm : ∀ᵐ z ∂volume.restrict V, symmPart (a ω z) = M.nu • (1 : Mat d) := by
      refine .of_forall fun z ↦ ?_
      ext i j
      simp only [symmPart, coeffField_add_swap, Matrix.smul_apply, smul_eq_mul, a]
      ring
    rw [compare_sqrt_energy M.nu_pos.le hsymm] at he
    have h := mul_le_mul_of_nonneg_left he heq
    simpa only [F, AnomalousScaling.FirstOrder.foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq,
      mul_comm (1 + 2 * E ω), ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hσ).ne', one_mul]
      using h
  have h3 : 1 ≤ (3 : ℝ) ^ (β * ((m : ℝ) - l)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hβ (sub_nonneg.2 (by exact_mod_cast hl)))
  have hβeq : 1 - α = β := by dsimp only [α]; ring
  by_cases hgood : X ω ≤ ((m - l).toNat : ℕ∞)
  · have h := hpath ξ hξ ℓ hℓfun hℓgrad f hu y hy l hl hgood
    rw [hβeq] at h
    refine h.trans ?_
    change K * _ * (F + 1) ≤ _ * (D * (1 + G ω) * (2 + 2 * E ω))
    have hKG : K ≤ D * (1 + G ω) :=
      (le_max_left _ _).trans (le_mul_of_one_le_right hD.le
        (le_add_of_nonneg_right (Real.exp_nonneg _)))
    rw [mul_comm K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hKG (by linarith only [htop'])
      (by positivity) (by positivity)) (by positivity)
  · have hN : (m - l).toNat ≤ (X ω).toNat := by
      have h := (le_of_lt (lt_of_not_ge hgood) : (((m - l).toNat : ℕ) : ℕ∞) ≤ X ω)
      nth_rw 1 [← ENat.natCast_toNat hXw] at h
      exact_mod_cast h
    have h := blk_energy_below_minimum hy hl hN u (σ := σ) (ν := M.nu)
    have hG : (3 : ℝ) ^ ((d : ℝ) * (X ω).toNat / 2) = G ω := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      dsimp only [G, b]
      congr 1
      ring
    rw [hG] at h
    refine h.trans ?_
    change (2 ^ ((d : ℝ) / 2) * G ω) * F ≤ _ * (D * (1 + G ω) * (2 + 2 * E ω))
    have hDb : 2 ^ ((d : ℝ) / 2) * G ω ≤ D * (1 + G ω) :=
      mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le_one)
        (by dsimp only [G]; positivity) hD.le
    have hFle : F ≤ 2 + 2 * E ω := by linarith only [htop']
    have hDG : 0 ≤ D * (1 + G ω) := by dsimp only [G]; positivity
    have hθ : 0 ≤ D * (1 + G ω) * (2 + 2 * E ω) :=
      mul_nonneg hDG (add_nonneg (by norm_num) (mul_nonneg zero_le_two (hE0 ω)))
    exact (mul_le_mul hDb hFle hF hDG).trans (le_mul_of_one_le_left hθ h3)

theorem blk_exists_energy_majorant (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C A γ₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < γ₀ ∧
      ∀ (γ p : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        0 < γ → γ ≤ γ₀ → 2 ≤ p → A * p * γ ≤ 1 / 4 → 1024 * p ≤ (C * γ)⁻¹ →
        ∀ (x : Vec d) (m : ℤ), ∃ Θ : (ℤ → ShellField d) → ℝ,
          Measurable Θ ∧ eLpNorm Θ (ENNReal.ofReal (512 * p)) M.P.toMeasure ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, vecNorm ξ = 1 →
            let V := cube x m
            ∀ (ℓ : H1Function V), (∀ z, ℓ.toFun z = vecDot ξ z) →
              (∀ z, ℓ.grad z = ξ) → ∀ f : H10Function V,
              let u := ℓ + f.toH1Function
              IsDivFormWeakSolutionOn (coeffField M.nu m ω) V u 0 →
              ∀ y ∈ V, ∀ l : ℤ, l ≤ m →
                AnomalousScaling.FirstOrder.foEnergy (Annealed.sigmaBar M m) M.nu (cube y l ∩ V) u.grad ≤
                  (3 : ℝ) ^ (Real.sqrt (A * p * γ) * ((m : ℝ) - l)) * Θ ω := by
  obtain ⟨C, A, γ₀, hC, hA, hγ₀, h⟩ := blk_exists_energy_majorant_of_one_le d cstar hcstar
  exact ⟨C, A, γ₀, hC, hA, hγ₀, fun γ p M hM hrot hγ hg hp ↦
    h γ p M hM hrot hγ hg (one_le_two.trans hp)⟩

end AnomalousScaling.Block
