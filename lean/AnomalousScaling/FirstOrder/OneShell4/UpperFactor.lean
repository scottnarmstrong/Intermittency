module

public import AnomalousScaling.FirstOrder.OneShell4.SampleData
public import AnomalousScaling.FirstOrder.OneShell12.ShellMaximum
import AnomalousScaling.FirstOrder.OneShell4.Fresh
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# Upper-shell factor on the two-copy sample

The child datum has a bounded ordinary sixteenth moment. The remainder
factor in (e.fo.rem) is measurable in the upper shells and the copy
variables, and has an eighth-moment norm of order (h^2).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Step 4 uses a common remainder factor for the matrix bound. Sum the
coordinate factors of AZ 13:406, which have the same moment bound. -/
@[expose] noncomputable def oneShellBandFactor {d : ℕ} [NeZero d] (M : ABKModel d)
    {n L' L m : ℤ} (i : pairIndex d n L' L m) (k : ℤ)
    (p : (ℤ → ShellField d) × ShellField d × ShellField d) : ℝ :=
  let Z := (oneShellMaximum M.gamma L' m (oneShellBandCopies k) p).toReal
  let T := osaT M i m p.1
  ∑ e : Fin d, (1 + Z) ^ 3 * (1 + vecNorm (matVecMul (1 + T) (basisVec e))) ^ 3 *
    (1 + (√M.gamma)⁻¹ * matrixOperatorNorm T)

private theorem band_measurable_maximum {d : ℕ} (γ : ℝ) (L' m k : ℤ) :
    let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
    let H := MeasurableSpace.comap (fun p : Ω ↦ ((fun l : Set.Ioi L' ↦ p.1 l), p.2)) inferInstance
    Measurable[H] fun p ↦ (oneShellMaximum γ L' m (oneShellBandCopies k) p).toReal := by
  intro Ω H
  let : MeasurableSpace Ω := H
  let f (a : Fin 3 × Finset.Ioc L' m) (p : Ω) :=
    Root.shellSize γ a.2 (foNbhd a.2 (cube 0 m)) (oneShellBandCopies k (a.1, a.2) p)
  have hf (a : Fin 3 × Finset.Ioc L' m) : Measurable[H] (f a) :=
    (Root.measurable_shellSize γ a.2 (foNbhd a.2 (cube 0 m))).comp
      (oneShell_band_copies_upper (k := k) (a.1, a.2) (Finset.mem_Ioc.1 a.2.2).1)
  have hsup : Measurable[H] fun p ↦ ⨆ a, f a p := Measurable.iSup hf
  exact hsup.ennreal_toReal

/-- Both moment bounds in Step 4, with the original upper coordinates
jointly independent of the lower coordinates after adjoining copies. -/
theorem oneShell_band_upper_moments (d Nstar : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d), IsShellModel M M.gamma cstar →
      M.gamma ≤ γ₀ → ∀ {n L' L m : ℤ} (_hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
        (i : pairIndex d n L' L m) (k : ℤ) (h : ℕ),
      1 ≤ h → m - L' ≤ (Nstar : ℤ) * h → m - L = h → M.gamma * h ≤ 1 →
      let P := M.P.toMeasure
      let ν := P.map fun ω : ℤ → ShellField d ↦ ω k
      let μ := P.prod (ν.prod ν)
      let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
      let mΩ : MeasurableSpace Ω := inferInstance
      let G := MeasurableSpace.comap (fun (p : Ω) (l : Set.Iic L') ↦ p.1 l) inferInstance
      let X := oneShellBandFactor M i k
      Measurable[mΩ] X ∧ Indep G (MeasurableSpace.comap X inferInstance) μ ∧
        eLpNorm X 8 μ ≤ ENNReal.ofReal (C * (h : ℝ) ^ 2) ∧
        ∀ e : Fin d, eLpNorm (fun ω ↦ vecNorm (matVecMul (1 + osaT M i m ω) (basisVec e))) 16 P ≤
          ENNReal.ofReal C := by
  obtain ⟨Cm, γm, hCm, hγm, HM⟩ := exists_eLpNorm_oneShell_band_factor_le d Nstar hc
  obtain ⟨Ct, γt, hCt, hγt, HT⟩ := exists_eLpNorm_blockFresh_band_le d hc
  let C := (d : ℝ) * Cm + 1 + Ct * √(16 : ℝ)
  refine ⟨C, min γm γt, by positivity, lt_min hγm hγt, ?_⟩
  intro M hM hγ n L' L m hs i k h hh hgap hml hsmall P ν μ Ω mΩ G X
  let : MeasurableSpace Ω := mΩ
  have hγ₀ : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  let F (p : Ω) := ((fun l : Set.Ioi L' ↦ p.1 l), p.2)
  let H := MeasurableSpace.comap F inferInstance
  let : MeasurableSpace Ω := mΩ
  have hproj : Measurable[mΩ] fun (p : Ω) (l : Set.Ioi L') ↦ p.1 l :=
    Measurable.of_eval fun l ↦ (measurable_pi_apply l.1).comp measurable_fst
  have hF : Measurable[mΩ] F := hproj.prodMk measurable_snd
  let T (p : Ω) := osaT M i m p.1
  let Z (p : Ω) := (oneShellMaximum M.gamma L' m (oneShellBandCopies k) p).toReal
  have hT : Measurable[H] T := oneShell_band_measurable_osaT M hs i Prod.fst fun l hl ↦
    oneShell_band_copies_upper (k := k) (0, l) (hs.2.1.trans_lt (Finset.mem_Ioc.1 hl).1)
  have hZ : Measurable[H] Z := band_measurable_maximum M.gamma L' m k
  have hN := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm (d := d)
  have hA (e : Fin d) : Continuous fun A : Mat d ↦ vecNorm (matVecMul (1 + A) (basisVec e)) := by
    refine hN.comp ?_
    change Continuous fun A : Mat d ↦ (1 + A).mulVec (basisVec e)
    fun_prop
  have hOp := ShellField.continuous_matrixOperatorNorm (d := d)
  let f (e : Fin d) (p : Ω) :=
    (1 + Z p) ^ 3 * (1 + vecNorm (matVecMul (1 + T p) (basisVec e))) ^ 3 *
      (1 + (√M.gamma)⁻¹ * matrixOperatorNorm (T p))
  have hf (e : Fin d) : Measurable[H] (f e) := by
    dsimp only [f]
    exact (((hZ.const_add 1).pow_const 3).mul ((((hA e).measurable.comp hT).const_add 1).pow_const 3)).mul
      (((hOp.measurable.comp hT).const_mul _).const_add 1)
  have hX : Measurable[H] X := Finset.measurable_fun_sum _ fun e _ ↦ hf e
  have hX' : Measurable[mΩ] X := hX.mono hF.comap_le le_rfl
  have hind : Indep G (MeasurableSpace.comap X inferInstance) μ :=
    indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).1 (oneShell_band_indep_prod M L')).symm
      le_rfl hX.comap_le
  have hMP : MeasurePreserving (Prod.fst : Ω → ℤ → ShellField d) μ P :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hTeq : T =ᵐ[μ] blockFresh M hs i ∘ Prod.fst :=
    hMP.quasiMeasurePreserving.ae_eq_comp (Filter.Eventually.mono (Cutoff.ae_lowerTailGood M)
      (fun ω ↦ oneShell_band_osaT_eq M hs i))
  have hbase (e : Fin d) : vecNorm (basisVec e) ≤ 1 :=
    Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.vecNorm_basisVec_le_one e
  have hfm (e : Fin d) : eLpNorm (f e) 8 μ ≤ ENNReal.ofReal (Cm * (h : ℝ) ^ 2) := by
    have H := HM hγ₀ (hγ.trans (min_le_left _ _)) M hM hs i h hh hgap hml hsmall
      (oneShellBandCopies k) (fun a ↦ ((oneShell_band_copies_law M k) a).1)
      (fun a ↦ ((oneShell_band_copies_law M k) a).2) Prod.fst hMP (basisVec e) (hbase e)
    refine (eLpNorm_congr_ae (g := fun p ↦ (1 + Z p) ^ 3 *
      (1 + vecNorm (matVecMul (1 + blockFresh M hs i p.1) (basisVec e))) ^ 3 *
      (1 + (√M.gamma)⁻¹ * matrixOperatorNorm (blockFresh M hs i p.1)))
      (hTeq.mono fun p hp ↦ by simp only [f, hp, Function.comp_apply])).trans_le H
  refine ⟨hX', hind, ?_, ?_⟩
  · have H := eLpNorm_sum_le (μ := μ) (p := 8) (s := Finset.univ) (f := f)
      (by norm_num)
    have heq : X = ∑ e, f e := by
      funext p
      simp only [Finset.sum_apply, X, oneShellBandFactor, f, Z, T]
    rw [heq]
    have hsum : eLpNorm (∑ e, f e) 8 μ ≤ ENNReal.ofReal ((d : ℝ) * (Cm * (h : ℝ) ^ 2)) :=
      H.trans ((Finset.sum_le_sum fun e _ ↦ hfm e).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]))
    refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith only [show 0 ≤ Ct * √(16 : ℝ) by positivity]) (sq_nonneg _)
  · intro e
    let V := fun ω ↦ matrixOperatorNorm (osaT M i m ω)
    have hV₀ (ω) : 0 ≤ V ω := matrixOperatorNorm_nonneg _
    have hV : eLpNorm V 16 P ≤ ENNReal.ofReal (Ct * √(16 : ℝ)) := by
      have hml' : ((m - L : ℤ) : ℝ) = h := by exact_mod_cast hml
      have H := HT hγ₀ (hγ.trans (min_le_right _ _)) M hM hs i
        (by rwa [hml']) 16 (by norm_num)
      have hEq : V =ᵐ[P] fun ω ↦ matrixOperatorNorm (blockFresh M hs i ω) :=
        (Cutoff.ae_lowerTailGood M).mono fun ω hω ↦ congrArg matrixOperatorNorm
          (oneShell_band_osaT_eq M hs i hω)
      rw [eLpNorm_congr_ae hEq]
      have h' := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hsmall)
        (by positivity : 0 ≤ Ct * √(16 : ℝ))
      rw [hml', ENNReal.ofReal_ofNat] at H
      exact H.trans (ENNReal.ofReal_le_ofReal (h'.trans_eq (mul_one _)))
    have hmon (ω : ℤ → ShellField d) : vecNorm (matVecMul (1 + osaT M i m ω) (basisVec e)) ≤ 1 + V ω := by
      rw [show matVecMul (1 + osaT M i m ω) (basisVec e) =
          basisVec e + matVecMul (osaT M i m ω) (basisVec e) by
        change (1 + osaT M i m ω).mulVec _ = _
        rw [Matrix.add_mulVec, Matrix.one_mulVec]
        rfl]
      exact (chain_vecNorm_add_le _ _).trans (add_le_add (hbase e)
        ((vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
          ((mul_le_mul_of_nonneg_left (hbase e) (hV₀ ω)).trans_eq (mul_one _))))
    have hm : Measurable fun ω ↦ vecNorm (matVecMul (1 + osaT M i m ω) (basisVec e)) :=
      (hA e).measurable.comp
        (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_osaT M hs i m a b)
    refine (eLpNorm_mono_ae (μ := P) (p := 16) (g := fun ω ↦ 1 + V ω) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans ?_
    · rw [Real.norm_of_nonneg (vecNorm_nonneg _), Real.norm_of_nonneg (add_nonneg zero_le_one (hV₀ ω))]
      exact hmon ω
    · have hAdd := eLpNorm_add_le (μ := P) (p := 16) (f := fun _ ↦ (1 : ℝ)) (g := V)
        (by norm_num)
      refine hAdd.trans ?_
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, enorm_one]
      refine (add_le_add le_rfl hV).trans ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith only [mul_nonneg (Nat.cast_nonneg d) hCm.le])

end AnomalousScaling.FirstOrder
