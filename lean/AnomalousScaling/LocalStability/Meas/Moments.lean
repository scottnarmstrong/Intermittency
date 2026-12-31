module

public import AnomalousScaling.LocalStability.Defs.Field
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockFresh
import AnomalousScaling.Block.Block.Factors
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Prelim.Pullback.Field
import Algsuperdiff.Section3.Cutoff.HighMoments
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.Closure.Step5Basket

/-!
# The sizes of the fields and of the fresh matrix

The integrability in AZ Lemma `l.loc.meas` (`sections/12-local-stability.tex:64-68`). The cutoff
fields `a_l`, `l ≤ m`, and the modified fields are bounded on `□_m` by a constant plus the series
`Λ = ∑_{k ≤ m} sup_{□_m} |j_k|`, which is square integrable, and the fresh matrix `T_z` is square
integrable.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `T_z` is square integrable. -/
theorem memLp_two_blockFresh (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) :
    MemLp (fun ω ↦ ‖blockFresh M hs i ω‖) 2 M.P.toMeasure := by
  have : NeZero d := neZero_of_model M
  have hD : MeasurableSet (cube (latticePt n i.1.1) (L - 2)) ∧
      cube (latticePt n i.1.1) (L - 2) ⊆ cube (latticePt n 0) m ∧
      0 < volume (cube (latticePt n i.1.1) (L - 2)) :=
    subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1)
  set g := (m - L).toNat with hg
  obtain ⟨C, hC, hψ⟩ := Fresh.exists_psi2Norm_oneShellAverage_le d
  have hσ : 0 < sigmaBar M (m - g) := (Annealed.sigmaBar M (m - g)).2
  set b : ℝ := C * (3 : ℝ) ^ (γ * (m : ℝ)) / sigmaBar M (m - g) with hb
  have hb0 : 0 ≤ b := by positivity
  set s : ℝ := (d : ℝ) ^ 2 * (Real.sqrt (48 * g) * b) + 1 with hs'
  have hs0 : 0 < s := by positivity
  have hγ : 0 ≤ γ := hM.1 ▸ M.shellPrefix.gamma_pos.le
  have hshell : ∀ k ∈ Finset.Ioc (m - (g : ℤ)) m,
      SubGaussian.psi2Norm (fun ω : ℤ → ShellField d ↦ Book.Ch02.matrixOperatorNorm
        (volumeAverageMat (cube (latticePt n i.1.1) (L - 2))
          (Fresh.oneShellMatrix (cube_isDomain (latticePt n 0) m) (ω k)))) M.P.toMeasure ≤
        ENNReal.ofReal (sigmaBar M (m - g) * b) := by
    intro k hk
    refine (hψ M γ cstar hM k m _ _ hD.1 hD.2.1 hD.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hb, mul_div_cancel₀ _ hσ.ne']
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left ?_ hγ)) hC.le
    exact_mod_cast (Finset.mem_Ioc.1 hk).2
  obtain ⟨-, hae, hexp⟩ := Block.blk_fresh_bounds M hM (latticePt n 0) m g _ hD hb0 hs0 hshell
    (le_add_of_nonneg_right zero_le_one)
  have hae' : AEMeasurable (blockFresh M hs i) M.P.toMeasure := hae
  have hm : AEStronglyMeasurable (fun ω ↦ ‖blockFresh M hs i ω‖) M.P.toMeasure :=
    (show AEStronglyMeasurable (β := Fin d → Fin d → ℝ) (blockFresh M hs i) M.P.toMeasure from
      AEMeasurable.aestronglyMeasurable (β := Fin d → Fin d → ℝ) hae').norm
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2 ?_
  refine lt_of_le_of_lt (lintegral_mono (g := fun ω ↦ ENNReal.ofReal (s ^ 2) * ENNReal.ofReal
    (Real.exp (‖Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω)‖ ^ 2 / s ^ 2)))
    fun ω ↦ ?_) ?_
  · dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : ‖blockFresh M hs i ω‖ ≤
        ‖Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω)‖ := by
      refine le_trans ?_ (Real.le_norm_self _)
      exact (Matrix.norm_le_iff (Book.Ch02.matrixOperatorNorm_nonneg _)).2 fun a c ↦
        Book.Ch02.abs_entry_le_matrixOperatorNorm _ a c
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
    have h := Real.add_one_le_exp
      (‖Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω)‖ ^ 2 / s ^ 2)
    rw [← div_le_iff₀' (by positivity)]
    linarith only [h]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hexp (by norm_num))

/-- `Λ = ∑_{k ≤ m} sup_{□_m} |j_k|`. -/
@[expose] noncomputable def locMeasTail (m : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  ∑' r : ℕ, Cutoff.localCubeControl m (ω (m - r))

theorem locMeasTail_nonneg (m : ℤ) (ω : ℤ → ShellField d) : 0 ≤ locMeasTail m ω :=
  tsum_nonneg fun _ ↦ Cutoff.localCubeControl_nonneg _ _

theorem memLp_two_locMeasTail (M : ABKModel d) (m : ℤ) :
    MemLp (locMeasTail (d := d) m) 2 M.P.toMeasure := by
  have hmeas : Measurable (locMeasTail (d := d) m) :=
    Measurable.tsum fun r : ℕ ↦
      (Cutoff.measurable_localCubeControl m).comp (measurable_pi_apply _)
  have h := (Cutoff.hasGammaMomentGrowthWith_cutoffLocalControl M m m (p := 2) one_le_two).1
  have hsample : MemLp (fun ω : Cutoff.CutoffSample d ↦ locMeasTail m ω.1) 2
      (Cutoff.cutoffSampleLaw M).toMeasure := by
    refine (memLp_two_iff_integrable_sq
      (hmeas.comp measurable_subtype_coe).aestronglyMeasurable).2
      (h.congr (ae_of_all _ fun ω ↦ ?_))
    simp only [Real.rpow_two, sq_abs]
    rfl
  have hiff := (Provider.Stream.measurableEmbedding_cutoffSample_val (d := d)).memLp_map_measure_iff
    (μ := (Cutoff.cutoffSampleLaw M).toMeasure) (g := locMeasTail m) (p := 2)
  rw [Cutoff.map_cutoffSampleLaw_val] at hiff
  exact hiff.2 hsample

/-- A finite sum of shells of scales at most `m` is controlled by `Λ` on `□_m`. -/
private theorem locMeas_sum_le_tail {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    {m : ℤ} {s : Finset ℤ} (hs : ∀ k ∈ s, k ≤ m) :
    ∑ k ∈ s, Cutoff.localCubeControl m (ω k) ≤ locMeasTail m ω := by
  have hinj : Set.InjOn (fun k : ℤ ↦ (m - k).toNat) s := by
    intro k hk k' hk' h
    have h1 := hs k hk
    have h2 := hs k' hk'
    simp only at h
    omega
  have h : ∑ k ∈ s, Cutoff.localCubeControl m (ω k) =
      ∑ r ∈ s.image (fun k ↦ (m - k).toNat), Cutoff.localCubeControl m (ω (m - r)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := hs k hk
    rw [show m - ((m - k).toNat : ℤ) = k by omega]
  rw [h]
  exact (Cutoff.lowerTailGood_summable hω m m).sum_le_tsum _
    fun _ _ ↦ Cutoff.localCubeControl_nonneg _ _

private theorem locMeas_abs_one (a c : Fin d) : |(1 : Mat d) a c| ≤ 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- `|a_l(x)| ≤ ν + Λ` on `□_m`, `l ≤ m`. -/
theorem abs_coeffField_le_tail {ν : ℝ} (hν : 0 ≤ ν) {ω : ℤ → ShellField d}
    (hω : Cutoff.LowerTailGood ω) {l m : ℤ} (hl : l ≤ m) {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d m)) (a c : Fin d) :
    |coeffField ν l ω x a c| ≤ ν + locMeasTail m ω := by
  have hsum := summable_shell_entry hω l x a c
  have hval : coeffField ν l ω x a c = ν * (1 : Mat d) a c + ∑' r : ℕ, ω (l - r) x a c := by
    rw [coeffField, dite_eq_left hω, Cutoff.coefficientCutoff_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rfl
  rw [hval]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hν]
    exact mul_le_of_le_one_right hν (locMeas_abs_one a c)
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm fun q ↦ (norm_sum_le _ _).trans ?_
  have hinj : Set.InjOn (fun r : ℕ ↦ l - (r : ℤ)) (Finset.range q) := fun r _ r' _ h ↦ by
    simp only at h
    omega
  refine (Finset.sum_le_sum (g := fun r : ℕ ↦ Cutoff.localCubeControl m (ω (l - r)))
    fun r _ ↦ Cutoff.abs_entry_le_localCubeControl m _ hx a c).trans ?_
  rw [← Finset.sum_image (f := fun k ↦ Cutoff.localCubeControl m (ω k)) hinj]
  refine locMeas_sum_le_tail hω fun k hk ↦ ?_
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hk
  omega

/-- `|ã_L(x)|, |ã_m(x)| ≤ B + ν + Λ` on `□_m`, where `σ̄_l ≤ B` for `l ≤ L' + 1`. -/
theorem abs_patchCoeff_le_tail {ν B : ℝ} (hν : 0 ≤ ν) {σbar : ℤ → ℝ} (h0 : ∀ l, 0 ≤ σbar l)
    {L' L m : ℤ} (hB : ∀ l ≤ L' + 1, σbar l ≤ B) {W' : Set (Vec d)} (hL : L' ≤ L)
    (hm : L ≤ m) {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω) {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d m)) (a c : Fin d) :
    |patchCoeff ν σbar W' L' L ω x a c| ≤ B + ν + locMeasTail m ω ∧
      |patchCoeffFine ν σbar W' L' L m ω x a c| ≤ B + ν + locMeasTail m ω := by
  classical
  have hB0 : 0 ≤ B := (h0 L').trans (hB L' (by omega))
  by_cases hP : x ∈ patch W' L'
  swap
  · have h1 : patchCoeff ν σbar W' L' L ω x = coeffField ν L ω x := by
      rw [patchCoeff, ite_eq_right (fun h : Cutoff.LowerTailGood ω ∧ x ∈ patch W' L' ↦ hP h.2)]
    have h2 : patchCoeffFine ν σbar W' L' L m ω x = coeffField ν m ω x := by
      rw [patchCoeffFine, h1, add_sub_cancel]
    rw [h1, h2]
    exact ⟨(abs_coeffField_le_tail hν hω hm hx a c).trans (by linarith only [hB0]),
      (abs_coeffField_le_tail hν hω le_rfl hx a c).trans (by linarith only [hB0])⟩
  set t := localScale W' L' x with ht
  have htL : ⌊t⌋ ≤ L' := (Int.floor_le_floor (localScale_le hP)).trans_eq (Int.floor_intCast _)
  have hσ : |interpDiffusivity σbar t * (1 : Mat d) a c| ≤ B := by
    have hs0 : 0 ≤ t - ⌊t⌋ := sub_nonneg.2 (Int.floor_le _)
    have hs1 : t - ⌊t⌋ ≤ 1 := by linarith only [Int.lt_floor_add_one t]
    have h1 := hB ⌊t⌋ (by omega)
    have h2 := hB (⌊t⌋ + 1) (by omega)
    have h3 := h0 ⌊t⌋
    have h4 := h0 (⌊t⌋ + 1)
    have h5 : |interpDiffusivity σbar t| ≤ B := by
      unfold interpDiffusivity
      rw [abs_le]
      constructor <;> nlinarith only [hs0, hs1, h1, h2, h3, h4, hB0]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (locMeas_abs_one a c)).trans h5
  have hlow : |∑ k ∈ Finset.Ioc ⌊t⌋ L, patchWeight k t * ω k x a c| ≤
      ∑ k ∈ Finset.Ioc ⌊t⌋ L, Cutoff.localCubeControl m (ω k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (patchWeight_mem_Icc k t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (patchWeight_mem_Icc k t).2).trans
      (Cutoff.abs_entry_le_localCubeControl m (ω k) hx a c)
  have h1 : patchCoeff ν σbar W' L' L ω x a c = interpDiffusivity σbar t * (1 : Mat d) a c +
      ∑ k ∈ Finset.Ioc ⌊t⌋ L, patchWeight k t * ω k x a c := by
    rw [patchCoeff, ite_eq_left (And.intro hω hP)]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← ht]
  have h2 : patchCoeffFine ν σbar W' L' L m ω x a c =
      patchCoeff ν σbar W' L' L ω x a c + ∑ k ∈ Finset.Ioc L m, ω k x a c := by
    rw [patchCoeffFine, Matrix.add_apply, coeffField_sub_coeffField hω hm, Matrix.sum_apply]
  have hfresh : |∑ k ∈ Finset.Ioc L m, ω k x a c| ≤
      ∑ k ∈ Finset.Ioc L m, Cutoff.localCubeControl m (ω k) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      Cutoff.abs_entry_le_localCubeControl m (ω k) hx a c)
  have hL1 : |patchCoeff ν σbar W' L' L ω x a c| ≤
      B + ∑ k ∈ Finset.Ioc ⌊t⌋ L, Cutoff.localCubeControl m (ω k) :=
    h1 ▸ (abs_add_le _ _).trans (add_le_add hσ hlow)
  constructor
  · have h := locMeas_sum_le_tail hω (m := m) (s := Finset.Ioc ⌊t⌋ L)
      fun k hk ↦ (Finset.mem_Ioc.1 hk).2.trans hm
    linarith only [hL1, h, hν]
  · have h := locMeas_sum_le_tail hω (m := m) (s := Finset.Ioc ⌊t⌋ m)
      fun k hk ↦ (Finset.mem_Ioc.1 hk).2
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (htL.trans hL) hm,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)] at h
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    linarith only [hL1, hfresh, h, hν]

end AnomalousScaling.LocalStability
