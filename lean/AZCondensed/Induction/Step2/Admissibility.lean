module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Induction.Step.Admissibility
import AZCondensed.Model.Measurability.Dirichlet
import AZCondensed.Model.Obs.Measurable
import AZCondensed.Model.Series.ShellSeries
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Matrix.MeasurableSpace
import AZCondensed.TwoLevel.StartupA.Pointwise

/-! # The fresh multiplier's admissibility at an induction rung -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise Topology

namespace AZCondensed.Induction

private theorem measurable_growth_cutoff_eval {d : ℕ} (M : ABKModel d)
    (Q : Set (Vec d)) (m : ℤ) (x : Vec d) (hx : x ∈ Q) :
    let μ := M.P.toMeasure
    let s : MeasurableSpace (ℤ → ShellField d) :=
      ⨆ k ≤ m, ⨆ y ∈ Q, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k y) inferInstance
    Measurable[s ⊔ MeasurableSpace.generateFrom {S | μ S = 0}]
      (fun ω : ℤ → ShellField d ↦ coeffField M.nu m ω x) := by
  classical
  intro μ s
  let t := MeasurableSpace.generateFrom {S | μ S = 0}
  have hgood : MeasurableSet[s ⊔ t] {ω : ℤ → ShellField d | Cutoff.LowerTailGood ω} := by
    have hnull := ae_iff.mp (Cutoff.ae_lowerTailGood M)
    exact ((le_sup_right : t ≤ s ⊔ t) _ (MeasurableSpace.measurableSet_generateFrom hnull)).of_compl
  have heval (k : ℤ) (hk : k ≤ m) :
      Measurable[s ⊔ t] (fun ω : ℤ → ShellField d ↦ ω k x) := by
    apply measurable_iff_comap_le.2
    exact (le_iSup₂ (f := fun y (_ : y ∈ Q) ↦ MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k y) inferInstance) x hx).trans
      ((le_iSup₂ (f := fun j (_ : j ≤ m) ↦ ⨆ y ∈ Q, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω j y) inferInstance) k hk).trans le_sup_left)
  let : MeasurableSpace (ℤ → ShellField d) := s ⊔ t
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  let f (ω : ℤ → ShellField d) := (M.nu • (1 : Mat d)) i j +
    ∑' r : ℕ, ω (m - (r : ℤ)) x i j
  have hf : Measurable f := (Measurable.tsum fun (r : ℕ) ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (heval (m - r) (sub_le_self _ (Int.natCast_nonneg r))))).const_add _
  have hfield : (fun ω : ℤ → ShellField d ↦ coeffField M.nu m ω x i j) =
      fun ω ↦ if Cutoff.LowerTailGood ω then f ω else (M.nu • (1 : Mat d)) i j := by
    funext ω
    rw [coeffField]
    split_ifs with hω
    · rw [Cutoff.coefficientCutoff_apply, Matrix.add_apply, Cutoff.cutoff_apply_entry]
    · rfl
  change Measurable (fun ω : ℤ → ShellField d ↦ coeffField M.nu m ω x i j)
  rw [hfield]
  exact hf.ite hgood measurable_const

private theorem measurable_observationVector_sigmaLE {d : ℕ} (M : ABKModel d)
    (n L : ℤ) (z y e' : Vec d) (hm : n + 2 ≤ L)
    (hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (k i : ℝ))
    (hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (hyz : y ∈ cube z (L - 2)) (he' : vecNorm e' = 1) (obs : Observation d n) :
    Measurable[sigmaLE M L] (observationVector M n e' obs z L y) := by
  let : _ := neZero_of_model M
  have hw (z : Vec d) (m : ℤ) (ξ : Vec d) :
      @StronglyMeasurable _ _ _
        ((⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
          MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}) (fun ω : ℤ → ShellField d ↦
        solutionZeroTrace (cube z m) ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (Model.cube_isDomain z m).2.1) ξ 0) := by
    let s : MeasurableSpace (ℤ → ShellField d) :=
      (⨆ k ≤ m, ⨆ x ∈ cube z m, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
    let : MeasurableSpace (ℤ → ShellField d) := s
    let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have hc (ω : ℤ → ShellField d) := (Model.shell_series_ae M).2 ω m
    refine Model.stronglyMeasurable_solutionZeroTrace_continuous M.nu_pos _
      (fun ω ↦ coeffField M.nu m ω) (fun ω ↦ (hc ω).1) (fun ω ↦ (hc ω).2)
      (fun x hx ↦ ?_) _ (fun _ ↦ ξ) measurable_const
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
    refine measurable_of_tendsto_metrizable
      (f := fun i ω ↦ coeffField M.nu m ω (u i)) (fun i ↦ ?_) ?_
    · exact measurable_growth_cutoff_eval M (cube z m) m (u i) (hu i)
    · exact tendsto_pi_nhds.2 fun ω ↦ ((hc ω).1.continuousAt.tendsto.comp hux)
  have h := Model.observationVectors_measurable_of_inputs M hw n L z y e' hm hz hy hyz
  let s : MeasurableSpace (ℤ → ShellField d) :=
    (⨆ k ≤ L, ⨆ x ∈ cube z L, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {S | M.P.toMeasure S = 0}
  have hs : s ≤ sigmaLE M L := by
    unfold s sigmaLE
    apply sup_le_sup_right
    refine iSup_le fun k ↦ iSup_le fun hk ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
    exact ((ShellField.measurable_eval x).comp
      (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_Iic.mpr hk))).comap_le
  cases obs with
  | none => exact h.1.mono hs le_rfl
  | some rv =>
    rcases rv with ⟨⟨r, v⟩, hr₁, hr₂, hv⟩
    have hv' : @Measurable _ _ s (s.prod inferInstance)
        (fun ω : ℤ → ShellField d ↦ (ω, (⟨v, hv⟩ : cube (0 : Vec d) 0))) :=
      (@measurable_id _ s).prodMk measurable_const
    exact ((h.2 he' r hr₁ hr₂).comp hv').mono hs le_rfl

/-- Lemma 9.1 (fresh admissibility). On the induction ladder the first child cube and its
lower-shell observation satisfy the geometric, molecular and measurability conditions of the fresh
multiplier. -/
theorem fresh_child_admissibility {d : ℕ} {J : ℕ} (hJ : 64 ≤ J)
    {γ cstar C₀ lam p : ℝ} (hcstar : 0 < cstar)
    (hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀)
    (hγ : 0 < γ) (hγmax : γ ≤ C₀⁻¹) (hr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹)
    (M : ABKModel d)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀)
    (hρ : molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (k : ℕ) (hk : 3 * J ≤ k) :
    let h := blockLength γ
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    L = ladderScale g₀ h (k - 1) ∧ L' = ladderScale g₀ h (k - 1 - J) ∧
    1 ≤ h ∧ h ≤ 3 * (J : ℤ) * h ∧ p ^ 2 * γ * h ≤ 1 ∧
    molecularRatio M.nu γ cstar L ≤ molecularRatio M.nu γ cstar (n + 2) ∧
    molecularRatio M.nu γ cstar (n + 2) ≤ lam / h ∧
    ∀ zi ∈ cellIndex d (L - 2) (m - 2),
    let z := triadicLatticePoint (L - 2) zi
    let U := cube z (L - 2)
    NullMeasurableSet U volume ∧ U ⊆ cube (0 : Vec d) m ∧ 0 < volume U ∧
    (∀ x ∈ U, ∀ a ∈ U, vecNorm (x - a) ≤ Real.sqrt d * (3 : ℝ) ^ L) ∧
    (∀ x ∈ U, ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)) ∧
    ∀ y : Vec d, (∃ yi : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (yi i : ℝ)) →
      y ∈ cube z (L - 2) → Measurable[sigmaLE M L] (observationVector M n e' obs z L y) := by
  intro h m L L'
  let : _ := neZero_of_model M
  have h256 := (le_max_left (256 : ℝ) _).trans hC₀
  have hinv : C₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [h256])
  have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ (hγmax.trans_lt hinv)
  have hh : 1 ≤ h := Int.ceil_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr hlog.ne))
  have hJh : h ≤ 3 * (J : ℤ) * h := by
    have hJ' : (1 : ℤ) ≤ 3 * (J : ℤ) := by omega
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ' (show 0 ≤ h by omega)
  obtain ⟨hL, hL'⟩ := induction_previous_scales g₀ h J k (by omega)
  have hLn : n + 2 ≤ L := by
    rw [show L = ladderScale g₀ h (k - 1) from hL, ladderScale]
    exact hg₀.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (↑(k - 1) : ℤ) * h))
  have hmolec : molecularRatio M.nu γ cstar L ≤ molecularRatio M.nu γ cstar (n + 2) := by
    unfold molecularRatio
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hLn) (by positivity))) hcstar.le
  refine ⟨hL, hL', hh, hJh, hr.trans hinv.le, hmolec, hρ, ?_⟩
  intro zi hzi z U
  have hLm : L ≤ m := sub_le_self _ (by omega)
  obtain ⟨hU, hsub, hvol, hdist⟩ := Startup.startup_fresh_average_geometry (by omega) hzi
  refine ⟨hU, hsub, hvol, ?_, hdist, ?_⟩
  · intro x hx a ha
    have hnorm : ‖x - a‖ ≤ (3 : ℝ) ^ (L - 2) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have htri := abs_sub (x i - z i) (a i - z i)
      rw [sub_sub_sub_cancel_right] at htri
      linarith only [htri, Prelim.mem_cube_iff_coord.mp hx i, Prelim.mem_cube_iff_coord.mp ha i]
    exact (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.vecNorm_le_sqrt_dim_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hnorm.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
        (Real.sqrt_nonneg _))
  · intro y hy hyz
    exact measurable_observationVector_sigmaLE M n L z y e' hLn ⟨zi, rfl⟩ hy hyz he' obs

end AZCondensed.Induction
