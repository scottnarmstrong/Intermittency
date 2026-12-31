module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Laws.Joint.Law
public import LagrangianIntermittency.PathLaw.SimilarityBind.Quenched
public import LagrangianIntermittency.PathLaw.SimilarityBind.Window
import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.Laws.Joint.Window
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Process.Quadratic.Dissipation
import LagrangianIntermittency.Tree.Reduction.Defs

/-!
# The rescaled windows `M̃`, `Ã` of one model (Theorem 3.18 and Corollary 3.20)

`M̃_s = 3^{-n} 𝖬_{sτ_n}` and `Ã_s = 3^{-2n} A_{sτ_n}`, the latter computed with a jointly Borel
representative `g'` of `∇u`; their measurability under the joint law, and the functionals of
Corollary 3.20 in terms of them on the paths where `A` is finite and agrees with AZ's.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ} [NeZero d] (M : ABKModel d) (m n : ℤ)

/-- `M̃` on the window `[0, t₁]`. -/
@[expose] noncomputable def llsim_winM (ξ : Vec d) (t₁ : ℝ) (ω : ℤ → ShellField d)
    (w : ContinuousPath (Vec d)) : C(Set.Icc (0 : ℝ) t₁, ℝ) :=
  windowOf 0 t₁ (diffusiveTime M n) fun t ↦
    (3 : ℝ) ^ (-n) * pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w

/-- `Ã` on the window `[0, t₁]`, computed with the representative `g'` of `∇u`. -/
@[expose] noncomputable def llsim_winA (g' : (ℤ → ShellField d) → Vec d → Vec d) (t₁ : ℝ)
    (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) : C(Set.Icc (0 : ℝ) t₁, ℝ) :=
  windowOf 0 t₁ (diffusiveTime M n) fun t ↦
    (3 : ℝ) ^ (-(2 * n)) * (pathDissipation (cube 0 m) M.nu (g' ω) t w).toReal

omit [NeZero d] in
private theorem llsim_sq (n : ℤ) : (3 : ℝ) ^ (-(2 * n)) = ((3 : ℝ) ^ (-n)) ^ 2 := by
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

omit [NeZero d] in
private theorem llsim_scale :
    ((3 : ℝ) ^ (-n)) ^ 2 * diffusiveTime M n * sigmaBar M n = 1 := by
  have h3 : (3 : ℝ) ^ (-(2 * n)) * (3 : ℝ) ^ (2 * n) = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have hσ : sigmaBar M n ≠ 0 := (Annealed.sigmaBar M n).2.ne'
  have e : diffusiveTime M n * sigmaBar M n = (3 : ℝ) ^ (2 * n) := div_mul_cancel₀ _ hσ
  rw [← llsim_sq, mul_assoc, e, h3]

private theorem llsim_continuous_increment (ξ : Vec d) (ω : ℤ → ShellField d)
    (w : ContinuousPath (Vec d)) :
    Continuous fun t ↦ pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w :=
  ((Paths.isContinuousRep_continuousSolution M m ξ ω).1.comp
    ((map_continuous w).comp (llpath1_continuous_stoppedTime _ w))).sub continuous_const

section Dissipation

variable {g' : (ℤ → ShellField d) → Vec d → Vec d}
  (hg' : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ g' q.1 q.2)
include hg'

omit [NeZero d] in
private theorem llsim_dissipation_facts (ω : ℤ → ShellField d) (w : ContinuousPath (Vec d)) :
    Monotone (fun t ↦ pathDissipation (cube 0 m) M.nu (g' ω) t w) ∧
      ((∀ t, pathDissipation (cube 0 m) M.nu (g' ω) t w < ⊤) →
        Continuous fun t ↦ pathDissipation (cube 0 m) M.nu (g' ω) t w) := by
  have h := Process.ljmartB_adapted_A (cube_isDomain (0 : Vec d) m).1 M.nu
    (g := g' ω) (hg'.comp measurable_prodMk_left)
  exact ⟨h.2.1 w, h.2.2 w⟩

omit [NeZero d] in
/-- The value of `Ã` on a path on which `A` is finite. -/
theorem llsim_winA_apply {t₁ : ℝ} {ω : ℤ → ShellField d} {w : ContinuousPath (Vec d)}
    (hfin : ∀ t, pathDissipation (cube 0 m) M.nu (g' ω) t w < ⊤) (s : Set.Icc (0 : ℝ) t₁) :
    llsim_winA M m n g' t₁ ω w s = (3 : ℝ) ^ (-(2 * n)) *
      (pathDissipation (cube 0 m) M.nu (g' ω) ((s : ℝ) * diffusiveTime M n).toNNReal w).toReal := by
  refine windowOf_apply (f := fun t ↦ (3 : ℝ) ^ (-(2 * n)) *
    (pathDissipation (cube 0 m) M.nu (g' ω) t w).toReal) (continuous_const.mul ?_) s
  exact (ENNReal.continuousOn_toReal.comp_continuous
    ((llsim_dissipation_facts M m hg' ω w).2 hfin) fun t ↦ (hfin t).ne).comp
    (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const))

omit [NeZero d] in
/-- `Ã` is a.e.-measurable for the joint law. -/
theorem llsim_aemeasurable_winA {cstar γ : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (hfin : llsim_Quenched M hd hγ m fun ω w ↦
      ∀ t, pathDissipation (cube 0 m) M.nu (g' ω) t w < ⊤) (t₁ : ℝ) :
    AEMeasurable (fun p ↦ llsim_winA M m n g' t₁ p.1 p.2) (Laws.lljoint_law M hd hγ m) := by
  have hU : IsOpen (cube (0 : Vec d) m) := (cube_isDomain (0 : Vec d) m).1
  obtain ⟨A, hA⟩ : ∃ A : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0 → ℝ≥0∞,
      A = fun p t ↦ pathDissipation (cube 0 m) M.nu (g' p.1) t p.2 := ⟨_, rfl⟩
  have hm (t : ℝ≥0) : Measurable fun p ↦ A p t := by
    rw [hA]
    exact Paths.measurable_pathDissipation hU M.nu hg' t
  have hmono (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) :
      Monotone (A p) ∧ ((∀ t, A p t < ⊤) → Continuous (A p)) := by
    rw [hA]
    exact llsim_dissipation_facts M m hg' p.1 p.2
  have hae : ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), ∀ k : ℕ, A p k < ⊤ := by
    refine llsim_ae_joint M hd hγ m hM hc (P := fun ω w ↦ ∀ k : ℕ, A (ω, w) k < ⊤) ?_ ?_
    · have e : {p : (ℤ → ShellField d) × ContinuousPath (Vec d) |
          ∀ k : ℕ, A (p.1, p.2) k < ⊤} = ⋂ k : ℕ, {p | A p k < ⊤} := by
        ext p
        simp
      rw [e]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hm k) measurable_const
    · rw [hA]
      exact hfin.mono fun ω h ↦ h.mono fun x h ↦ h.mono fun w h k ↦ h k
  have htime : Continuous fun s : Set.Icc (0 : ℝ) t₁ ↦ ((s : ℝ) * diffusiveTime M n).toNNReal :=
    continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)
  have e : (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
        llsim_winA M m n g' t₁ p.1 p.2) =
      fun p ↦ windowOf 0 t₁ (diffusiveTime M n)
        fun t ↦ (3 : ℝ) ^ (-(2 * n)) * (A p t).toReal := by
    rw [hA]
    rfl
  rw [e]
  refine Laws.lljoint_aemeasurable_windowOf
    (f := fun p t ↦ (3 : ℝ) ^ (-(2 * n)) * (A p t).toReal)
    (fun t ↦ ((hm t).ennreal_toReal.const_mul _).aemeasurable) (hae.mono fun p hp ↦ ?_)
  have h' (t : ℝ≥0) : A p t < ⊤ := ((hmono p).1 (Nat.le_ceil t)).trans_lt (hp _)
  exact continuous_const.mul ((ENNReal.continuousOn_toReal.comp_continuous ((hmono p).2 h')
    fun t ↦ (h' t).ne).comp htime)

omit hg' in
/-- `M̃` is a.e.-measurable for the joint law. -/
theorem llsim_aemeasurable_winM (ξ : Vec d) (t₁ : ℝ)
    (μ : Measure ((ℤ → ShellField d) × ContinuousPath (Vec d))) :
    AEMeasurable (fun p ↦ llsim_winM M m n ξ t₁ p.1 p.2) μ := by
  have hU : IsOpen (cube (0 : Vec d) m) := (cube_isDomain (0 : Vec d) m).1
  obtain ⟨Mp, hMp⟩ : ∃ Mp : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0 → ℝ,
      Mp = fun p t ↦ pathIncrement (cube 0 m) (continuousSolution M m ξ p.1) t p.2 := ⟨_, rfl⟩
  have hm (t : ℝ≥0) : Measurable fun p ↦ Mp p t := by
    have hf : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ (q.1, ξ, q.2) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hu : Measurable fun q : (ℤ → ShellField d) × Vec d ↦
        continuousSolution M m ξ q.1 q.2 := by
      have h := (Paths.measurable_continuousSolution M m).comp hf
      simpa only [Function.comp_def] using h
    rw [hMp]
    exact Paths.measurable_pathIncrement hU hu t
  have hcont (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) : Continuous (Mp p) := by
    rw [hMp]
    exact llsim_continuous_increment M m ξ p.1 p.2
  have htime : Continuous fun s : Set.Icc (0 : ℝ) t₁ ↦ ((s : ℝ) * diffusiveTime M n).toNNReal :=
    continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)
  have e : (fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
        llsim_winM M m n ξ t₁ p.1 p.2) =
      fun p ↦ windowOf 0 t₁ (diffusiveTime M n) fun t ↦ (3 : ℝ) ^ (-n) * Mp p t := by
    rw [hMp]
    rfl
  rw [e]
  exact Laws.lljoint_aemeasurable_windowOf (f := fun p t ↦ (3 : ℝ) ^ (-n) * Mp p t)
    (fun t ↦ ((hm t).const_mul _).aemeasurable)
    (ae_of_all _ fun p ↦ continuous_const.mul ((hcont p).comp htime))

/-- The functionals of Corollary 3.20 in terms of `M̃` and `Ã`, on a path on which `A` is finite:
the windows of `A_{sτ}/(2sτσ̄_m)` and of `Θ`, the process `Θ` itself, the dissipation window, and
the two entries of the pair at `s = 1`. -/
theorem llsim_identities (ξ : Vec d) {ε t₀ : ℝ} (hε : 0 < ε) (hεt : ε < t₀)
    {ω : ℤ → ShellField d} {w : ContinuousPath (Vec d)}
    (hfin : ∀ t, pathDissipation (cube 0 m) M.nu (g' ω) t w < ⊤) :
    let A : ℝ≥0 → ℝ≥0∞ := fun t ↦ pathDissipation (cube 0 m) M.nu (g' ω) t w
    let Mp : ℝ≥0 → ℝ := fun t ↦ pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w
    let τ : ℝ := diffusiveTime M n
    let x : ℝ × C(Set.Icc (0 : ℝ) t₀, ℝ) × C(Set.Icc (0 : ℝ) t₀, ℝ) :=
      (sigmaBar M n / sigmaBar M m, llsim_winM M m n ξ t₀ ω w, llsim_winA M m n g' t₀ ω w)
    (Continuous (fun s : Set.Icc ε t₀ ↦
          (A ((s : ℝ) * τ).toNNReal).toReal /
            (2 * (((s : ℝ) * τ).toNNReal : ℝ) * sigmaBar M m)) ∧
        (0 < A (ε * τ).toNNReal → Continuous (fun s : Set.Icc ε t₀ ↦
          Mp ((s : ℝ) * τ).toNNReal / Real.sqrt (A ((s : ℝ) * τ).toNNReal).toReal))) ∧
      (if 0 < A (ε * τ).toNNReal then
          windowOf ε t₀ τ (fun t ↦ Mp t / Real.sqrt (A t).toReal) else 0) =
        llsim_ratio (x.2.1.comp (llsim_incl hε.le), x.2.2.comp (llsim_incl hε.le)) ∧
      windowOf ε t₀ τ (fun t ↦ (A t).toReal / (2 * (t : ℝ) * sigmaBar M m)) =
        x.1 • (x.2.2.comp (llsim_incl hε.le) * llsim_weight hε) ∧
      (A (ε * τ).toNNReal = 0 ↔ x.2.2 ⟨ε, hε.le, hεt.le⟩ = 0) := by
  intro A Mp τ x
  have h := llsim_dissipation_facts M m hg' ω w
  have key := llsim_window_eq (llsim_continuous_increment M m ξ ω w) h.1 hfin (h.2 hfin)
    (zpow_pos (by norm_num : (0 : ℝ) < 3) (-n)) (Tree.lltree2_diffusiveTime_pos M n) (llsim_scale M n)
    (σ := sigmaBar M m) (Annealed.sigmaBar M n).2.ne' hε hεt
  simp only [← llsim_sq] at key
  refine ⟨key.1, key.2.1, key.2.2, ?_⟩
  change _ ↔ llsim_winA M m n g' t₀ ω w _ = 0
  rw [llsim_winA_apply M m n hg' hfin]
  have h3 : (3 : ℝ) ^ (-(2 * n)) ≠ 0 := (zpow_pos (by norm_num) _).ne'
  change A (ε * τ).toNNReal = 0 ↔ (3 : ℝ) ^ (-(2 * n)) * (A (ε * τ).toNNReal).toReal = 0
  rw [mul_eq_zero, or_iff_right h3, ENNReal.toReal_eq_zero_iff,
    or_iff_left (show A (ε * τ).toNNReal ≠ ⊤ from (hfin _).ne)]

/-- The pair `(𝖬_τ A_τ^{−1/2}, A_τ/(2τσ̄_m))` of Corollary 3.20 in terms of `M̃_1` and `Ã_1`. -/
theorem llsim_identities_one (ξ : Vec d) {ω : ℤ → ShellField d} {w : ContinuousPath (Vec d)}
    (hfin : ∀ t, pathDissipation (cube 0 m) M.nu (g' ω) t w < ⊤) (s : Set.Icc (0 : ℝ) 1)
    (hs : (s : ℝ) = 1) :
    let A : ℝ≥0∞ := pathDissipation (cube 0 m) M.nu (g' ω) (diffusiveTime M n).toNNReal w
    let Mp : ℝ := pathIncrement (cube 0 m) (continuousSolution M m ξ ω)
      (diffusiveTime M n).toNNReal w
    (if A = 0 then 0 else Mp / Real.sqrt A.toReal) =
        llsim_winM M m n ξ 1 ω w s / Real.sqrt (llsim_winA M m n g' 1 ω w s) ∧
      A.toReal / (2 * ((diffusiveTime M n).toNNReal : ℝ) * sigmaBar M m) =
        sigmaBar M n / sigmaBar M m * llsim_winA M m n g' 1 ω w s / 2 := by
  intro A Mp
  have hτ := Tree.lltree2_diffusiveTime_pos M n
  have hα : 0 < (3 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have htime : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ ((s : ℝ) * diffusiveTime M n).toNNReal :=
    continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)
  have hM1 : llsim_winM M m n ξ 1 ω w s = (3 : ℝ) ^ (-n) * Mp := by
    refine (windowOf_apply (f := fun t ↦ (3 : ℝ) ^ (-n) *
      pathIncrement (cube 0 m) (continuousSolution M m ξ ω) t w)
      (continuous_const.mul ((llsim_continuous_increment M m ξ ω w).comp htime)) s).trans ?_
    rw [hs, one_mul]
  have hA1 : llsim_winA M m n g' 1 ω w s = ((3 : ℝ) ^ (-n)) ^ 2 * A.toReal := by
    rw [llsim_winA_apply M m n hg' hfin, hs, one_mul, llsim_sq]
  rw [hM1, hA1]
  constructor
  · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα.le, mul_div_mul_left _ _ hα.ne']
    split_ifs with h
    · rw [h, ENNReal.toReal_zero, Real.sqrt_zero, div_zero]
    · rfl
  · have hτ' : diffusiveTime M n = (((3 : ℝ) ^ (-n)) ^ 2 * sigmaBar M n)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linear_combination llsim_scale M n)
    have hσ : sigmaBar M m ≠ 0 := (Annealed.sigmaBar M m).2.ne'
    have hσ' : sigmaBar M n ≠ 0 := (Annealed.sigmaBar M n).2.ne'
    have := hα.ne'
    rw [Real.coe_toNNReal _ hτ.le, hτ']
    field_simp

end Dissipation

end LagrangianIntermittency.PathLaw
