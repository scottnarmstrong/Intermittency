module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.pathIncrement
public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import LagrangianIntermittency.Frozen.Defs.windowOf
public import LagrangianIntermittency.Laws.Joint.Law
public import LagrangianIntermittency.Laws.QuadVar.Bound
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.PathLaw.Quadratic.Partition
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.PathLaw.Triple.Window
import LagrangianIntermittency.PathLaw.Moments.Compare
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Paths.Measurable.Grad
import SpontaneousStochasticity.Brown.Path

/-!
# The rescaled dissipation under the joint law (Theorem 3.18, Step 3)

The rescaled increment `3^{-n}𝖬_t`, the rescaled dissipation `3^{-2n}A_t` computed with a jointly
Borel representative of `∇u`, and the window of the stopped path; their measurability, the
transfer between `𝔼` and the joint law `ℙ`, and the partition-sum estimate under `ℙ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Finset
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.PathLaw

open Laws.QuadVar

variable {d : ℕ}

/-- `𝔼[F] ≤ 𝔼[F']` when `F ≤ F'` for a.e. shells, a.e. starting point and a.e. path. -/
theorem llpath2_lagExpect_mono_ae (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)
    {F F' : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (h : ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m - 2)),
      ∀ᵐ w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure, F ω w ≤ F' ω w) :
    lagExpect M hd hγ m F ≤ lagExpect M hd hγ m F' := by
  refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
  exact mul_le_mul_right (lintegral_mono_ae (hω.mono fun x hx ↦ lintegral_mono_ae hx)) _

section Joint

variable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
  (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)

include hM hc

/-- `𝔼[1_S] = ℙ(S)`. -/
theorem llpath2_lagExpect_indicator
    {S : Set ((ℤ → ShellField d) × ContinuousPath (Vec d))} (hS : MeasurableSet S) :
    lagExpect M hd hγ m (fun ω w ↦
        S.indicator (1 : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞) (ω, w)) =
      Laws.lljoint_law M hd hγ m S := by
  rw [Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun ω w ↦ S.indicator 1 (ω, w))
    (measurable_one.indicator hS)]
  exact lintegral_indicator_one hS

/-- A bound for the conditional probabilities of `S` given the shells and the start integrates to
a bound for `ℙ(S)`. -/
theorem llpath2_measure_le
    {S : Set ((ℤ → ShellField d) × ContinuousPath (Vec d))} (hS : MeasurableSet S)
    {f : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (hc' : c ≠ ⊤)
    (h : ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m - 2)),
      (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure (Prod.mk ω ⁻¹' S) ≤
        c * ∫⁻ w, f (ω, w) ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure) :
    Laws.lljoint_law M hd hγ m S ≤ c * ∫⁻ p, f p ∂(Laws.lljoint_law M hd hγ m) := by
  rw [← llpath2_lagExpect_indicator M hM hc hd hγ m hS,
    ← Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun ω w ↦ f (ω, w)) hf]
  unfold lagExpect
  rw [← lintegral_const_mul' _ _ hc']
  refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
  unfold startAverage
  rw [mul_left_comm, ← lintegral_const_mul' c _ hc']
  refine mul_le_mul_right (lintegral_mono_ae (hω.mono fun x hx ↦ ?_)) _
  have e : (fun w ↦ S.indicator
        (1 : (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ≥0∞) (ω, w)) =
      (Prod.mk ω ⁻¹' S).indicator 1 := rfl
  rw [e, lintegral_indicator_one (measurable_prodMk_left hS)]
  exact hx

/-- A measurable property holding for a.e. shells, start and path holds `ℙ`-a.e. -/
theorem llpath2_ae_joint
    {P : (ℤ → ShellField d) × ContinuousPath (Vec d) → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m - 2)),
      ∀ᵐ w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure, P (ω, w)) :
    ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), P p := by
  have h0 := llpath2_measure_le M hM hc hd hγ m (S := {p | P p}ᶜ) hP.compl (f := fun _ ↦ 0)
    measurable_const ENNReal.one_ne_top (h.mono fun ω hω ↦ hω.mono fun x hx ↦
      (ae_iff.1 hx).trans_le zero_le)
  rw [lintegral_zero, mul_zero] at h0
  exact ae_iff.2 (nonpos_iff_eq_zero.1 h0)

end Joint

/-- The rescaled increment `a 𝖬_t`. -/
@[expose] noncomputable def llpath2_X (M : ABKModel d) (m : ℤ) (ξ : Vec d) (a : ℝ) (t : ℝ≥0)
    (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) : ℝ :=
  a * pathIncrement (cube 0 m) (continuousSolution M m ξ p.1) t p.2

/-- The rescaled dissipation `a² A_t`, computed with the representative `G` of `∇u`. -/
@[expose] noncomputable def llpath2_A (M : ABKModel d) (m : ℤ)
    (G : (ℤ → ShellField d) → Vec d → Vec d) (a : ℝ) (t : ℝ≥0)
    (p : (ℤ → ShellField d) × ContinuousPath (Vec d)) : ℝ :=
  a ^ 2 * (pathDissipation (cube 0 m) M.nu (G p.1) t p.2).toReal

theorem llpath2_measurable_X (M : ABKModel d) (m : ℤ) (ξ : Vec d) (a : ℝ) (t : ℝ≥0) :
    Measurable (llpath2_X M m ξ a t) := by
  have : NeZero d := neZero_of_model M
  have hu : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ continuousSolution M m ξ q.1 q.2 := by
    have h := (Paths.measurable_continuousSolution M m).comp
      (measurable_fst.prodMk ((measurable_const (a := ξ)).prodMk measurable_snd) :
        Measurable fun q : (ℤ → ShellField d) × Vec d ↦ (q.1, ξ, q.2))
    simpa only [Function.comp_def] using h
  exact (Paths.measurable_pathIncrement (cube_isDomain (0 : Vec d) m).1 hu t).const_mul a

theorem llpath2_measurable_A (M : ABKModel d) (m : ℤ)
    {G : (ℤ → ShellField d) → Vec d → Vec d}
    (hG : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ G q.1 q.2) (a : ℝ) (t : ℝ≥0) :
    Measurable (llpath2_A M m G a t) :=
  ((Paths.measurable_pathDissipation (cube_isDomain (0 : Vec d) m).1 M.nu hG t).ennreal_toReal
    ).const_mul (a ^ 2)

/-- The jointly Borel representative of `∇u_m[ξ]` (07, Lemma 7.3). -/
theorem llpath2_exists_grad (M : ABKModel d) (m : ℤ) (ξ : Vec d) :
    ∃ G : (ℤ → ShellField d) → Vec d → Vec d,
      Measurable (fun q : (ℤ → ShellField d) × Vec d ↦ G q.1 q.2) ∧
      ∀ ω, haveI : NeZero d := neZero_of_model M
        ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
        G ω x = solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x := by
  have : NeZero d := neZero_of_model M
  obtain ⟨G, hG, -, -, -, hae⟩ := Paths.exists_gradRepresentative M m
  refine ⟨fun ω x ↦ G ω ξ x, ?_, fun ω ↦ hae ω ξ⟩
  exact hG.comp (measurable_fst.prodMk ((measurable_const (a := ξ)).prodMk measurable_snd) :
    Measurable fun q : (ℤ → ShellField d) × Vec d ↦ (q.1, ξ, q.2))

section Sample

variable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
  (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ) (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1)
  {G : (ℤ → ShellField d) → Vec d → Vec d}
  (hG : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ G q.1 q.2)
  (hGae : ∀ ω, haveI : NeZero d := neZero_of_model M
    ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) m),
      G ω x = solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x)
  (a : ℝ)

include hM hc hξ hG hGae

/-- The partition-sum estimate for a.e. shells and a.e. starting point in `□_{m−2}`. -/
theorem llpath2_sample :
    haveI : NeZero d := ⟨by omega⟩
    ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m - 2)),
      (∀ᵐ w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure, ∀ t,
        pathDissipation (cube 0 m) M.nu (G ω) t w < ⊤ ∧
          pathDissipation (cube 0 m) M.nu (G ω) t w =
            pathDissipation (cube 0 m) M.nu (solutionGrad (cube 0 m) (cube_isDomain 0 m)
              (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω
                (cube_isDomain 0 m).2.1) ξ 0) t w) ∧
      ∀ (s : ℝ≥0) (k : ℕ) (ε : ℝ), 0 < ε →
        (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure
            {w | ε < |llqv_err (llpath2_X M m ξ a) (llpath2_A M m G a) s k (ω, w)|} ≤
          ENNReal.ofReal (4 / ε ^ 2) *
            ∫⁻ w, ENNReal.ofReal (llqv_g (llpath2_X M m ξ a) (llpath2_A M m G a) s k (ω, w))
              ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  filter_upwards [llpath1_ae_omegaReg M hM hc (γ := γ)] with ω hω
  have h := llpath2_partition_bound hd hγ M m hω ξ hξ (G ω)
    (hG.comp measurable_prodMk_left) a (hGae ω)
  exact ae_restrict_of_ae_restrict_of_subset (cube_sub_two_subset 0 m) h

/-- `ℙ`-a.s., `A_t` is finite at every time. -/
theorem llpath2_ae_finite :
    ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), ∀ t,
      pathDissipation (cube 0 m) M.nu (G p.1) t p.2 < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  have h : ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), ∀ k : ℕ,
      pathDissipation (cube 0 m) M.nu (G p.1) k p.2 < ⊤ := by
    refine llpath2_ae_joint M hM hc hd hγ m ?_ ?_
    · have e : {p : (ℤ → ShellField d) × ContinuousPath (Vec d) | ∀ k : ℕ,
          pathDissipation (cube 0 m) M.nu (G p.1) k p.2 < ⊤} =
          ⋂ k : ℕ, {p | pathDissipation (cube 0 m) M.nu (G p.1) k p.2 < ⊤} := by
        ext p; simp
      rw [e]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt
        (Paths.measurable_pathDissipation (cube_isDomain (0 : Vec d) m).1 M.nu hG _)
        measurable_const
    · filter_upwards [llpath2_sample M hM hc hd hγ m ξ hξ hG hGae 1] with ω hω
      filter_upwards [hω] with x hx
      filter_upwards [hx.1] with w hw k
      exact (hw k).1
  filter_upwards [h] with p hp t
  exact (lllaw1_pathDissipation_mono _ _ _ (Nat.le_ceil t) p.2).trans_lt (hp _)

/-- `ℙ`-a.s., `a² A` is nondecreasing and starts at `0`. -/
theorem llpath2_ae_monotone :
    ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m),
      Monotone (fun t ↦ llpath2_A M m G a t p) ∧ llpath2_A M m G a 0 p = 0 := by
  filter_upwards [llpath2_ae_finite M hM hc hd hγ m ξ hξ hG hGae] with p hp
  refine ⟨fun t t' h ↦ mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hp t').ne
    (lllaw1_pathDissipation_mono _ _ _ h _)) (sq_nonneg a), ?_⟩
  have h : stoppedTime (cube (0 : Vec d) m) 0 p.2 = 0 := by simp [stoppedTime]
  simp only [llpath2_A, pathDissipation, h, NNReal.coe_zero, Set.Ico_self,
    Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero, mul_zero]

/-- The partition-sum estimate under `ℙ`. -/
theorem llpath2_joint_error (s : ℝ≥0) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Laws.lljoint_law M hd hγ m
        {p | ε < |llqv_err (llpath2_X M m ξ a) (llpath2_A M m G a) s k p|} ≤
      ENNReal.ofReal (4 / ε ^ 2) *
        ∫⁻ p, ENNReal.ofReal (llqv_g (llpath2_X M m ξ a) (llpath2_A M m G a) s k p)
          ∂(Laws.lljoint_law M hd hγ m) := by
  have : NeZero d := ⟨by omega⟩
  have hX := llpath2_measurable_X M m ξ a
  have hA := llpath2_measurable_A M m hG a
  have hmod : ∀ f : ℝ≥0 → (ℤ → ShellField d) × ContinuousPath (Vec d) → ℝ,
      (∀ t, Measurable (f t)) → Measurable fun p ↦ llqv_modulus (fun t ↦ f t p) s k :=
    fun f hf ↦ Finset.measurable_range_sup''
      (f := fun i p ↦ |f (llqv_pt s k (i + 1)) p - f (llqv_pt s k i) p|)
      fun _ _ ↦ continuous_abs.measurable.comp ((hf _).sub (hf _))
  have herr : Measurable (llqv_err (llpath2_X M m ξ a) (llpath2_A M m G a) s k) :=
    (Finset.measurable_sum _ fun i _ ↦ ((hX _).sub (hX _)).pow_const 2).sub (hA s)
  have hgm : Measurable (llqv_g (llpath2_X M m ξ a) (llpath2_A M m G a) s k) :=
    ((((hmod _ hX).pow_const 2).mul (hA s)).add ((hmod _ hX).pow_const 4)).add
      ((hmod _ hA).mul (hA s))
  refine llpath2_measure_le M hM hc hd hγ m
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp herr))
    hgm.ennreal_ofReal ENNReal.ofReal_ne_top ?_
  filter_upwards [llpath2_sample M hM hc hd hγ m ξ hξ hG hGae a] with ω hω
  filter_upwards [hω] with x hx
  exact hx.2 s k ε hε

/-- `𝔼[F]` does not change if `∇u` is replaced by its representative `G` in `A`. -/
theorem llpath2_lagExpect_grad
    (F : (ℤ → ShellField d) → ContinuousPath (Vec d) → (ℝ≥0 → ℝ≥0∞) → ℝ≥0∞) :
    haveI : NeZero d := ⟨by omega⟩
    lagExpect M hd hγ m (fun ω w ↦ F ω w fun t ↦ pathDissipation (cube 0 m) M.nu
        (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) t w) =
      lagExpect M hd hγ m (fun ω w ↦ F ω w fun t ↦ pathDissipation (cube 0 m) M.nu (G ω) t w) := by
  have : NeZero d := ⟨by omega⟩
  refine le_antisymm (llpath2_lagExpect_mono_ae M hd hγ m ?_)
    (llpath2_lagExpect_mono_ae M hd hγ m ?_)
  all_goals
    filter_upwards [llpath2_sample M hM hc hd hγ m ξ hξ hG hGae 1] with ω hω
    filter_upwards [hω] with x hx
    filter_upwards [hx.1] with w hw
    exact le_of_eq (congrArg (F ω w) (funext fun t ↦ by rw [(hw t).2]))

end Sample

/-- The window `s ↦ 3^{-n}(X_{sτ_n ∧ T} − X_0)` on `[0, t₀]`. -/
@[expose] noncomputable def llpath2_window (M : ABKModel d) (m n : ℤ) (t₀ : ℝ)
    (w : ContinuousPath (Vec d)) : C(Set.Icc (0 : ℝ) t₀, Vec d) :=
  windowOf 0 t₀ (diffusiveTime M n) fun t ↦
    (3 : ℝ) ^ (-n) • (w (stoppedTime (cube 0 m) t w) - w 0)

/-- The window of the stopped path is a measurable function of the path. -/
theorem llpath2_measurable_window (M : ABKModel d) (m n : ℤ) (t₀ : ℝ) :
    Measurable (llpath2_window M m n t₀) :=
  have : NeZero d := neZero_of_model M
  llpath1_measurable_stoppedWindow (cube_isDomain (0 : Vec d) m).1 t₀ _ _

/-- The values of the window of the stopped path. -/
theorem llpath2_window_apply (M : ABKModel d) (m n : ℤ) (t₀ : ℝ)
    (w : ContinuousPath (Vec d)) (s : Set.Icc (0 : ℝ) t₀) :
    llpath2_window M m n t₀ w s = (3 : ℝ) ^ (-n) •
      (w (stoppedTime (cube 0 m) ((s : ℝ) * diffusiveTime M n).toNNReal w) - w 0) :=
  windowOf_apply ((((map_continuous w).comp ((llpath1_continuous_stoppedTime (cube 0 m) w).comp
    (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)))).sub
    continuous_const).const_smul ((3 : ℝ) ^ (-n))) s

end LagrangianIntermittency.PathLaw
