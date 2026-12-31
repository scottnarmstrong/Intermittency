module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Laws.Joint.Law
import AnomalousScaling.Model.Core.Facts
import LagrangianIntermittency.Frozen.pathIncrement_martingale
import LagrangianIntermittency.PathLaw.Triple.Start
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Process.Quadratic.Dissipation

/-!
# Quenched facts transported to the joint law (Corollary 3.20)

Almost surely for the joint law the dissipation `A_t` computed with AZ's representative of `∇u` is
finite for every `t` and agrees with the one computed with a jointly Borel representative
(Proposition 4.4(d)).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ} (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m : ℤ)

/-- `P ω w` holds for almost every sample of the shells, starting point of `□_{m−2}` and path. -/
@[expose] def llsim_Quenched (P : (ℤ → ShellField d) → ContinuousPath (Vec d) → Prop) : Prop :=
  ∀ᵐ ω ∂M.P.toMeasure, ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) (m - 2)),
    ∀ᵐ w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure, P ω w

/-- Functionals which agree quenched almost surely have the same expectation. -/
theorem llsim_lagExpect_congr {G H : (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ≥0∞}
    (h : llsim_Quenched M hd hγ m fun ω w ↦ G ω w = H ω w) :
    lagExpect M hd hγ m G = lagExpect M hd hγ m H := by
  refine lintegral_congr_ae (h.mono fun ω hω ↦ ?_)
  exact congrArg (_ * ·) (lintegral_congr_ae (hω.mono fun x hx ↦ lintegral_congr_ae hx))

/-- A measurable property which holds quenched almost surely holds almost surely for the joint
law. -/
theorem llsim_ae_joint {cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    {P : (ℤ → ShellField d) → ContinuousPath (Vec d) → Prop}
    (hP : MeasurableSet {p : (ℤ → ShellField d) × ContinuousPath (Vec d) | P p.1 p.2})
    (h : llsim_Quenched M hd hγ m P) :
    ∀ᵐ p ∂(Laws.lljoint_law M hd hγ m), P p.1 p.2 := by
  classical
  have h0 : lagExpect M hd hγ m (fun ω w ↦ if P ω w then 0 else 1) =
      lagExpect M hd hγ m (fun _ _ ↦ 0) :=
    llsim_lagExpect_congr M hd hγ m (h.mono fun ω hω ↦ hω.mono fun x hx ↦
      hx.mono fun w hw ↦ ite_eq_left hw)
  have hm : Measurable fun p : (ℤ → ShellField d) × ContinuousPath (Vec d) ↦
      if P p.1 p.2 then (0 : ℝ≥0∞) else 1 := Measurable.ite hP measurable_const measurable_const
  rw [Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun ω w ↦ if P ω w then 0 else 1) hm,
    Laws.lljoint_lagExpect_eq M hM hc hd hγ m (G := fun _ _ ↦ 0) measurable_const,
    lintegral_zero, lintegral_eq_zero_iff hm] at h0
  filter_upwards [h0] with p hp
  by_contra hn
  rw [ite_eq_right hn] at hp
  exact one_ne_zero hp

/-- There is a jointly Borel representative `g'` of `∇u_m[ξ]` whose dissipation is, quenched
almost surely, finite at all times and equal to that of AZ's representative `solutionGrad`. -/
theorem llsim_exists_grad {cstar : ℝ} (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (ξ : Vec d)
    (hξ : Book.Ch02.vecNorm ξ = 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ g' : (ℤ → ShellField d) → Vec d → Vec d,
      Measurable (fun q : (ℤ → ShellField d) × Vec d ↦ g' q.1 q.2) ∧
      llsim_Quenched M hd hγ m fun ω w ↦ ∀ t,
        pathDissipation (cube 0 m) M.nu (g' ω) t w =
            pathDissipation (cube 0 m) M.nu (solutionGrad (cube 0 m) (cube_isDomain 0 m)
              (coeffField M.nu m ω)
              (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) t w ∧
          pathDissipation (cube 0 m) M.nu (g' ω) t w < ⊤ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨G, hG, -, -, -, -, hae⟩ := Paths.exists_gradRepresentative_omegaReg M hM hc m
  have hg' : Measurable fun q : (ℤ → ShellField d) × Vec d ↦ G q.1 ξ q.2 :=
    hG.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  refine ⟨fun ω ↦ G ω ξ, hg', (llpath1_ae_omegaReg M hM hc).mono fun ω hω ↦ ?_⟩
  have hUV : cube (0 : Vec d) (m - 2) ⊆ cube 0 m := cube_sub_two_subset 0 m
  have hcongr := Process.ljmartB_dissipation_congr hd hγ M m hω ξ (G ω ξ)
    (hg'.comp measurable_prodMk_left) (hae ω hω ξ)
  have hfin := (pathIncrement_martingale hd hγ M m hω ξ hξ).2.2.1
  dsimp only at hfin
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hUV hcongr,
    ae_restrict_of_ae_restrict_of_subset hUV hfin] with x hx1 hx2
  set g : Vec d → Vec d := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 with hg
  have hgm : Measurable g := hg ▸ measurable_const.add (Lp.stronglyMeasurable _).measurable
  have hadapt := Process.ljmartB_adapted_A (cube_isDomain (0 : Vec d) m).1 M.nu hgm
  have hk : ∀ᵐ w ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure,
      ∀ k : ℕ, pathDissipation (cube 0 m) M.nu g k w < ⊤ :=
    ae_all_iff.2 fun k ↦ ae_lt_top
      ((hadapt.1 k).mono (ContinuousPath.canonicalFiltration.le _) le_rfl) (hx2.1 k).ne
  filter_upwards [hx1, hk] with w h1 h2 t
  refine ⟨h1 t, ?_⟩
  rw [h1 t]
  exact (hadapt.2.1 w (Nat.le_ceil t)).trans_lt (h2 _)

end LagrangianIntermittency.PathLaw
