module

public import AnomalousScaling.Model.Core.Rotation
public import LagrangianIntermittency.InviscidRes.Semigroup.Main
import LagrangianIntermittency.InviscidRes.Holder.Glue
import LagrangianIntermittency.InviscidRes.HolderLimit.Basic
import LagrangianIntermittency.InviscidRes.HolderViscous.Main
import LagrangianIntermittency.InviscidRes.Linf.Main
import LagrangianIntermittency.InviscidRes.Null.Main
import SpontaneousStochasticity.Credit.Cascade.CurrentEvents

/-! # The Hölder representative of the inviscid resolvent (SS10:508–514, 06:86–89)

Almost surely, for `G = ℝ^d` or a triadic cube, every `λ > 0` and every `f ∈ L²(G) ∩ L^∞`, the
resolvent `(λ − L_G)^{-1} f` has a continuous representative on `G` which is
`(1 − Creg √γ)`-Hölder on every compact subset of `G`.

The unit resolvent is handled by the limit of the viscous resolvents (`lrcut_uniform`,
`lrlim_holder`) on grid cubes, then glued (`lrhold_glue`); a general `λ` reduces to `λ = 1` with
the forcing `f + (1 − λ) u` (`lrlinf_shift`, `lrlinf_resolvent`). -/

public section

open MeasureTheory Filter Set Homogenization MarkovProcess MarkovProcess.Semigroup TopologicalSpace
  Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity
open scoped Topology

namespace LagrangianIntermittency.InviscidRes

/-- **`lrhold_holder`** (SS10:508–514; 06:89). Constants first: `Creg` is that of
`cutoff_regularity`. For `γ ≤ γSS` and `P` a shell law, almost surely: for `G = ℝ^d` or a triadic
cube, every `λ > 0` and every `f ∈ L²(G) ∩ L^∞`, the resolvent `(λ − L_G)^{-1} f` of the inviscid
diffusion agrees a.e. on `G` with a function `w` continuous on `G` and `(1 − Creg √γ)`-Hölder on
every compact subset of `G`. -/
theorem lrhold_holder (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS + γSS ≤ 1 / 4 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d))) →
        ∃ w : Vec d → ℝ, ContinuousOn w G ∧
          w =ᵐ[volume.restrict (G : Set (Vec d))] ⇑(inviscidResolvent hd hγ ω G lam f) ∧
          ∀ K : Set (Vec d), IsCompact K → K ⊆ G → ∃ C : ℝ, 0 ≤ C ∧
            ∀ x ∈ K, ∀ y ∈ K,
              |w x - w y| ≤ C * Book.Ch02.vecNorm (x - y) ^ (1 - Creg * Real.sqrt γ) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Creg, gcut, hCreg, hcut0, -, -, hcut⟩ := lrcut_uniform d hd cstar hcstar
  obtain ⟨gsemi, hsemi0, -, hsemi⟩ := lrsemi_event d hd cstar hcstar
  obtain ⟨gdom, hdom⟩ := Cascade.domain_common_event d hd cstar hcstar
  have hC0 : 0 < Creg := zero_lt_one.trans_le hCreg
  set γSS := min (min gcut gsemi) (min gdom.1 (min (1 / 32) (1 / (64 * Creg ^ 2)))) with hγSS
  have h32 : γSS ≤ 1 / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h64 : γSS ≤ 1 / (64 * Creg ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h0 : 0 < γSS :=
    lt_min (lt_min hcut0 hsemi0) (lt_min gdom.2.1 (lt_min (by norm_num) (by positivity)))
  have hsqrt : Creg * Real.sqrt γSS ≤ 1 / 8 := by
    have h : Real.sqrt γSS ≤ 1 / (8 * Creg) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, h64.trans_eq ?_⟩
      ring
    refine (mul_le_mul_of_nonneg_left h hC0.le).trans_eq ?_
    field_simp
  refine ⟨Creg, γSS, hCreg, h0, h32, by linarith, fun γ hγ hle P hP ↦ ?_⟩
  obtain ⟨A, hA, hsign, -, -, hlim⟩ := hsemi γ hγ
    (hle.trans ((min_le_left _ _).trans (min_le_right _ _))) P hP
  obtain ⟨B, Acc, -, hBA, -, hBm, hB1, hAcc, hAccSign, hBAcc, -⟩ := hdom γ
    ⟨hγ.1, hle.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ P hP A hA _ hlim
  have hlaw : ∀ ω (hω : ω ∈ A),
      IsInviscidLaw hd hγ ⟨ω, hA hω⟩ (inviscidDiffusion hd hγ ω) := fun ω hω ↦
    lrsemi_isInviscidLaw_of_viscous hd hγ
      (V := Viscous.livePathLawFor hd hγ ⟨ω, hA hω⟩)
      (Viscous.livePathLawFor_isViscousPathFamily hd hγ _) (hlim.2.2.2 ⟨ω, hω⟩)
  have hBae : ∀ᵐ ω ∂P.toMeasure, ω ∈ B := ae_iff.2 ((prob_compl_eq_zero_iff hBm).2 hB1)
  filter_upwards [hBae, hcut hγ (hle.trans ((min_le_left _ _).trans (min_le_left _ _))) hP hA
    hlim hAcc hAccSign] with ω hωB hω G hG lam hlam f hf
  have hωA := hBA hωB
  set α : ℝ := 1 - Creg * Real.sqrt γ with hα
  have hα1 : α ≤ 1 := sub_le_self _ (mul_nonneg hC0.le (Real.sqrt_nonneg _))
  have hα0 : 0 < α := by
    have := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hC0.le).trans hsqrt
    linarith
  -- the resolvent solves the unit resolvent equation with a bounded forcing `f'`
  obtain ⟨S, hS⟩ := lrsemi_semigroup hd hγ hA hsign hlaw hωA G hG
  obtain ⟨hex, hres⟩ := lrsemi_existsUnique hd hγ G S hS lam hlam f
  set u := inviscidResolvent hd hγ ω G lam f with hudef
  have hu : HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f) := by
    obtain ⟨u₀, hu₀⟩ := hex.exists
    rwa [show u = u₀ from inviscidResolvent_eq hd hγ ω G lam f hex hu₀]
  have huinf : MemLp (⇑u) ⊤ (volume.restrict (G : Set (Vec d))) := by
    rw [hres]
    exact (lrlinf_resolvent G S hS (fun t N hN hN0 ↦
      lrnull_inviscid hd hγ hlim hωA _ t N hN hN0) ⟨lam, hlam⟩ f hf).1
  set f' := f + (1 - lam) • u with hf'def
  have hf' : MemLp (⇑f') ⊤ (volume.restrict (G : Set (Vec d))) := by
    refine (hf.add (huinf.const_smul (1 - lam))).ae_eq ?_
    filter_upwards [Lp.coeFn_add f ((1 - lam) • u), Lp.coeFn_smul (1 - lam) u] with x h1 h2
    rw [h1, Pi.add_apply, Pi.add_apply, h2]
  have hu' : HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u ((1 : ℝ) • u - f') :=
    lrlinf_shift hu
  -- local representatives on the grid cubes, then gluing
  refine lrhold_glue (ι := {c : ℤ × (Fin d → ℤ) //
      closure (openCube (fun i ↦ (3 : ℝ) ^ (c.1 - 2) * (c.2 i : ℝ)) ((3 : ℝ) ^ c.1)) ⊆
        (G : Set (Vec d))})
    (U := fun c ↦ openCube (fun i ↦ (3 : ℝ) ^ (c.1.1 - 2) * (c.1.2 i : ℝ)) ((3 : ℝ) ^ (c.1.1 - 1)))
    (fun c ↦ isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo) (fun x hx ↦ ?_) hα0 hα1
    (fun ⟨⟨m, n⟩, hQ⟩ ↦ ?_)
  · obtain ⟨m, n, hQ, hxQ⟩ := lrhold_grid_cube G.isOpen hx
    exact mem_iUnion.2 ⟨⟨(m, n), hQ⟩, hxQ⟩
  · set y : Vec d := fun i ↦ (3 : ℝ) ^ (m - 2) * (n i : ℝ)
    set Q' := openCube y ((3 : ℝ) ^ (m - 1))
    have hQ'G : Q' ⊆ (G : Set (Vec d)) := by
      refine (Set.pi_mono fun i _ ↦ ?_).trans (subset_closure.trans hQ)
      have : (3 : ℝ) ^ (m - 1) ≤ 3 ^ m := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    obtain ⟨-, K, -, hK, H⟩ := hω hωA (hBAcc hωB) m n
    obtain ⟨v, hv, hw⟩ := H G hG f' u hf' hu' hQ
    choose w hwv hwH using hw
    have hK' : 0 ≤ K * (eLpNorm (⇑f') ⊤ (volume.restrict (G : Set (Vec d)))).toReal :=
      mul_nonneg hK ENNReal.toReal_nonneg
    have hwu : Tendsto (fun k ↦ eLpNorm (w k - ⇑u) 2 (volume.restrict Q')) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
        (fun _ ↦ zero_le) fun k ↦ ?_
      exact (eLpNorm_congr_ae ((hwv k).sub (ae_eq_refl _))).trans_le
        (eLpNorm_mono_measure _ (Measure.restrict_mono hQ'G le_rfl))
    obtain ⟨g, hgu, hg⟩ := lrlim_holder (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
      hα0 hK' hwH hwu
    exact ⟨g, hgu, _, hK', hg⟩

end LagrangianIntermittency.InviscidRes
