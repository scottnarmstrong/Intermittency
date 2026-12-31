module

public import SpontaneousStochasticity.Interfaces.Current
public import SpontaneousStochasticity.Interfaces.Twoform
import SpontaneousStochasticity.Current.Variational
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! # Bounded form masses for weakly convergent trials -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization Interfaces.Twoform MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Weak convergence against all loads yields a uniform norm bound. -/
theorem current_weak_norm_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : ℕ → H) (v : H)
    (hu : ∀ F, Tendsto (fun n => inner ℝ F (u n)) atTop (𝓝 (inner ℝ F v))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
  let L (n : ℕ) := innerSL ℝ (u n)
  have hpoint (f : H) : BddAbove (Set.range fun n => ‖L n f‖) := by
    have h : Tendsto (fun n => ‖L n f‖) atTop (𝓝 ‖inner ℝ f v‖) := by
      exact ((hu f).norm).congr fun n => congrArg norm (real_inner_comm (u n) f)
    exact h.bddAbove_range
  obtain ⟨B, hB⟩ := banach_steinhaus (g := L) (fun f => by
    obtain ⟨C, hC⟩ := hpoint f
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩)
  refine ⟨max B 0, le_max_right .., fun n => ?_⟩
  have hn := hB n
  change ‖innerSL ℝ (u n)‖ ≤ B at hn
  simpa only [innerSL_apply_norm] using hn.trans (le_max_left ..)

/-- A weakly convergent trial sequence with bounded energy has bounded
squared mass plus energy, using the given currents. -/
theorem current_bounded_trial_mass_energy {d : ℕ} {gamma : ℝ} {Q : Opens (Vec d)}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (lam : ℝ) (hlam : 0 < lam)
    {u w : ScalarL2 (Q : Set (Vec d))} {nu : ℕ → {r : ℝ // 0 < r}} {trial : ℕ → DirichletTrial Q}
    (h : IsBoundedEnergyTrialSequence hg j u w nu trial) :
    let Xseq := fun n => (WithLp.toLp 2 ((trial n).1.toH1Function.toScalarL2,
        lam⁻¹ • (trial n).2.1.2) : LoadPair (Q : Set (Vec d)))
    (⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) +
      currentEnergy hg j (nu n) (trial n).1.toH1Function (trial n).2) < ⊤ := by
  intro Xseq
  obtain ⟨B, hB, hbound⟩ := current_weak_norm_bounded Xseq
    (WithLp.toLp 2 (u, lam⁻¹ • w)) (current_weak_loadPair lam trial u w h.2.2)
  let e n := currentEnergy hg j (nu n) (trial n).1.toH1Function (trial n).2
  have hsum : (⨆ n, ENNReal.ofReal (lam * ‖Xseq n‖ ^ 2) + e n) ≤
      ENNReal.ofReal (lam * B ^ 2) + ⨆ n, e n := by
    refine iSup_le fun n => add_le_add ?_ (le_iSup e n)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hbound n)) hlam.le)
  exact hsum.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, h.2.1.ne⟩))

end SpontaneousStochasticity.Current
