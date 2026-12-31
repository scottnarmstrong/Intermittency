module

public import MatrixChaos.Common.Euler.Defs.Driver
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The time-reversed driver

`sections/06-pf-brownian.tex:71`: for a Step-1 driver `B` on `[0, Λ]`, `B̌(s) := B(Λ) - B(Λ - s)` is again a
Step-1 driver, with the covariance density `Sig(Λ - ·)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The time-reversed driver `B̌(s) = B(Λ) - B(Λ - s)` (truncated subtraction; used on `s ≤ Λ`). -/
@[expose] def backRev (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ s : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  B Λ ω - B (Λ - s) ω

/-- The reversed driver of a Step-1 driver is a Step-1 driver, with the density `Sig(Λ - ·)`. -/
theorem IsEulerDriver.reverse (h : IsEulerDriver P Λ C₀ B Sig) :
    IsEulerDriver P Λ C₀ (backRev B Λ) (fun ρ => Sig (Λ - ρ)) where
  measurable s := by
    have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
    exact (h.measurable Λ).sub (h.measurable _)
  continuousOn ω := by
    refine continuousOn_const.sub ((h.continuousOn ω).comp (by fun_prop) fun s _ => ?_)
    exact Set.mem_Iic.2 tsub_le_self
  zero := .of_forall fun ω => by simp [backRev]
  gaussian := by
    have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun τ : Set.Iic Λ => B τ) P := h.gaussian
    classical
    have hr : IsGaussianProcess (E := Fin d → Fin d → ℝ)
        (fun τ : Set.Iic Λ => backRev B Λ τ) P := by
      refine hg.of_isGaussianProcess fun s => ?_
      let c : Set.Iic Λ := ⟨Λ, le_rfl⟩
      let e : Set.Iic Λ := ⟨Λ - s, Set.mem_Iic.2 tsub_le_self⟩
      exact ⟨{c, e}, ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ({c, e} : Finset (Set.Iic Λ)) => Fin d → Fin d → ℝ) ⟨c, by simp⟩ -
        ContinuousLinearMap.proj ⟨e, by simp⟩, fun ω => rfl⟩
    exact hr
  indepIncrements n t ht := by
    let u : Fin (n + 1) → Set.Iic Λ := fun j => ⟨Λ - (t (Fin.rev j) : ℝ≥0), Set.mem_Iic.2 tsub_le_self⟩
    have hu : Monotone u := fun a b hab =>
      Subtype.mk_le_mk.2 (tsub_le_tsub_left (Subtype.coe_le_coe.2 (ht (Fin.rev_le_rev.2 hab))) Λ)
    have h' := (h.indepIncrements n u hu).precomp (g := Fin.rev) Fin.rev_injective
    convert h' using 3 with i
    funext ω
    simp only [backRev, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, u, sub_sub_sub_cancel_left]
  centred τ _ k l := by
    have := h.integral_increment (a := Λ - τ) (b := Λ) tsub_le_self le_rfl k l
    simpa only [backRev] using this
  sig_measurable k l k' l' := (h.sig_measurable k l k' l').comp (measurable_const.sub measurable_id)
  sig_bound ρ hρ k l k' l' :=
    h.sig_bound (Λ - ρ) ⟨sub_nonneg.2 hρ.2, by simpa using hρ.1⟩ k l k' l'
  cov τ hτ k l k' l' := by
    have := h.integral_increment_mul (a := Λ - τ) (b := Λ) tsub_le_self le_rfl k l k' l'
    simp only [backRev]
    rw [this, NNReal.coe_sub hτ, intervalIntegral.integral_comp_sub_left
      (fun ρ => Sig ρ k l k' l') (Λ : ℝ), sub_zero]

end MatrixChaos
