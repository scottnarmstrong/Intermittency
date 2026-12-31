module

public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Invariance.Path.Lindeberg
public import AnomalousScaling.Model.Core.Rotation
import LagrangianIntermittency.Invariance.Path.Restart
import LagrangianIntermittency.Process.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import SpontaneousStochasticity.Brown.StoppingGeometry
import SpontaneousStochasticity.Tight.DiscountedExit

/-! # One step of the Lindeberg replacement for the diffusion

`sections/10-clt.tex:108-110`. With `Δ_i = a (X_{ih+h} − X_{ih})`, replacing `Δ_k` by an independent
variable of law `μ` costs `η + 3θ`, where `η + θ` bounds the error of one increment from any
starting point of `U` and `θ` bounds the probability of leaving `U` before `kh` (Markov property at
the time `kh`). -/

public section

open MeasureTheory Homogenization MarkovProcess SpontaneousStochasticity AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Invariance

variable {d N : ℕ}

/-- **One step of the replacement** (`|a_{k+1} − a_k| ≤ η + 3θ`). -/
theorem llclt3_step (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (ν : {v : ℝ // 0 < v})
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {U : Set (Vec d)} (hU : IsOpen U)
    (x : Vec d) (a : ℝ) (h : ℝ≥0) {G : (Fin N → Vec d) → ℝ} (hG : Measurable G)
    (hG1 : ∀ v, |G v| ≤ 1)
    (hGL : ∀ v j u u', |G (Function.update v j u) - G (Function.update v j u')| ≤
      Book.Ch02.vecNorm (u - u'))
    (μ : Measure (Vec d)) [IsProbabilityMeasure μ] {k : ℕ} (hk : k < N) {η θ : ℝ} (hθ : 0 ≤ θ)
    (hηθ : 0 ≤ η + θ)
    (hout : (cutoffDiffusion hd hγ ν m ω x).toMeasure
      {w | ContinuousPath.exitTime U w ≤ (((k : ℝ≥0) * h : ℝ≥0) : ℝ≥0∞)} ≤ ENNReal.ofReal θ)
    (hone : ∀ y ∈ U, ∀ ψ : Vec d → ℝ, Measurable ψ → (∀ z, |ψ z| ≤ 1) →
      (∀ z z', |ψ z - ψ z'| ≤ Book.Ch02.vecNorm (z - z')) →
      |(∫ u, ψ (a • (u h - y)) ∂(cutoffDiffusion hd hγ ν m ω y).toMeasure) - ∫ z, ψ z ∂μ| ≤
        η + θ) :
    |∫ w, (llclt3_avg μ G (k + 1)
            (fun i : Fin N ↦ a • (w ((i : ℕ) * h + h) - w ((i : ℕ) * h))) -
          llclt3_avg μ G k (fun i : Fin N ↦ a • (w ((i : ℕ) * h + h) - w ((i : ℕ) * h))))
        ∂(cutoffDiffusion hd hγ ν m ω x).toMeasure| ≤ η + 3 * θ := by
  have := (cutoffDiffusion hd hγ ν m ω x).2
  set P : Vec d → Measure (ContinuousPath (Vec d)) := fun y ↦
    (cutoffDiffusion hd hγ ν m ω y).toMeasure with hP
  change |∫ w, _ ∂(P x)| ≤ _
  have hPx : IsProbabilityMeasure (P x) := (cutoffDiffusion hd hγ ν m ω x).2
  set D : ContinuousPath (Vec d) → Fin N → Vec d :=
    fun w i ↦ a • (w ((i : ℕ) * h + h) - w ((i : ℕ) * h)) with hD
  have hDm : Measurable D := measurable_pi_iff.2 fun i ↦
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_smul a
  change |∫ w, (llclt3_avg μ G (k + 1) (D w) - llclt3_avg μ G k (D w)) ∂(P x)| ≤ _
  set t : ℝ≥0 := (k : ℝ≥0) * h with ht
  set g : ℕ → (Fin N → Vec d) → ℝ := llclt3_avg μ G with hg
  have hgm (l : ℕ) : Measurable (g l) := llclt3_measurable_avg hG l
  have hg1 (l : ℕ) (v : Fin N → Vec d) : |g l v| ≤ 1 := llclt3_abs_avg_le hG1 l v
  have hg2 (l l' : ℕ) (v v' : Fin N → Vec d) : ‖g l v - g l' v'‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hg1 _ _) (hg1 _ _)).trans_eq (by norm_num))
  set F : ContinuousPath (Vec d) → ℝ := fun w ↦ g (k + 1) (D w) - g k (D w) with hF
  have hFi : Integrable F (P x) :=
    .of_bound (((hgm _).comp hDm).sub ((hgm _).comp hDm)).aestronglyMeasurable 2
      (ae_of_all _ fun w ↦ hg2 _ _ _ _)
  set S : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime U w} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    (ContinuousPath.measurable_exitTime U hU)
  have houtF : |∫ w in Sᶜ, F w ∂(P x)| ≤ 2 * θ := by
    have hSc : (P x).real Sᶜ ≤ θ := by
      refine ENNReal.toReal_le_of_le_ofReal hθ (le_trans (measure_mono fun w hw ↦ ?_) hout)
      exact not_lt.1 (show ¬((t : ℝ≥0∞) < ContinuousPath.exitTime U w) from hw)
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 2) (measure_lt_top _ _)
      fun w _ ↦ hg2 _ _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left hSc zero_le_two
  have hin : |∫ w in S, F w ∂(P x)| ≤ η + θ := by
    set V : ContinuousPath (Vec d) → Fin N → Vec d :=
      fun w i ↦ if (i : ℕ) < k then D w i else 0 with hV
    have hVm : Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t] V := by
      refine @Measurable.of_eval _ _ _
        (ContinuousPath.canonicalFiltration (alpha := Vec d) t) _ _ fun i ↦ ?_
      by_cases hi : (i : ℕ) < k
      · simp only [hV, hi, ite_true]
        have hc (s : ℝ≥0) (hs : s ≤ t) :
            Measurable[ContinuousPath.canonicalFiltration (alpha := Vec d) t]
              fun w : ContinuousPath (Vec d) ↦ w s :=
          (ContinuousPath.measurable_coordinateProcess_canonicalFiltration s).mono
            (ContinuousPath.canonicalFiltration.mono hs) le_rfl
        have h1 : (i : ℝ≥0) * h + h ≤ t := by
          rw [← add_one_mul, ← Nat.cast_one, ← Nat.cast_add]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.succ_le_of_lt hi)) zero_le
        exact ((hc _ h1).sub (hc _ (le_self_add.trans h1))).const_smul a
      · simp only [hV, hi, ite_false]
        exact measurable_const
    set H : (Fin N → Vec d) × ContinuousPath (Vec d) → ℝ := fun p ↦
      g (k + 1) (Function.update p.1 ⟨k, hk⟩ (a • (p.2 h - p.2 0))) - g k p.1 with hH
    have hHm : Measurable H := by
      refine ((hgm _).comp ?_).sub ((hgm _).comp measurable_fst)
      refine measurable_pi_iff.2 fun i ↦ ?_
      rcases eq_or_ne i ⟨k, hk⟩ with rfl | hi
      · simp only [Function.update_self]
        exact (((ContinuousMap.measurable_eval h).sub (ContinuousMap.measurable_eval 0)).comp
          measurable_snd).const_smul a
      · simp only [Function.update_of_ne hi]
        exact (measurable_pi_apply i).comp measurable_fst
    have hgV (w : ContinuousPath (Vec d)) : g k (V w) = g k (D w) :=
      llclt3_avg_congr fun i hi ↦ by simp [hV, hi]
    have hHF (w : ContinuousPath (Vec d)) : H (V w, ContinuousPath.shift t w) = F w := by
      have e1 : ContinuousPath.shift t w h - ContinuousPath.shift t w 0 = w (t + h) - w t := by
        change w (t + h) - w (t + 0) = _
        rw [add_zero]
      simp only [hH, hF, e1, hgV]
      refine congrArg (· - g k (D w)) (llclt3_avg_congr fun i hi ↦ ?_)
      rcases eq_or_ne i ⟨k, hk⟩ with rfl | hik
      · simp [hD, ht]
      · have hik' : (i : ℕ) < k := by
          have : (i : ℕ) ≠ k := fun e ↦ hik (Fin.ext e)
          omega
        simp [Function.update_of_ne hik, hV, hik']
    have key := llclt3_restart_le hd hγ ν m ω hU x t hVm hHm (C := 2)
      (fun p ↦ hg2 _ _ _ _) (B := η + θ) hηθ fun w hw ↦ ?_
    · simp only [hHF] at key
      exact key
    -- the one-step comparison from the point `X_t`
    set y : Vec d := w t with hy
    have hyU : y ∈ U := ContinuousPath.mem_of_lt_exitTime _ w t hw
    set ψ : Vec d → ℝ := fun z ↦ g (k + 1) (Function.update (V w) ⟨k, hk⟩ z) with hψ
    have hψ1 (z : Vec d) : |ψ z| ≤ 1 := hg1 _ _
    have hψL (z z' : Vec d) : |ψ z - ψ z'| ≤ Book.Ch02.vecNorm (z - z') :=
      llclt3_avg_lipschitz (ρ := fun u u' ↦ Book.Ch02.vecNorm (u - u')) hG hG1 hGL (V w)
        (j := ⟨k, hk⟩) (Nat.lt_succ_self k) z z'
    have hψm : Measurable ψ := (hgm _).comp (measurable_update (V w))
    have hgk : g k (V w) = ∫ z, ψ z ∂μ := llclt3_avg_step hG hG1 hk (V w)
    have hPy : IsProbabilityMeasure (P y) := (cutoffDiffusion hd hγ ν m ω y).2
    have hui : Integrable (fun u ↦ ψ (a • (u h - y))) (P y) :=
      .of_bound (hψm.comp (((ContinuousMap.measurable_eval h).sub_const y).const_smul
        a)).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ hψ1 _)
    have e1 : (fun u ↦ H (V w, u)) =ᵐ[P y] fun u ↦ ψ (a • (u h - y)) - g k (V w) := by
      filter_upwards [Process.ljmartA_ae_start hd hγ ν m hω y] with u hu
      simp only [hH, hψ, hu]
    change |∫ u, H (V w, u) ∂(P y)| ≤ η + θ
    rw [integral_congr_ae e1, integral_sub hui (integrable_const _), integral_const,
      probReal_univ, one_smul, hgk]
    exact hone y hyU ψ hψm hψ1 hψL
  rw [← integral_add_compl hSm hFi]
  exact (abs_add_le _ _).trans ((add_le_add hin houtF).trans_eq (by ring))

end LagrangianIntermittency.Invariance
