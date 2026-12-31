module

public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Fresh.Shell.Stationary
public import IntermittentField.Second.Spectrum.Cov
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import AnomalousScaling.FirstOrder.Decoupling.Upper
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Second.Spectrum.Basic
import IntermittentField.Second.Spectrum.Fourier
import QuenchedIntermittency.Ext.UpdB.Covariance.BallAverage
import QuenchedIntermittency.Ext.UpdB.Covariance.Shell
import QuenchedIntermittency.Ext.UpdB.Covariance.Tensor

/-!
# The integrated covariance of one shell

Step D1 of the proof of Theorem 3.23(b) (`sections/13-bshells.tex:167-174`, (e.bsD.iso)). The tensor
`∫ E[𝐣₀(z)_{ab} 𝐣₀(0)_{lc}] dz` is `O(d)`-invariant and antisymmetric in each pair of indices, so it
is `t (δ_{al}δ_{bc} - δ_{ac}δ_{bl})`, and `σ₀² = 2t`; the ball averages give its sign and the limit.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

section Tensor

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}

private theorem integrable_sospecK (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (hs : PointRangeDependence M) (a b l c : Fin d) : Integrable (sospecK μ₀ a b l c) :=
  (sospec_K_continuous hlaw a b l c).integrable_of_hasCompactSupport
    (sospec_K_compactSupport hlaw hs a b l c)

/-- The integrated covariance tensor is isotropic. -/
private theorem exists_covTensor_eq (hd : 2 ≤ d) (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (hs : PointRangeDependence M) (hR : IsRotationInvariant M) :
    ∃ t : ℝ, ∀ a b l c : Fin d, ∫ z, sospecK μ₀ a b l c z =
      t * ((if a = l then 1 else 0) * (if b = c then 1 else 0) -
        (if a = c then 1 else 0) * (if b = l then 1 else 0)) := by
  have h0 (a b l c : Fin d) : sospecKhat μ₀ a b l c 0 = ∫ z, sospecK μ₀ a b l c z := by
    simp [sospecKhat]
  have hl (a b l c : Fin d) := sospec_Khat_skew_left μ₀ a b l c 0
  have hpq : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨_, fun a b l c ↦ (h0 a b l c).symm.trans (Covariance.skewIsoTensor_eq
    (T := fun a b l c ↦ sospecKhat μ₀ a b l c 0) (fun R hRo a b l c ↦ ?_) hl
    (fun a b l c ↦ ?_) hpq a b l c)⟩
  · have := sospec_Khat_rot hlaw hs hR hRo a b l c 0
    rw [Matrix.mulVec_zero] at this
    exact this.symm
  · rw [← sospec_Khat_swap hlaw hR a b c l, hl, sospec_Khat_swap hlaw hR a b l c]

private theorem integral_trace_shell (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (z : Vec d) :
    Integrable (fun j : ShellField d ↦ Matrix.trace ((j.val.1 z).transpose * j.val.1 0)) μ₀ ∧
      ∫ j : ShellField d, Matrix.trace ((j.val.1 z).transpose * j.val.1 0) ∂μ₀ =
        ∑ a, ∑ b, sospecK μ₀ a b a b z := by
  have hi (a b : Fin d) := sospec_integrable_mul hlaw z 0 a b a b
  have h : (fun j : ShellField d ↦ Matrix.trace ((j.val.1 z).transpose * j.val.1 0)) =
      fun j ↦ ∑ a, ∑ b, j z a b * j 0 a b :=
    funext fun j ↦ FirstOrder.dec_matInner_eq (j z) (j 0)
  rw [h]
  refine ⟨integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hi a b

private theorem integral_matInner_shell (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (A B : Mat d) (z : Vec d) :
    Integrable (fun j : ShellField d ↦ matInner A (j.val.1 z) * matInner B (j.val.1 0)) μ₀ ∧
      ∫ j : ShellField d, matInner A (j.val.1 z) * matInner B (j.val.1 0) ∂μ₀ =
        ∑ a, ∑ b, ∑ l, ∑ c, A a b * B l c * sospecK μ₀ a b l c z := by
  have hi (a b l c : Fin d) :=
    (sospec_integrable_mul hlaw z 0 a b l c).const_mul (A a b * B l c)
  have h : (fun j : ShellField d ↦ matInner A (j.val.1 z) * matInner B (j.val.1 0)) =
      fun j ↦ ∑ a, ∑ b, ∑ l, ∑ c, A a b * B l c * (j z a b * j 0 l c) := by
    funext j
    rw [FirstOrder.dec_matInner_eq, FirstOrder.dec_matInner_eq]
    simp only [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun c _ ↦ mul_mul_mul_comm (A a b) (j z a b) (B l c) (j 0 l c)
  rw [h]
  refine ⟨integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun c _ ↦ hi a b l c, ?_⟩
  rw [sospec_integral_sum4 hi]
  simp only [integral_const_mul, sospecK]

/-- The contraction of the isotropic tensor with an antisymmetric matrix. -/
private theorem sum_isotropic (t : ℝ) (A : Mat d) {B : Mat d} (hB : B.transpose = -B) :
    ∑ a, ∑ b, ∑ l, ∑ c, A a b * B l c *
        (t * ((if a = l then 1 else 0) * (if b = c then 1 else 0) -
          (if a = c then 1 else 0) * (if b = l then 1 else 0))) = 2 * t * matInner A B := by
  rw [FirstOrder.dec_matInner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hBab : B b a = -B a b := congrFun (congrFun hB a) b
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hBab]
  ring

private theorem sum_isotropic_diag (t : ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, t * ((if a = a then 1 else 0) * (if b = b then 1 else 0) -
        (if a = b then 1 else 0) * (if b = a then 1 else 0)) = t * ((d : ℝ) * ((d : ℝ) - 1)) := by
  simp [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The normalized second moment of the ball integrals tends to the integrated trace. -/
private theorem tendsto_ball_matInner (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (hs : PointRangeDependence M) :
    (∀ R : ℝ, Integrable (fun j : ShellField d ↦
      matInner (Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b)
        (Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b)) μ₀) ∧
    Tendsto (fun R : ℝ ↦ (volume (euclideanBall (0 : Vec d) R)).toReal⁻¹ *
      ∫ j : ShellField d,
        matInner (Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b)
          (Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b) ∂μ₀)
      atTop (𝓝 (∑ a, ∑ b, ∫ z, sospecK μ₀ a b a b z)) := by
  have hsum (R : ℝ) : (fun j : ShellField d ↦
      matInner (Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b)
        (Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b)) =
      fun j ↦ ∑ a, ∑ b, (∫ x in euclideanBall (0 : Vec d) R, j x a b) ^ 2 := by
    funext j
    rw [FirstOrder.dec_matInner_eq]
    simp only [sq]
    rfl
  have hi (R : ℝ) (a b : Fin d) := (Covariance.ballIntegral_sq hlaw a b R).1
  simp only [hsum]
  refine ⟨fun R ↦ integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi R a b, ?_⟩
  refine (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦
    Covariance.tendsto_ballAverage (integrable_sospecK hlaw hs a b a b)
      (sospec_K_continuous hlaw a b a b)).congr fun R ↦ ?_
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi R a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hi R a b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [(Covariance.ballIntegral_sq hlaw a b R).2]

/-- The integrated trace is bounded by a constant depending on `d` only. -/
private theorem exists_integral_trace_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, PointRangeDependence M →
      ∑ a, ∑ b, ∫ z, sospecK (M.P.toMeasure.map fun ω ↦ ω 0) a b a b z ≤ C := by
  obtain ⟨C, hC, hK⟩ := Covariance.exists_abs_sospecK_le d
  let S := Metric.closedBall (0 : Vec d) (Real.sqrt d)
  refine ⟨∑ _a : Fin d, ∑ _b : Fin d, C * volume.real S + 1, by positivity, fun M hs ↦ ?_⟩
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_)
    zero_le_one
  have hz (z : Vec d) (h : z ∉ S) :
      sospecK (M.P.toMeasure.map fun ω ↦ ω 0) a b a b z = 0 := by
    refine sospec_K_support rfl ?_ hs a b a b
    rw [mem_closedBall_zero_iff, not_le] at h
    exact h.le.trans (sospec_norm_le_vecNorm z)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top fun z _ ↦ hK M a b a b z)

end Tensor

/-- Step D1 of the proof of Theorem 3.23(b) (the integrated covariance, e.bsD.iso,
`13-bshells.tex:167–174`). There is `C(d)` such that for every law as in Definition 2.1, with
`C₀(z, 𝐣) = tr(𝐣(z)ᵗ𝐣(0))`: `C₀(z, ·)` is integrable for every `z`, `z ↦ E C₀(z, ·)` is integrable
on `ℝ^d` and vanishes for `|z| ≥ √d`; `0 ≤ σ₀² ≤ C(d)`; for antisymmetric `A, B` the covariance
`𝒬(A,B) = ∫ E[(A:𝐣₀(z))(B:𝐣₀(0))] dz` exists (with its certificates) and equals `σ₀² A:B` (`A:B`
AZ's `matInner`); the entries of `𝐣` are integrable on the Euclidean balls `B_R` and
`|∫_{B_R}𝐣₀|²_F` is integrable for the law; and `(2/(d(d−1)|B_R|)) E|∫_{B_R}𝐣₀|²_F → σ₀²` as
`R → ∞`. -/
theorem integratedCovariance_spec (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2), ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
    ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar)
        (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      let C₀ : Vec d → ShellField d → ℝ := fun z j ↦
        Matrix.trace ((j.val.1 z).transpose * j.val.1 0)
      (∀ z, Integrable (C₀ z) ρ.toMeasure) ∧
      Integrable (fun z ↦ ∫ j, C₀ z j ∂ρ.toMeasure) volume ∧
      (∀ z : Vec d, Real.sqrt d ≤ Book.Ch02.vecNorm z →
        (∫ j, C₀ z j ∂ρ.toMeasure) = 0) ∧
      0 ≤ integratedCovariance ρ hρ ∧ integratedCovariance ρ hρ ≤ Cd ∧
      (∀ A B : Mat d, A.transpose = -A → B.transpose = -B →
        let C : Vec d → ShellField d → ℝ := fun z j ↦
          matInner A (j.val.1 z) * matInner B (j.val.1 0)
        (∀ z, Integrable (C z) ρ.toMeasure) ∧
        Integrable (fun z ↦ ∫ j, C z j ∂ρ.toMeasure) volume ∧
        ∫ z, ∫ j, matInner A (j.val.1 z) * matInner B (j.val.1 0) ∂ρ.toMeasure =
          integratedCovariance ρ hρ * matInner A B) ∧
      (∀ R : ℝ, 0 < R →
        (∀ (j : ShellField d) (a b : Fin d),
          IntegrableOn (fun x ↦ j.val.1 x a b) (euclideanBall (0 : Vec d) R)) ∧
        Integrable (fun j ↦
          let I : Mat d := Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b
          matInner I I) ρ.toMeasure) ∧
      Tendsto (fun R : ℝ ↦ 2 / ((d : ℝ) * ((d : ℝ) - 1) * (volume (euclideanBall (0 : Vec d) R)).toReal) *
          ∫ j, (let I : Mat d := Matrix.of fun a b ↦ ∫ x in euclideanBall (0 : Vec d) R, j.val.1 x a b
            matInner I I) ∂ρ.toMeasure)
        atTop (𝓝 (integratedCovariance ρ hρ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_trace_le d
  refine ⟨C, hC, fun cstar hcstar γ _ _ M hM hRot ↦ ?_⟩
  intro ρ hρ C₀
  have hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = ρ.toMeasure := rfl
  have hs : PointRangeDependence M := hM.2.2
  obtain ⟨t, ht⟩ := exists_covTensor_eq hd hlaw hs hRot
  have hKi := integrable_sospecK hlaw hs
  have htr (z : Vec d) := integral_trace_shell hlaw z
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdd : 2 ≤ (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  have hsum : ∑ a, ∑ b, ∫ z, sospecK ρ.toMeasure a b a b z =
      t * ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [← sum_isotropic_diag t]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ht a b a b
  have hσ : integratedCovariance ρ hρ =
      2 / ((d : ℝ) * ((d : ℝ) - 1)) * ∑ a, ∑ b, ∫ z, sospecK ρ.toMeasure a b a b z := by
    unfold integratedCovariance
    simp only [fun z ↦ (htr z).2]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hKi a b a b]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hKi a b a b
  have hσt : integratedCovariance ρ hρ = 2 * t := by
    rw [hσ, hsum, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ (by linarith)]
  obtain ⟨hball, hlim⟩ := tendsto_ball_matInner hlaw hs
  have hnonneg : 0 ≤ ∑ a, ∑ b, ∫ z, sospecK ρ.toMeasure a b a b z :=
    ge_of_tendsto' hlim fun R ↦ mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun j ↦ gndesc_matInner_self_nonneg _)
  refine ⟨fun z ↦ (htr z).1, ?_, fun z hz ↦ ?_, ?_, ?_, fun A B _ hB ↦ ?_, fun R _ ↦
    ⟨fun j a b ↦ Covariance.integrableOn_entry_ball j a b R, hball R⟩, ?_⟩
  · refine (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      hKi a b a b).congr (.of_forall fun z ↦ (htr z).2.symm)
  · exact (htr z).2.trans (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      sospec_K_support hlaw hz hs a b a b)
  · rw [hσ]
    exact mul_nonneg (by positivity) hnonneg
  · rw [hσ]
    refine (mul_le_of_le_one_left hnonneg ?_).trans (hbound M hs)
    exact (div_le_one (by linarith)).2 hdd
  · have hm (z : Vec d) := integral_matInner_shell hlaw A B z
    have hi (a b l c : Fin d) := (hKi a b l c).const_mul (A a b * B l c)
    refine ⟨fun z ↦ (hm z).1, ?_, ?_⟩
    · refine (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun c _ ↦ hi a b l c).congr
          (.of_forall fun z ↦ (hm z).2.symm)
    · simp only [fun z ↦ (hm z).2]
      rw [sospec_integral_sum4 hi, hσt, ← sum_isotropic t A hB]
      simp only [integral_const_mul, ht]
  · rw [hσ]
    refine (hlim.const_mul (2 / ((d : ℝ) * ((d : ℝ) - 1)))).congr fun R ↦ ?_
    rw [← mul_assoc, ← div_eq_mul_inv, div_div]

end

end QuenchedIntermittency
