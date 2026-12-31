module

public import IntermittentField.Inviscid.Bridge.Diffusivity
import SpontaneousStochasticity.ABKHomogenization.Covariance

/-! Running and zero-viscosity diffusivity ratios under dilation in §7.1. -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open Filter SpontaneousStochasticity
open scoped Topology

namespace IntermittentField

/-- The positive viscosity at the rescaled length in (e.inv.scaling). -/
@[expose] noncomputable def ivscale_viscosity (γ : ℝ) (k : ℤ)
    (ν : {v : ℝ // 0 < v}) : {v : ℝ // 0 < v} :=
  ⟨(3 : ℝ) ^ (-γ * (k : ℝ)) * ν.1, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ν.2⟩

/-- The scale law `σ̄ₗ(ν) = 3^{γ l} σ̄₀(3^{-γ l} ν)` of (e.inv.shom) (SS Lemma 3.9), at positive viscosity. -/
theorem ivscale_sigmaBar_zero {d : ℕ} {γ cstar : ℝ} (M : ABKModel d)
    (hP : ShellLaw d γ cstar M.P) (l : ℤ) (v : {v : ℝ // 0 < v}) :
    let v' := ivscale_viscosity γ l v
    sigmaBar { M with nu := v.1, nu_pos := v.2 } l =
      (3 : ℝ) ^ (γ * (l : ℝ)) * sigmaBar { M with nu := v'.1, nu_pos := v'.2 } 0 :=
  ABKHomogenization.effectiveDiffusivity_scaling M.P hP l v

private theorem ivscale_factor (γ : ℝ) (m k : ℤ) :
    (3 : ℝ) ^ (-γ * ((m + k : ℤ) : ℝ)) =
      (3 : ℝ) ^ (-γ * (m : ℝ)) * (3 : ℝ) ^ (-γ * (k : ℝ)) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), Int.cast_add, mul_add]

private theorem ivscale_div_factor (γ : ℝ) (k : ℤ) (ν s : ℝ) :
    ν / ((3 : ℝ) ^ (γ * (k : ℝ)) * s) =
      ((3 : ℝ) ^ (-γ * (k : ℝ)) * ν) / s := by
  rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_mul_eq_div_div,
    div_eq_inv_mul ν]

/-- The molecular fraction at positive viscosity is invariant under the change of scale
in (e.inv.shom). -/
theorem ivscale_molecularRatio {d : ℕ} {γ cstar : ℝ} (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m k : ℤ) (ν : {v : ℝ // 0 < v}) :
    let ν' := ivscale_viscosity γ k ν
    ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } (m + k) =
      ν'.1 / sigmaBar { M with nu := ν'.1, nu_pos := ν'.2 } m := by
  intro ν'
  let hP := ivbridge_shellLaw M hM hc
  have he : ivscale_viscosity γ (m + k) ν = ivscale_viscosity γ m ν' := by
    apply Subtype.ext
    dsimp only [ν', ivscale_viscosity]
    rw [ivscale_factor, mul_assoc]
  rw [ivscale_sigmaBar_zero M hP (m + k) ν, ivscale_sigmaBar_zero M hP m ν',
    he, ivscale_div_factor, ivscale_div_factor]
  dsimp only [ν', ivscale_viscosity]
  rw [ivscale_factor, mul_assoc]

/-- The ratio to the inviscid diffusivity is invariant under (e.inv.scaling).
The inviscid diffusivity is supplied by its positive-viscosity limit, as in Theorem 3.1. -/
theorem ivscale_eta {d : ℕ} {γ cstar : ℝ} (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (s₀ : ℤ → ℝ)
    (hs₀ : ∀ l, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } l) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ l)))
    (m k : ℤ) (ν : {v : ℝ // 0 < v}) :
    ν.1 / s₀ (m + k) = (ivscale_viscosity γ k ν).1 / s₀ m := by
  let V := {v : ℝ // 0 < v}
  let F : Filter V := comap Subtype.val (𝓝[>] (0 : ℝ))
  have : F.NeBot := by
    refine comap_neBot fun t ht ↦ ?_
    obtain ⟨x, hx⟩ := (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem
      (inter_mem ht self_mem_nhdsWithin)
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  let hP := ivbridge_shellLaw M hM hc
  have hs (l : ℤ) : s₀ l = (3 : ℝ) ^ (γ * (l : ℝ)) * s₀ 0 := by
    have htl : Tendsto (ivscale_viscosity γ l) F F := by
      apply tendsto_comap_iff.mpr
      have hv : Tendsto (Subtype.val : V → ℝ) F (𝓝[>] 0) := tendsto_comap
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun v ↦
        (ivscale_viscosity γ l v).2⟩
      change Tendsto (fun v : V ↦ (3 : ℝ) ^ (-γ * (l : ℝ)) * v.1) F (𝓝 0)
      simpa only [mul_zero] using
        (hv.mono_right nhdsWithin_le_nhds).const_mul ((3 : ℝ) ^ (-γ * (l : ℝ)))
    have hh := ((hs₀ 0).comp htl).const_mul ((3 : ℝ) ^ (γ * (l : ℝ)))
    exact tendsto_nhds_unique (hs₀ l)
      (hh.congr fun v ↦ (ivscale_sigmaBar_zero M hP l v).symm)
  rw [hs (m + k), hs m, ivscale_div_factor, ivscale_div_factor]
  dsimp only [ivscale_viscosity]
  rw [ivscale_factor, mul_assoc]
end IntermittentField
