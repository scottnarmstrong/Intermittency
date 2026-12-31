module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence

/-! # Restart of the dyadic Euler limits

The limit over `[0, s + u]` is the product of the limit over `[0, u]` for the driver restarted at
`s` and of the limit over `[0, s]`: concatenate the dyadic partitions (`eulerProd_append`) and use
that the `L²` limit does not depend on the partitions.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Brownian

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {C₀ : ℝ}

omit [MeasurableSpace Ω] in
/-- Restarting at `0` does not change the Euler products. -/
theorem eulerProd_restart_zero (π : List ℝ≥0) :
    eulerProd (fun r ω => B (0 + r) ω - B 0 ω) π = eulerProd B π :=
  funext fun _ => eulerProd_congr _ fun _ _ => by simp only [zero_add, sub_sub_sub_cancel_right]

/-- `H_{s+u} = H'_u H_s` almost surely, where `H'` is driven by the increments after `s`. -/
theorem ae_eq_mul_of_dyadicLimit {s u : ℝ≥0} {L L' M : Ω → Matrix (Fin d) (Fin d) ℝ}
    {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
    (hB : IsEulerDriver P (s + u) C₀ (fun r ω => B (0 + r) ω - B 0 ω) Sig)
    (hL : TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop L)
    (hL' : TendstoInL2 P (fun n : ℕ =>
      eulerProd (fun r ω => B (s + r) ω - B s ω) (uniformPartition u (2 ^ n))) atTop L')
    (hM : TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition (s + u) (2 ^ n))) atTop M) :
    M =ᵐ[P] fun ω => L' ω * L ω := by
  have := hB.isProbabilityMeasure
  rcases eq_zero_or_pos s with rfl | hs
  · have h1 : L =ᵐ[P] fun _ => 1 := by
      refine hL.ae_eq ⟨fun i j => memLp_const _, fun i j => ?_⟩
      simp
    simp only [eulerProd_restart_zero (B := B)] at hL'
    rw [zero_add] at hM
    filter_upwards [h1, hM.ae_eq hL'] with ω hω hω'
    rw [hω, mul_one, hω']
  rcases eq_zero_or_pos u with rfl | hu
  · have h1 : L' =ᵐ[P] fun _ => 1 := by
      refine hL'.ae_eq ⟨fun i j => memLp_const _, fun i j => ?_⟩
      simp
    rw [add_zero] at hM
    filter_upwards [h1, hM.ae_eq hL] with ω hω hω'
    rw [hω, one_mul, hω']
  have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hs' (n : ℕ) : IsPartition s (uniformPartition s (2 ^ n)) :=
    isPartition_uniformPartition hs (by positivity)
  have hu' (n : ℕ) : IsPartition u (uniformPartition u (2 ^ n)) :=
    isPartition_uniformPartition hu (by positivity)
  obtain ⟨K, -, hK⟩ := hB.exists_limit
  simp only [eulerProd_restart_zero (B := B)] at hK
  have hsu : 0 < s + u := add_pos hs hu
  have hMK : M =ᵐ[P] K := hM.ae_eq <| hK atTop (fun n : ℕ => uniformPartition (s + u) (2 ^ n))
    (.of_forall fun n => isPartition_uniformPartition hsu (by positivity))
    (EulerL2.tendsto_mesh_uniformPartition hN _)
  let π (n : ℕ) : List ℝ≥0 :=
    uniformPartition s (2 ^ n) ++ (uniformPartition u (2 ^ n)).tail.map (s + ·)
  have hπ : TendstoInL2 P (fun n => eulerProd B (π n)) atTop K := by
    refine hK atTop π (.of_forall fun n => (hs' n).append (hu' n)) ?_
    have h := (EulerL2.tendsto_mesh_uniformPartition hN s).max
      (EulerL2.tendsto_mesh_uniformPartition hN u)
    rw [max_self] at h
    refine h.congr fun n => ?_
    rw [(hs' n).mesh_append (hu' n), NNReal.coe_max]
  obtain ⟨φ, hφ, h₁⟩ := hL.exists_seq_ae_tendsto
  obtain ⟨ψ, hψ, h₂⟩ := TendstoInL2.exists_seq_ae_tendsto
    (show TendstoInL2 P (fun n => eulerProd (fun r ω => B (s + r) ω - B s ω)
        (uniformPartition u (2 ^ φ n))) atTop L' from
      ⟨hL'.1, fun i j => (hL'.2 i j).comp hφ.tendsto_atTop⟩)
  obtain ⟨χ, hχ, h₃⟩ := TendstoInL2.exists_seq_ae_tendsto
    (show TendstoInL2 P (fun n => eulerProd B (π (φ (ψ n)))) atTop K from
      ⟨hπ.1, fun i j => (hπ.2 i j).comp (hφ.comp hψ).tendsto_atTop⟩)
  filter_upwards [hMK, h₁, h₂, h₃] with ω hω hω₁ hω₂ hω₃
  rw [hω]
  refine tendsto_nhds_unique hω₃ <| ((hω₂.comp hχ.tendsto_atTop).mul
    (hω₁.comp (hψ.comp hχ).tendsto_atTop)).congr fun n => ?_
  exact (eulerProd_append B (hs' _).2.1 (hu' _).1 ω).symm

end MatrixChaos.Brownian
