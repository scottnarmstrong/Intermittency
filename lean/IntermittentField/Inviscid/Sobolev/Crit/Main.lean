module

public import IntermittentField.Inviscid.Sobolev.Crit.Zero
public import IntermittentField.Inviscid.Sobolev.Crit.Event
import IntermittentField.Inviscid.Sobolev.Crit.Dilate
import IntermittentField.Inviscid.Limit.Scale

/-!
# The critical exponent for every `m`

`sections/07-inviscid.tex:244-246`: the assertion at `m = 0` extends to every `m` on the event
`⋂_k T_k^{-1} Ω₂` by (e.A.scaling).
-/

public section

open MeasureTheory Homogenization Filter Topology Set TopologicalSpace
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **Not `H^{1-γ/2}_loc` at every `m`**, given the vanishing of the energy flux at `m = 0`
(`hE`, the hypothesis of `ivsob_const_of_energy_zero`): on the dilated environments,
`u⁰_m[ξ] ∉ H^{1-γ/2}_loc(V)` for connected open `V ⊆ □_m` on which it is not constant. -/
theorem ivsob_not_memLocal (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    (σ₀ : {v : ℝ // 0 < v}) (hσ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) (comap Subtype.val (𝓝[>] 0)) (𝓝 σ₀.1))
    (hE : ∀ ω' ∈ ivbalEvent M σ₀, ∀ ξ : Vec d, (∃! u, IsInviscidLimit 0 ξ ω' u) →
      ∀ V : Opens (Vec d), (V : Set (Vec d)) ⊆ cube 0 0 →
      SpontaneousStochasticity.MemLocalSobolev (1 - M.gamma / 2) V (inviscidSolution 0 ξ ω') →
      ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ V →
        ivbalI M.gamma σ₀ ω' ξ χ = 0)
    {ω : ℤ → ShellField d} (m : ℤ) (hω : SpontaneousStochasticity.Shell.dilate M.gamma m ω ∈ ivbalEvent M σ₀)
    (hu : ∀ ξ : Vec d, ∃! u, IsInviscidLimit 0 ξ (SpontaneousStochasticity.Shell.dilate M.gamma m ω) u)
    (hsc : ∀ ξ : Vec d, ∀ y ∈ closure (cube (0 : Vec d) 0),
      ((3 : ℝ) ^ m)⁻¹ * inviscidSolution (0 + m) ξ ω ((3 : ℝ) ^ m • y) =
        inviscidSolution 0 ξ (SpontaneousStochasticity.Shell.dilate M.gamma m ω) y)
    (ξ : Vec d) (V : Opens (Vec d)) (hVD : (V : Set (Vec d)) ⊆ cube 0 m)
    (hVc : IsConnected (V : Set (Vec d)))
    (hnc : ¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) :
    ¬ SpontaneousStochasticity.MemLocalSobolev (1 - M.gamma / 2) V (inviscidSolution m ξ ω) := by
  intro hmem
  set c : ℝ := (3 : ℝ) ^ m with hc
  have hc0 : 0 < c := zpow_pos (by norm_num) m
  set ω' := SpontaneousStochasticity.Shell.dilate M.gamma m ω
  let V' : Opens (Vec d) := ⟨c⁻¹ • (V : Set (Vec d)), V.isOpen.smul₀ (inv_ne_zero hc0.ne')⟩
  have hc' : (3 : ℝ) ^ (-m) = c⁻¹ := zpow_neg _ _
  have hV'D : (V' : Set (Vec d)) ⊆ cube 0 0 := by
    rw [← ivlim_cube_smul m, hc']
    exact smul_set_mono hVD
  have hVu : ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = c * inviscidSolution 0 ξ ω' (c⁻¹ • x) := by
    intro x hx
    have hy : c⁻¹ • x ∈ closure (cube (0 : Vec d) 0) := by
      refine subset_closure ?_
      rw [← ivlim_cube_smul m, hc']
      exact smul_mem_smul_set (hVD hx)
    have := hsc ξ _ hy
    rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul, zero_add] at this
    rw [← this, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  have hmem' := ivsob_memLocal_dilate hc0 (V := V) (V' := V') rfl hVu hmem
  have hVc' : IsConnected (V' : Set (Vec d)) := hVc.image _ (continuous_const_smul c⁻¹).continuousOn
  obtain ⟨a, ha⟩ := ivsob_const_of_energy_zero M hγ σ₀ hσ hω (hu ξ) V'.isOpen hV'D hVc'
    fun χ hχ hc hs _ ↦ hE ω' hω ξ (hu ξ) V' hV'D hmem' χ hχ hc hs
  refine hnc ⟨c * a, fun x hx ↦ ?_⟩
  rw [hVu x hx, ha _ (smul_mem_smul_set hx)]

end IntermittentField
