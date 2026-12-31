module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Size
public import ScalarMultifractal.Forced.Trunc.Main
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import ScalarMultifractal.Forced.LowerEvent.Numbers
import ScalarMultifractal.Forced.Resolvent.LoadSize

/-! # The load of a cell for the shells up to `K` (Proposition 13.6(c))

Source: `sections/14-forced.tex:19-26` and `249-253`. For the field with the shells up to `K` the
viscous resolvent solves on `V = x + □_L`, `L ≤ 0`, the equation of the cutoff field with a load of
size `Φ`, and `Ψ = σ̄_r Φ² ≤ C ‖f‖_∞² 3^L` for `r ≤ L` above a scale of molecular ratio at most one.
The constant `C` depends only on `d` and `c_*`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling LagrangianIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `σ̄_r Φ² ≤ K³ C² c² 3^L` for `Φ = K √γ 3^{(1-γ)L} C c`, `r ≤ L ≤ 0`. -/
private theorem load_energy_le {γ K C c σ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hK : 0 < K) {r L : ℤ}
    (hr : r ≤ L)
    (hL : L ≤ 0) (hσ : σ ≤ K * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (r : ℝ))) :
    σ * (K * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) * (C * c)) ^ 2 ≤
      K ^ 3 * C ^ 2 * c ^ 2 * (3 : ℝ) ^ (L : ℝ) := by
  have hg : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ.1
  have hg1 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [hγ.2])
  have hL' : (L : ℝ) ≤ 0 := Int.cast_nonpos.2 hL
  have h : (3 : ℝ) ^ (γ * (r : ℝ)) * ((3 : ℝ) ^ ((1 - γ) * (L : ℝ))) ^ 2 ≤ (3 : ℝ) ^ (L : ℝ) := by
    rw [← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left (Int.cast_le.2 hr : (r : ℝ) ≤ L) hγ.1.le
    have h₂ := mul_nonneg_of_nonpos_of_nonpos hL' (by linarith only [hγ.2] : γ - 1 ≤ 0)
    linarith only [h₁, h₂]
  calc _ ≤ K * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (r : ℝ)) *
        (K * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) * (C * c)) ^ 2 :=
        mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
    _ = K ^ 3 * C ^ 2 * c ^ 2 *
      (Real.sqrt γ * ((3 : ℝ) ^ (γ * (r : ℝ)) * ((3 : ℝ) ^ ((1 - γ) * (L : ℝ))) ^ 2)) := by
        field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h hg.le).trans ?_)
          (by positivity)
        exact mul_le_of_le_one_left (by positivity) hg1

/-- **The equation and the load of a cell, for the shells up to `K`.** -/
theorem viscousResolvent_truncateShells_load (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ S γ₀ : ℝ, 0 ≤ S ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ) {lam c : ℝ}, 0 < lam →
      0 ≤ c → ∀ (K : ℤ)
      (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ⟨M.nu,
      M.nu_pos⟩ lam f u →
    (∀ᵐ x, |f x| ≤ c) → ∀ (x : Vec d) {n r L : ℤ}, n ≤ r → r ≤ L → L ≤ 0 →
      molecularRatio M.nu γ cstar n ≤ 1 →
    ∃ (U : H1Function (cube x L)) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ ∧
      U.grad =ᵐ[volume.restrict (cube x L)] (fun x ↦ WithLp.ofLp (u.2 x)) ∧
        MemVectorL2 (cube x L) F ∧
      IsDivFormWeakSolutionOn (coeffField M.nu K ω) (cube x L) U F ∧
      (∀ s ≤ L, cube x s ⊆ cube x L → sizeDelta (sigmaBar M) s (cube x s) F ≤ ENNReal.ofReal Φ) ∧
      sigmaBar M r * Φ ^ 2 ≤ S * c ^ 2 * (3 : ℝ) ^ (L : ℝ) := by
  obtain ⟨C, hC, H⟩ := viscousResolvent_truncateShells_local hd
  obtain ⟨K₀, γ₀, hK₀, hγ₀, Hσ⟩ := sigmaBar_power_bounds d hd hcstar
  refine ⟨K₀ ^ 3 * C ^ 2, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hγ0 hγ ω hω lam c hlam hc K f u hu hf x n r L hnr hrL hL hmol
  obtain ⟨-, h₁, h₂⟩ := Hσ γ hγ.1 hγ0 M hM
  obtain ⟨U, F, -, hUg, hF, hw, hhol⟩ := H hγ hω ⟨M.nu, M.nu_pos⟩ hlam hc K f u hu hf x L
  refine ⟨U, F, K₀ * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) * (C * c), by positivity,
    hUg, hF, hw,
    fun s hs hsub ↦ ?_, load_energy_le hγ hK₀ hrL hL (h₂ n r hnr hmol)⟩
  exact sizeDelta_le_of_holder hγ.2 hK₀ hC hc hs (Annealed.sigmaBar M s).2 (h₁ s) hsub hhol

end ScalarMultifractal.Forced
