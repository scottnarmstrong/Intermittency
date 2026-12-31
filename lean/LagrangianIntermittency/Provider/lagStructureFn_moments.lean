module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg

import IntermittentField.Exponents.Dimension.Sphere
import LagrangianIntermittency.PathMoments.Law.Compare
import LagrangianIntermittency.PathMoments.Law.Lower
import LagrangianIntermittency.PathMoments.LowerCell.Removed
import LagrangianIntermittency.PathMoments.Upper.Bound
import LagrangianIntermittency.Paths.Measurable.Observables

/-! Proof of the theorem `LagrangianIntermittency.lagStructureFn_moments` (Theorem 3.1(b),
`sections/09-path.tex:29-149`). The lower bounds go through `Θ_p = E_σ ⨍ 𝒜^{p/2}` (the removal of
the weight, (e.mp.jensen) from Theorem 3.1(a), and the cell moments); the upper bounds average
(e.mp.upper) over the sphere, with `S^L_p ≤ S^{L,*}_p` and `D^L_p ≤ (2p)^{p/2} S^{L,*}_p` at each
slope. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

/-- Theorem 3.1(b); see `LagrangianIntermittency.lagStructureFn_moments`. -/
theorem lagStructureFn_moments (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFnAvg M hd hγ p m n ∧
        lagStructureFnAvg M hd hγ p m n ≤ lagMaxStructureFnAvg M hd hγ p m n ∧
        s * lagMaxStructureFnAvg M hd hγ p m n ≤
          ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFnAvg M hd hγ p m n ∧
        s * lagDissipationFnAvg M hd hγ p m n ≤
          ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep)) := by
  obtain ⟨cord, Crow, c, hcord, hcord1, hCrow, hc, hc1, hlow⟩ :=
    ljmom_lower_of_slopeLaw d hd cstar hcstar κ hκ
  obtain ⟨cu, Cu, hcu, -, hCu, hup⟩ := ljupB_upper d hd cstar hcstar κ hκ
  set csharp : ℝ := min cord cu with hcsharp
  set C : ℝ := max (1 + Crow) (Real.sqrt 2 * Cu) with hCdef
  have hcs0 : 0 < csharp := lt_min hcord hcu
  have hCu0 : 0 ≤ Cu := zero_le_one.trans hCu
  have hCuC : Real.sqrt 2 * Cu ≤ C := le_max_right _ _
  have hCrowC : 1 + Crow ≤ C := le_max_left _ _
  refine ⟨csharp, c, C, hcs0, (min_le_left _ _).trans hcord1, hc, hc1, le_trans (by linarith) hCrowC,
    fun R ↦ ?_⟩
  obtain ⟨γu, hγu, -, hup⟩ := hup R
  obtain ⟨γR, hγR, hγR32, hγRu, hlow⟩ := hlow csharp C hcs0 (min_le_left _ _) hCrowC R γu hγu
  refine ⟨γR, hγR, hγR32, fun γ hγ hγle M hM hRot n m hnm hR p hp hple ↦ ?_⟩
  intro H Ep s
  have hp0 : 0 ≤ p := by linarith
  have hpcu : p ≤ cu * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hple.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg
      (mul_nonneg hγ.1.le (Int.cast_nonneg (Int.ceil_nonneg
        (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))))) _))
  -- the slopes
  have : IsProbabilityMeasure (sphereProb d) :=
    Dimension.isProbabilityMeasure_sphereProb (by omega)
  set e : Dimension.USphere d → Vec d :=
    fun ξ ↦ WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)) with he
  have hem : Measurable e :=
    (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp measurable_subtype_coe
  have heu : ∀ ξ, Book.Ch02.vecNorm (e ξ) = 1 := fun ξ ↦ by simp [he, Book.Ch02.vecNorm]
  set π : Measure (Vec d) := (sphereProb d).map e with hπ
  have : IsProbabilityMeasure π := by
    rw [hπ]
    infer_instance
  have hπu : ∀ᵐ ξ ∂π, Book.Ch02.vecNorm ξ = 1 := by
    have hv : Measurable fun ξ : Vec d ↦ Book.Ch02.vecNorm ξ := by
      unfold Book.Ch02.vecNorm
      fun_prop
    exact (ae_map_iff hem.aemeasurable (measurableSet_eq_fun hv measurable_const)).2
      (Eventually.of_forall heu)
  have hlower := hlow γ hγ hγle M hM hRot n m hnm hR p hp hple π hπu
  set U : ℝ := (Cu * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H +
    Cu / blockLength κ γ * growthExponent d p * heightError R H) with hUdef
  have hmax : s * lagMaxStructureFnAvg M hd hγ p m n ≤ ENNReal.ofReal U := by
    rw [lagMaxStructureFnAvg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal U) fun ξ ↦ ?_).trans_eq (by simp)
    exact hup γ hγ (hγle.trans hγRu) M hM hRot (e ξ) (heu ξ) n m hnm hR p hp hpcu
  have hdiss : lagDissipationFnAvg M hd hγ p m n ≤
      ENNReal.ofReal ((2 * p) ^ (p / 2)) * lagMaxStructureFnAvg M hd hγ p m n := by
    rw [lagMaxStructureFnAvg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ξ ↦
      ljmom_lagDissipationFn_le_max M hd hγ hM hcstar.1 hp m n (e ξ) (heu ξ)
  obtain ⟨hU1, hU2⟩ := ljmom_upper_of_max (by linarith [hκ.1]) hcstar ⟨hγ.1, hγ.2⟩ M hnm hR hp
    hCu0 hCuC hdiss hmax
  refine ⟨?_, ?_, hU1, ?_, hU2⟩
  · refine hlower.trans (mul_le_mul_right ?_ s)
    exact (ljlowA_theta_le_lagStructureFn M hd hγ hM hcstar.1 hp m n π).trans
      (lintegral_map_le _ hem.aemeasurable)
  · exact lintegral_mono fun ξ ↦ ljmom_lagStructureFn_le_max M hd hγ hp0 m n (e ξ)
  · refine hlower.trans (mul_le_mul_right ?_ s)
    exact (ljlowA_theta_le_lagDissipationFn M hd hγ hp m n π).trans
      (lintegral_map_le _ hem.aemeasurable)

end

end LagrangianIntermittency.Provider
