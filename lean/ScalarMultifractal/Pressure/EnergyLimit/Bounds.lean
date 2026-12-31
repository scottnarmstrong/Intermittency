module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Sphere
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Pressure.Energy.Lower
import ScalarMultifractal.Pressure.Energy.Mean
import ScalarMultifractal.Pressure.Energy.Moment
import ScalarMultifractal.Pressure.Energy.Sphere
import ScalarMultifractal.Pressure.EnergyLimit.Enlarged

/-!
# The annealed energy, up to polynomial losses

Step 3 of the proof of Theorem 3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:140`): with
`q = p/2`, `C⁻¹ (N+3)^{-B} 3^{-γqN} 𝒮⁰_p(N) ≤ 𝔼 E_N(q) ≤ C (N+3)^B 3^{-γqN} 𝒮⁰_p(N)` for the trace, for every
direction `ξ` and for the average over the sphere, that is, for the dissipation moment `𝒟_q(N)` of *The intermittent
field*. The bounds hold for all `N ≥ 2`, uniformly in the law, the unit vectors and `p ∈ [1, P]`; `C` and `B` depend
on `d, c⋆, P, γ` only.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Pressure.EnergyLimit

variable {d : ℕ}

/-- The mean energy of the trace is at most `d^q` times the sum of those of the coordinate directions. -/
private theorem lintegral_trace_le {M : ABKModel d} {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) {q : ℝ} (hq : 0 < q) (n : ℤ) (hn : n ≤ -2) {X : ℝ≥0∞}
    (hX : ∀ ξ : {ξ : Vec d // vecNorm ξ = 1},
      ∫⁻ ω, cellDensityAvg (energyCellMass (some ξ) (μ ω)) q hq 0 (-2) n hn ∂M.P.toMeasure ≤ X) :
    ∫⁻ ω, cellDensityAvg (energyCellMass none (μ ω)) q hq 0 (-2) n hn ∂M.P.toMeasure ≤ (d : ℝ≥0∞) ^ q * (d * X) := by
  have hdq : (d : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top d)
  let e (a : Fin d) : {ξ : Vec d // vecNorm ξ = 1} := ⟨Pi.single a 1, bkrem_vecNorm_single a⟩
  calc _ ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ q * ∑ a, cellDensityAvg (energyCellMass (some (e a)) (μ ω)) q hq 0 (-2) n hn
        ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        simp only [cellDensityAvg, div_eq_mul_inv _ ((Finset.card _ : ℕ) : ℝ≥0∞)]
        rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_comm, Finset.mul_sum]
        exact mul_le_mul' (Finset.sum_le_sum fun Q _ ↦ Energy.energyCellMass_none_div_rpow_le _ _ _ hq) le_rfl
    _ = (d : ℝ≥0∞) ^ q * ∑ a, ∫⁻ ω, cellDensityAvg (energyCellMass (some (e a)) (μ ω)) q hq 0 (-2) n hn
        ∂M.P.toMeasure := by
        rw [lintegral_const_mul' _ _ hdq,
          lintegral_finsetSum _ fun a _ ↦ (Energy.lintegral_cellDensityAvg hμ M.P.toMeasure _ hq n hn).1]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl ((Finset.sum_le_card_nsmul _ _ X fun a _ ↦ hX _).trans_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The constants of the upper bound: the two factors and the error term, absorbed by `s ≤ S`. -/
private theorem combine_le {C₁ C₂ B x T ε s a Q : ℝ} {E O S : ℝ≥0∞} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hB : 0 ≤ B)
    (hx : 1 ≤ x) (hT : 0 < T) (haQ : a ≤ Q) (hQ : 0 ≤ Q) (hε : ε ≤ T * s) (hS : ENNReal.ofReal s ≤ S)
    (hE : E ≤ ENNReal.ofReal (C₁ * x ^ a * T) * O + ENNReal.ofReal ε) (hO : O ≤ ENNReal.ofReal (C₂ * x ^ B) * S) :
    E ≤ ENNReal.ofReal ((C₁ * C₂ + 1) * x ^ (Q + B) * T) * S := by
  have hx0 : 0 < x := by linarith
  have h1 : ENNReal.ofReal ε ≤ ENNReal.ofReal T * S := by
    refine (ENNReal.ofReal_le_ofReal hε).trans ?_
    rw [ENNReal.ofReal_mul hT.le]
    exact mul_le_mul' le_rfl hS
  refine hE.trans ((add_le_add (mul_le_mul' le_rfl hO) h1).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) hT.le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h2 : x ^ a * x ^ B ≤ x ^ (Q + B) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h3 : 1 ≤ x ^ (Q + B) := Real.one_le_rpow hx (by linarith)
  calc C₁ * x ^ a * T * (C₂ * x ^ B) + T = (C₁ * C₂ * (x ^ a * x ^ B) + 1) * T := by ring
    _ ≤ (C₁ * C₂ * x ^ (Q + B) + x ^ (Q + B)) * T := by gcongr
    _ = _ := by ring

/-- **Upper bound for the annealed energy** (Step 3 of Theorem 3.6(a)): for the trace and for every direction,
`𝔼 E_N(p/2) ≤ C (N+3)^B 3^{-γ(p/2)N} 𝒮⁰_p(N)`, for all `N ≥ 2`, with `C` and `B` depending on `d, c⋆, P, γ` only. -/
theorem exists_mean_energy_le_structureFn (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (s : Option {ξ : Vec d // vecNorm ξ = 1}) (e' : Vec d), vecNorm e' = 1 →
      ∀ (p : ℝ) (hp : 1 ≤ p), p ≤ P → ∀ (N : ℤ) (hN : 2 ≤ N),
        ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) (p / 2) (by linarith) 0 (-2) (-N) (by omega)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ B * (3 : ℝ) ^ (-(γ * (p / 2) * N))) * inviscidStructureFn M e' p N hN := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, H₁⟩ := Energy.exists_mean_energy_le d hd cstar hcstar
  obtain ⟨γ₂, h₂, H₂⟩ := exists_enlarged_oscillation_le d hd cstar hcstar P hP
  obtain ⟨γ₃, h₃, H₃⟩ := Growth.exists_inviscidStructureFn_monotone d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ γ hγ hle.1 P (γ * (P / 2)) ((3 / 4) ^ P) (by positivity)
  obtain ⟨C₂, B, hC₂, hB, H₂⟩ := H₂ γ hγ hle.2.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set D : ℝ := (d : ℝ) ^ P * d with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hd1 (by linarith)) hd1
  refine ⟨D * (C₁ * C₂ + 1), 12 * P + B, by positivity, by positivity,
    fun M hM hrot μ hμ s e' he' p hp hpP N hN ↦ ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hdir (ξ : {ξ : Vec d // vecNorm ξ = 1}) :
      ∫⁻ ω, cellDensityAvg (energyCellMass (some ξ) (μ ω)) (p / 2) (by linarith) 0 (-2) (-N) (by omega)
          ∂M.P.toMeasure ≤ ENNReal.ofReal ((C₁ * C₂ + 1) * ((N : ℝ) + 3) ^ (12 * P + B) *
            (3 : ℝ) ^ (-(γ * (p / 2) * N))) * inviscidStructureFn M e' p N hN := by
    refine combine_le hC₁ hC₂ hB (by linarith) (by positivity) (by linarith) (by linarith) ?_
      ((H₃ γ hγ hle.2.2 M hM hrot p hp e' he').2 N hN) (H₁ M hM hrot μ hμ ξ p hp0 hpP N hN)
      (H₂ M hM hrot ξ.1 e' ξ.2 he' p ⟨hp, hpP⟩ N hN)
    rw [mul_comm]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hpP) (by positivity) (by positivity)
    gcongr
  cases s with
  | some ξ =>
    refine (hdir ξ).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) hD1
  | none =>
    refine (lintegral_trace_le hμ.2.1 (by linarith) (-N) (by omega) hdir).trans ?_
    have h1 : (d : ℝ≥0∞) ^ (p / 2) * d ≤ ENNReal.ofReal D := by
      rw [hD, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos (by linarith), ENNReal.ofReal_natCast]
      gcongr
      · exact_mod_cast (by omega : 1 ≤ d)
      · linarith
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul' ((mul_le_mul' h1 le_rfl).trans_eq ?_) le_rfl
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

/-- **The annealed energy, up to polynomial losses** (Step 3 of Theorem 3.6(a)), for the trace, for every direction and for
the average over the sphere, which is the dissipation moment `𝒟_{p/2}(N)`. -/
theorem exists_mean_energy_two_sided (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (P : ℝ) (hP : 1 ≤ P) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (p : ℝ) (hp : 1 ≤ p), p ≤ P → ∀ (N : ℤ) (hN : 2 ≤ N),
        let lo : ℝ≥0∞ := ENNReal.ofReal (C⁻¹ * ((N : ℝ) + 3) ^ (-B) * (3 : ℝ) ^ (-(γ * (p / 2) * N))) *
          inviscidStructureFn M e' p N hN
        let up : ℝ≥0∞ := ENNReal.ofReal (C * ((N : ℝ) + 3) ^ B * (3 : ℝ) ^ (-(γ * (p / 2) * N))) *
          inviscidStructureFn M e' p N hN
        (∀ s : Option {ξ : Vec d // vecNorm ξ = 1},
          ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) (p / 2) (by linarith) 0 (-2) (-N) (by omega)
            ∂M.P.toMeasure ∈ Set.Icc lo up) ∧
        dissipationMoment M μ (p / 2) N hN ∈ Set.Icc lo up := by
  have := Dimension.isProbabilityMeasure_sphereProb (show 0 < d by omega)
  obtain ⟨γ₁, h₁, H₁⟩ := exists_mean_energy_le_structureFn d hd cstar hcstar P hP
  obtain ⟨γ₂, c, h₂, hc, H₂⟩ := Energy.exists_le_mean_energy d hd cstar hcstar P
  obtain ⟨γ₃, h₃, H₃⟩ := Energy.exists_sphere_energy d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨C, B, hC, hB, H₁⟩ := H₁ γ hγ hle.1
  refine ⟨max C c⁻¹, max B (6 * P), by positivity, by positivity, fun M hM hrot μ hμ e' he' p hp hpP N hN ↦ ?_⟩
  intro lo up
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have key (s : Option {ξ : Vec d // vecNorm ξ = 1}) :
      ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) (p / 2) (by linarith) 0 (-2) (-N) (by omega)
        ∂M.P.toMeasure ∈ Set.Icc lo up := by
    refine ⟨le_trans ?_ (H₂ γ hγ hle.2.1 M hM hrot μ hμ s e' he' p hp hpP N hN),
      (H₁ M hM hrot μ hμ s e' he' p hp hpP N hN).trans ?_⟩
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      gcongr
      · exact inv_le_of_inv_le₀ hc (le_max_right _ _)
      · linarith
      · linarith [le_max_right B (6 * P)]
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      gcongr
      · exact le_max_left _ _
      · linarith
      · exact le_max_left _ _
  refine ⟨key, ?_⟩
  rw [← (H₃ γ hγ hle.2.2 M hM hrot μ hμ (p / 2) (by linarith) N hN).2.2.2.1]
  have hconst (x : ℝ≥0∞) : ∫⁻ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, x ∂sphereProb d = x := by
    rw [lintegral_const, measure_univ, mul_one]
  constructor
  · rw [← hconst lo]
    exact lintegral_mono fun e ↦ (key (some ⟨_, Energy.vecNorm_ofLp_sphere e⟩)).1
  · rw [← hconst up]
    exact lintegral_mono fun e ↦ (key (some ⟨_, Energy.vecNorm_ofLp_sphere e⟩)).2

end ScalarMultifractal.Pressure.EnergyLimit
