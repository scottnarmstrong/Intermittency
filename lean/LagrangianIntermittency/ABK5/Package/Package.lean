module

public import AnomalousScaling.Exports.LagrangianP2

/-!
# The ABK26 §5 package for *Lagrangian intermittency*, with the constants in *Lagrangian intermittency*'s order

ABK26 Propositions 5.1 and 5.2 (`injection_in_L_infty_v2`, `percolation_GF_v2`) quantify their constants in
orders that cannot be matched on one event `Q` (Proposition 5.2 takes the injection constant `Cinj` first and returns
the regularity constant `Creg` afterwards; Proposition 5.1 takes `Creg` first). *Lagrangian intermittency* needs a
single `Q`. This module combines the Superdiffusion declarations that fix the order:
`exists_measurable_scale_ae_crossing_v2` (`Creg`, then `∀ Cinj`) and `exit_time_homogenization_on_good_cube` (`Creg`,
then `Cev`, `C`). The constants are chosen before the model `M` (they depend on `d` and `c*` only), `Creg` before `CA`
(the threshold of `Q`).

*Lagrangian intermittency* uses: `07:86–114` (Proposition 4.5), `10:31` (Lemma 10.3), `13` (Lemma 13.1(b)). The
reading of (5.4), (5.5), (5.13): `IsDirichletSolutionAt` for the coefficient `coefficientCutoff` and for the constant
`σ̄_n 1`, at the exit datum `linearAxisDatum i`; `Q = qEvent M Creg CA n y ε` is the event (5.17).
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open Homogenization MeasureTheory

namespace LagrangianIntermittency

/-- **ABK26 §5 as *Lagrangian intermittency* uses it.** Constants `γ₁, Creg, CA, Cfl, C, c` depending on `d, c*` only.
(I) On `Q = qEvent M Creg CA n y ε` the exit-datum bound `‖u − v‖_∞ ≤ C ε τ_n` holds with a continuous
representative `uRep` of `u` bounded by `C τ_n` (Proposition 5.1, (5.13)); (II) for `ε ∈ [Cfl √γ |log γ|^{7/2}, 1/4]`
there is a measurable `Y` with the tail (5.18) and the crossing property of Proposition 5.2 for the same `Q`. -/
theorem liabk5_package (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma1 Creg CA Cfl C c : ℝ, 0 < gamma1 ∧ 0 < Creg ∧ 0 < CA ∧ 0 < Cfl ∧ 0 < C ∧ 0 < c ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma1 →
      (∀ ep : ℝ, ep ∈ Set.Ioc (0 : ℝ) (1 / 4) → ∀ (n : ℤ) (y : Vec d) (i : Fin d),
        ∀ omega ∈ qEvent M Creg CA n y ep, ∀ m : ℤ, n ≤ m →
        ∀ (u v : H1Function (cubeSetAt y n)) (vRep : Vec d → ℝ),
          IsDirichletSolutionAt ((Cutoff.coefficientCutoff M.nu m omega).toCoeffField) y n u
              (linearAxisDatum i) →
          IsDirichletSolutionAt (fun _ => (Annealed.sigmaBar M n : ℝ) • (1 : Mat d)) y n v
              (linearAxisDatum i) →
          IsCubeRepresentative y n v vRep →
          eLpNorm (fun x => u.toFun x - v.toFun x) ⊤ (volume.restrict (cubeSetAt y n)) ≤
              ENNReal.ofReal (C * ep * exitTimeScale M n) ∧
            ∃ uRep : Vec d → ℝ, IsCubeRepresentative y n u uRep ∧
              (∀ x ∈ cubeSetAt y n, |uRep x - vRep x| ≤ C * ep * exitTimeScale M n) ∧
              (∀ x ∈ cubeSetAt y n, |uRep x| ≤ C * exitTimeScale M n)) ∧
      (∀ ep : ℝ, ep ∈ Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2))
          (1 / 4) → ∀ m : ℤ, ∃ Y : Cutoff.CutoffSample d → ℕ,
        Measurable Y ∧
        (∀ N : ℕ, 1 ≤ N →
          (Cutoff.cutoffSampleLaw M).toMeasure {omega | N ≤ Y omega} ≤
            ENNReal.ofReal (Real.exp (-(c * ep ^ (2 : ℕ) * M.gamma⁻¹ *
              |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N)))) ∧
        ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ n : ℤ,
          n ≤ m - (Y omega : ℤ) →
          ∀ (N : ℕ) (x : ℕ → Fin d → ℤ),
            Algsuperdiff.Section3.Provider.Percolation.IsLatticePath x N →
            x 0 ∈ Algsuperdiff.Section3.Provider.Percolation.cubeAt (m - n).toNat 0 →
            x N ∉ Algsuperdiff.Section3.Provider.Percolation.cubeAt ((m - n).toNat + 1) 0 →
            (3 / 4 : ℝ) * (3 : ℝ) ^ (m - n).toNat ≤
              ((qSiteCount M Creg CA n ep
                (Algsuperdiff.Section5.Percolation.pathSites N x) omega : ℕ) : ℝ)) := by
  obtain ⟨gP, cP, CP, Creg, hgP, hcP, hCP, hCreg, hperc⟩ :=
    exists_measurable_scale_ae_crossing_v2 d cstar hcstar
  obtain ⟨gE, Cev, C, c0, hgE, hCev, hC, hc0, hexit⟩ :=
    exit_time_homogenization_on_good_cube d hd cstar hcstar Creg hCreg
  have hK : (0 : ℝ) < max 1 Cev := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min gP gE, Creg, Cev, CP * max 1 Cev, C, cP / (max 1 Cev) ^ 2, lt_min hgP hgE, hCreg, hCev,
    mul_pos hCP hK, hC, div_pos hcP (pow_pos hK 2), ?_⟩
  intro M hcs hg
  refine ⟨?_, ?_⟩
  · intro ep hep n y i omega homega m hm u v vRep hu hv hvRep
    obtain ⟨h1, uRep, hrep, h2, h3, -⟩ :=
      hexit M hcs (hg.trans (min_le_right _ _)) ep hep n y i omega homega m hm u v vRep hu hv hvRep
    exact ⟨h1, uRep, hrep, h2, h3⟩
  · intro ep hep m
    exact hperc Cev hCev M hcs (hg.trans (min_le_left _ _)) ep hep m

end LagrangianIntermittency
