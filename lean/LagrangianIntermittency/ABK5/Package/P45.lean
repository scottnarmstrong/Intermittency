module

public import AnomalousScaling.Exports.LagrangianP2
public import LagrangianIntermittency.ABK5.Package.Package
public import LagrangianIntermittency.ABK5.Package.Scale
public import LagrangianIntermittency.ABK5.Package.XiTail

/-!
# Ingredients of *Lagrangian intermittency*'s Proposition 4.5 with the explicit scale `Y = percolationScaleTotal`

The package (`liabk5_package`), the canonical scale (`liabk5_canonical_scale`) and the `Ξ` tail
(`liabk5_Xi_tail`) combined: for `ε ∈ [Cfl √γ |log γ|^{7/2}, 1/4]` and every top scale `m`, the explicit
`Y = percolationScaleTotal M Creg CA m ε` is measurable, has the tail (5.18) after the translation and
reflection of `Ξ_i(z)` (factor `2`, every `z`), and has the a.e. crossing property, for the same `Q` as the
exit bound of `liabk5_package`. `01:521–531`, `07:84–114`.
-/

public section

open Algsuperdiff.Section3 Algsuperdiff.Section5.Support Homogenization MeasureTheory
open scoped ENNReal

namespace LagrangianIntermittency

/-- ***Lagrangian intermittency*'s Proposition 4.5 ingredients for the explicit `Y_m(ε)`.** The constants are
those of `liabk5_package` (`Creg` before `CA`; the tail rate `c` already includes the factor `1/max 1 CA²`). -/
theorem liabk5_P45_ingredients (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma1 Creg CA Cfl c : ℝ, 0 < gamma1 ∧ 0 < Creg ∧ 0 < CA ∧ 0 < Cfl ∧ 0 < c ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma1 →
      ∀ ep : ℝ, ep ∈ Set.Icc (Cfl * Real.sqrt M.gamma * Real.rpow |Real.log M.gamma| (7 / 2))
          (1 / 4) → ∀ m : ℤ,
        let Y := percolationScaleTotal M Creg CA m ep
        Measurable Y ∧
        (∀ N : ℕ, 1 ≤ N → ∀ z : Vec d,
          (Cutoff.cutoffSampleLaw M).toMeasure
            {omega | N ≤ max (Y (Cutoff.translateCutoffSample z omega))
              (Y (Cutoff.negateCutoffSample (Cutoff.translateCutoffSample z omega)))} ≤
            2 * ENNReal.ofReal (Real.exp (-(c * ep ^ (2 : ℕ) * M.gamma⁻¹ *
              |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N)))) ∧
        ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ n : ℤ,
          n ≤ m - (Y omega : ℤ) →
          ∀ (N : ℕ) (x : ℕ → Fin d → ℤ),
            Algsuperdiff.Section3.Provider.Percolation.IsLatticePath x N →
            x 0 ∈ Algsuperdiff.Section3.Provider.Percolation.cubeAt (m - n).toNat 0 →
            x N ∉ Algsuperdiff.Section3.Provider.Percolation.cubeAt ((m - n).toNat + 1) 0 →
            (3 / 4 : ℝ) * (3 : ℝ) ^ (m - n).toNat ≤
              ((qSiteCount M Creg CA n ep
                (Algsuperdiff.Section5.Percolation.pathSites N x) omega : ℕ) : ℝ) := by
  obtain ⟨g1, Creg, CA, Cfl, C, c, hg1, hCreg, hCA, hCfl, hC, hc, hpk⟩ :=
    liabk5_package d hd cstar hcstar
  refine ⟨g1, Creg, CA, Cfl, c, hg1, hCreg, hCA, hCfl, hc, ?_⟩
  intro M hcs hg ep hep m
  obtain ⟨-, hII⟩ := hpk M hcs hg
  obtain ⟨Yw, -, htail, hcross⟩ := hII ep hep m
  have hb := liabk5_canonical_scale M Creg CA m ep Yw hcross
  have hmeas := measurable_percolationScaleTotal_of_model M Creg CA m ep
  have htail' : ∀ N : ℕ, 1 ≤ N → (Cutoff.cutoffSampleLaw M).toMeasure
      {omega | N ≤ percolationScaleTotal M Creg CA m ep omega} ≤
      ENNReal.ofReal (Real.exp (-(c * ep ^ (2 : ℕ) * M.gamma⁻¹ *
        |Real.log M.gamma| ^ (-6 : ℤ) * (3 : ℝ) ^ N))) := by
    intro N hN
    refine le_trans (measure_mono_ae ?_) (htail N hN)
    filter_upwards [hb] with omega h hmem
    exact le_trans hmem h.2
  refine ⟨hmeas, fun N hN z => liabk5_Xi_tail M _ hmeas N _ (htail' N hN) z, ?_⟩
  exact percolationScaleTotal_ae_crossing M Creg CA m ep (by filter_upwards [hb] with omega h using h.1)

end LagrangianIntermittency
