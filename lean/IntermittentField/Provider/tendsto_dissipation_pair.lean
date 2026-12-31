module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.bK
import IntermittentField.Corollaries.DissPair.Sqz
import IntermittentField.Corollaries.DissPair.Count

/-! # Proof of `IntermittentField.tendsto_dissipation_pair`

Corollary 3.9(b) at `ν > 0`: the two-sided bound `dpair_two_sided` from the nested and uniform cell limits,
squeezed as the number of sub-cube generations tends to infinity.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem tendsto_dissipation_pair (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let f : ℕ → (ℤ → ShellField d) → Vec d → ℝ := fun N ω x ↦
      (sigmaBar (M N) (m N))⁻¹ * ((M N).nu * vecNormSq (solutionGrad (cube 0 (m N))
        (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
        (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) e 0 x))
    let A : ℕ → (Fin d → ℤ) → Set (Vec d × Vec d) := fun N y ↦
      {z | z.1 ∈ cube (latticePt (n N) y) (n N) ∧ z.2 ∈ cube (latticePt (n N) y) (n N) ∧
        (1 / 4 : ℝ) * (3 : ℝ) ^ n N ≤ ‖z.1 - z.2‖ ∧ ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n N}
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        (∫ z in A N y, f N ω z.1 * f N ω z.2) / (volume (A N y)).toReal) ∂(M N).P.toMeasure)
      atTop (𝓝 (ENNReal.ofReal (Real.exp (4 * MatrixChaos.bK d 1 * lam)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC0, hC⟩ := dpair_card_high_le (d := d) (by omega)
  set Es := Real.exp (4 * MatrixChaos.bK d 1 * lam) with hEs
  have hEs0 : 0 < Es := Real.exp_pos _
  show Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
      (∫ z in dpairA (latticePt (n N) y.1) (n N), dpairF (M N) (m N) e ω z.1 *
        dpairF (M N) (m N) e ω z.2) / (volume (dpairA (latticePt (n N) y.1) (n N))).toReal)
        ∂(M N).P.toMeasure) atTop (𝓝 (ENNReal.ofReal Es))
  have hκ : Tendsto (fun j : ℕ ↦ C / (3 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hε : Tendsto (fun j : ℕ ↦ Es / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hg : Tendsto (fun j : ℕ ↦ (Es - Es / ((j : ℝ) + 1)) / (1 + C / (3 : ℝ) ^ j)) atTop
      (𝓝 Es) := by
    have := ((tendsto_const_nhds (x := Es)).sub hε).div ((tendsto_const_nhds (x := (1 : ℝ))).add hκ) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [sub_zero, add_zero, div_one] at this
    exact this
  have hh : Tendsto (fun j : ℕ ↦ (1 + C / (3 : ℝ) ^ j) * (Es + Es / ((j : ℝ) + 1))) atTop
      (𝓝 Es) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add hκ).mul ((tendsto_const_nhds (x := Es)).add hε)
    simpa using this
  have hCj : ∀ᶠ j : ℕ in atTop, C ≤ (3 : ℝ) ^ j := by
    filter_upwards [hκ.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
    have h3 : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
    exact (div_le_one h3).1 hj
  have hε0 : ∀ j : ℕ, 0 < Es / ((j : ℝ) + 1) := fun j ↦ by positivity
  have hεE : ∀ j : ℕ, Es / ((j : ℝ) + 1) ≤ Es := fun j ↦ by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨r, -, har, hrE⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
    have hr : r < Es := (ENNReal.ofReal_lt_ofReal_iff hEs0).1 hrE
    obtain ⟨j, hj1, hj2, hj3⟩ := ((eventually_ge_atTop 2).and
      (hCj.and (hg.eventually (lt_mem_nhds hr)))).exists
    filter_upwards [dpair_two_sided d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam
      hlam hlim e he hC0 hC hj1 hj2 (hε0 j) (hεE j)] with N hN
    exact har.trans_le ((ENNReal.ofReal_le_ofReal hj3.le).trans hN.1)
  · obtain ⟨r, -, hEr, hra⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
    have hr : Es < r := ((ENNReal.ofReal_lt_ofReal_iff' ).1 hEr).1
    obtain ⟨j, hj1, hj2, hj3⟩ := ((eventually_ge_atTop 2).and
      (hCj.and (hh.eventually (gt_mem_nhds hr)))).exists
    filter_upwards [dpair_two_sided d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam
      hlam hlim e he hC0 hC hj1 hj2 (hε0 j) (hεE j)] with N hN
    exact (hN.2.trans (ENNReal.ofReal_le_ofReal hj3.le)).trans_lt hra

end

end IntermittentField.Provider
