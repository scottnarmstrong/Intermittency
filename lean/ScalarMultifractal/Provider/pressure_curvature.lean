module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.tiltedLogVariance
import IntermittentField.Exponents.Conventions.Real
import ScalarMultifractal.Convex.Stieltjes.Measure
import ScalarMultifractal.Curvature.Bounds
import ScalarMultifractal.Curvature.Cells
import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
import ScalarMultifractal.Frozen.pressure_fixed_intensity

/-! # Curvature of the pressure (Theorem 3.17)

Source: `sections/02-results.tex:224-226`, proof `sections/10-typical.tex:57-70`. The pressure exists and
is near its parabola by Theorem 3.6. Its second derivative is the Stieltjes measure of
`Convex/Stieltjes/`; the bounds and the vague convergence are proved in `Curvature/`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal
open ScalarMultifractal.Curvature ScalarMultifractal.Convex.Stieltjes

namespace ScalarMultifractal.Provider

/-- Theorem 3.17 (curvature), in the form. -/
theorem pressure_curvature (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    let J := Set.Ioo q0 q1
    ∃ γ0 C : ℝ, ∃ CI : ℝ → ℝ → ℝ, 0 < γ0 ∧ 0 < C ∧
      (∀ lo hi : ℝ, q0 < lo → lo ≤ hi → hi < q1 → 0 < CI lo hi) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let a : ℝ := 2 * γ / (d + 2)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ μe : ℝ → ℝ,
        (∀ q ∈ Set.Icc q0 q1, IsDissipationExponent M q (μe q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = μe q) ∧
        ConvexOn ℝ (Set.Icc q0 q1) μe ∧
        ∃ (dR dL : ℝ → ℝ) (ν2 : Measure ℝ),
          (∀ x ∈ J, HasDerivWithinAt μe (dR x) (Set.Ioi x) x ∧
            HasDerivWithinAt μe (dL x) (Set.Iio x) x) ∧
          ν2 Jᶜ = 0 ∧
          (∀ r ∈ J, ∀ s ∈ J, r ≤ s →
            0 ≤ dR s - dL r ∧ ν2 (Set.Icc r s) = ENNReal.ofReal (dR s - dL r)) ∧
          0 ≤ dR 1 - dL 1 ∧ ν2 {1} = ENNReal.ofReal (dR 1 - dL 1) ∧
          (∀ lo hi : ℝ, q0 < lo → hi < q1 → ∀ r s : ℝ, lo ≤ r → r ≤ s → s ≤ hi →
            |(ν2 (Set.Icc r s)).toReal - 2 * a * (s - r)| ≤ CI lo hi * γ * h ^ (-(1 / 2 : ℝ))) ∧
          (∀ r s : ℝ, q0 ≤ r → r < s → s ≤ q1 →
            (∃ α β : ℝ, ∀ q ∈ Set.Icc r s, μe q = α * q + β) → s - r ≤ C * h ^ (-(1 / 2 : ℝ))) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            let ρ := energyMeasureOf s (μ ω) hA
            let cells : ℕ → Finset (Set (Vec d)) :=
              fun k ↦ cubeCells 0 (-2) (-((k : ℤ) + 3)) (by omega)
            let Pn : Set (Vec d) → ℝ≥0∞ := fun Q ↦ ρ Q / ρ (cube 0 (-2))
            0 < ρ (cube 0 (-2)) →
            ∃ hPn : ∀ k : ℕ,
              (∀ Q ∈ cells k, Pn Q ≤ 1) ∧ ∃ Q ∈ cells k, 0 < Pn Q,
              ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ J →
                let f : ℕ → ℝ → ℝ := fun k q ↦
                  φ q * ((((k : ℝ) + 1) * Real.log 3)⁻¹ *
                    tiltedLogVariance (cells k) ⟨Pn, hPn k⟩ q)
                (∀ k, Integrable (f k)) ∧ Integrable φ ν2 ∧
                Tendsto (fun k ↦ ∫ q, f k q) atTop (𝓝 (∫ q, φ q ∂ν2)) := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 hq0 hq01 hq1 J
  obtain ⟨γ1, C, hγ1, hC, H⟩ := ScalarMultifractal.pressure_fixed_intensity d hd cstar hcstar κ hκ
    ((1 + 2 * q0) / 2) (2 * q1 + 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨γ2, hγ2, -, Hh⟩ := IntermittentField.exconv_blockLength_threshold hκ.1 1 one_pos
  refine ⟨min γ1 γ2, 4 * (d + 2) * C + 1,
    fun lo hi ↦ 2 + 4 * C * (1 + (min (lo - q0) (q1 - hi))⁻¹), lt_min hγ1 hγ2, by positivity,
    fun lo hi hlo _ hhi ↦ ?_, fun γ hγ hle ↦ ?_⟩
  · have := lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)
    positivity
  intro h a M hM hrot
  obtain ⟨ξe, -, -, -, hconv, hbound, hexp, Hμ⟩ := H γ hγ (hle.trans (min_le_left _ _)) M hM hrot
  have hh : (1 : ℝ) ≤ h := (Hh γ hγ (hle.trans (min_le_right _ _))).1
  have hmem {q : ℝ} (hq : q ∈ Set.Icc q0 q1) :
      2 * q ∈ Set.Icc ((1 + 2 * q0) / 2) (2 * q1 + 1) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hm : ConvexOn ℝ (Set.Icc q0 q1) fun q ↦ ξe (2 * q) - γ * q := by
    refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst ↦ ?_⟩
    have := hconv.2 (hmem hx) (hmem hy) hs ht hst
    simp only [smul_eq_mul] at this ⊢
    rw [show 2 * (s * x + t * y) = s * (2 * x) + t * (2 * y) by ring]
    linarith
  have hnear (q : ℝ) (hq : q ∈ Set.Icc q0 q1) :
      |ξe (2 * q) - γ * q - a * (q * (q - 1))| ≤ C * γ / h := by
    convert hbound (2 * q) (hmem hq) using 2
    simp only [a, growthExponent]
    field_simp
    ring
  have haγ : a ≤ γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hmJ := hm.subset Set.Ioo_subset_Icc_self (convex_Ioo q0 q1)
  have hint {x : ℝ} (hx : x ∈ J) : x ∈ interior (Set.Icc q0 q1) := by rwa [interior_Icc]
  have h1 : (1 : ℝ) ∈ J := ⟨hq01, hq1⟩
  have hnn (r : ℝ) (hr : r ∈ J) (s : ℝ) (hs : s ∈ J) (hrs : r ≤ s) :=
    sub_nonneg.2 ((hm.leftDeriv_le_rightDeriv_of_mem_interior (hint hr)).trans
      (hm.monotoneOn_rightDeriv (hint hr) (hint hs) hrs))
  refine ⟨_, fun q hq ↦ hexp q ⟨by linarith [hq.1], by linarith [hq.2]⟩, hm, _, _,
    secondDerivMeasure hmJ, fun x hx ↦ ⟨hm.hasDerivWithinAt_rightDeriv_of_mem_interior (hint hx),
      hm.hasDerivWithinAt_leftDeriv_of_mem_interior (hint hx)⟩, secondDerivMeasure_compl hmJ,
    fun r hr s hs hrs ↦ ⟨hnn r hr s hs hrs, secondDerivMeasure_Icc hmJ hr hs⟩,
    hnn 1 h1 1 h1 le_rfl, secondDerivMeasure_singleton hmJ h1, fun lo hi hlo hhi r s hr hrs hs ↦ ?_,
    fun r s hr hrs hs ↦ length_le_of_affine hγ hh hC hnear hr hrs hs, fun μ hμ s ↦ ?_⟩
  · have hrJ : r ∈ J := ⟨by linarith, by linarith⟩
    have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
    rw [secondDerivMeasure_Icc hmJ hrJ hsJ, ENNReal.toReal_ofReal (hnn r hrJ s hsJ hrs)]
    exact abs_mass_sub_le hm hγ haγ hh hC hnear hlo hhi hr hrs hs
  filter_upwards [(Hμ μ hμ).2] with ω hω
  obtain ⟨hA, Hdir, Htr, -⟩ := hω
  refine ⟨hA, ?_⟩
  intro ρ cells Pn hpos
  obtain ⟨hPn, hv⟩ := tendsto_tiltedLogVariance ρ (by linarith) (hq01.trans hq1) hmJ
    (fun q hq hqJ ↦ by
      have hp := hmem (Set.Ioo_subset_Icc_self hqJ)
      have e : 2 * q / 2 = q := by ring
      cases s with
      | none =>
        have := Htr (2 * q) hp hpos
        simp only [e] at this
        exact this
      | some ξ =>
        have := (Hdir (2 * q) hp ξ.1 ξ.2 hpos).1
        simp only [e] at this
        exact this) hpos
  exact ⟨hPn, fun φ hφ hc hJ ↦
    ⟨(hv φ hφ hc hJ).1, integrable_secondDerivMeasure hmJ hφ hc hJ, (hv φ hφ hc hJ).2⟩⟩

end ScalarMultifractal.Provider
