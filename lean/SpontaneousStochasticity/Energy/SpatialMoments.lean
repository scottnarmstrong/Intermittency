module

public import SpontaneousStochasticity.Energy.StationaryMoment
import SpontaneousStochasticity.Energy.CubeComparison
public import SpontaneousStochasticity.Grad.StationaryExistence
import SpontaneousStochasticity.Fixed.EnergyTiling
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # A priori finiteness and tiling of the order-64 energy moment -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Interfaces.Energy Grad
open scoped ENNReal

private theorem energy_cube_volume_lt_top {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (openCube z r) < ∞ := by
  rw [Classical.volume_openCube_side z hr]
  exact ENNReal.ofReal_lt_top

/-- Volume comparison with the top cube gives a finite order-64 moment,
with the factor used at sections/06-rate.tex:193 and :250–253. -/
theorem block_energy_apriori_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν σ : ℝ) (e z : Vec d) (F : ShellGradientL2 P) {r s : ℝ} (hrs : r ≤ s) :
    let D (t : ℝ) (ω : ShellSequence d) := blockNormalizedEnergy ν σ
      (openCube z ((3 : ℝ) ^ t)) (blockGradientRealization e F ω)
    let K := (3 : ℝ) ^ ((s - r) * (d : ℝ) / 2)
    eLpNorm (D r) 64 P.toMeasure ≤ ENNReal.ofReal K * eLpNorm (D s) 64 P.toMeasure := by
  intro D K
  let Q := openCube z ((3 : ℝ) ^ s)
  let η : Measure (Vec d) := volume.restrict Q
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr (energy_cube_volume_lt_top z (by positivity)).ne
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hGm : Measurable G := measurable_const.add (Lp.stronglyMeasurable F).measurable
  have hD := block_normalized_energy_aestronglyMeasurable hP ν σ
    (openCube z ((3 : ℝ) ^ r)) (energy_cube_volume_lt_top z (by positivity)) e F
  have hae : ∀ᵐ ω ∂P.toMeasure, ‖D r ω‖ ≤ K * D s ω := by
    filter_upwards [ae_memLp_two_shellRealization hP hGm hG η] with ω hω
    have hg : IntegrableOn (fun x => ‖HilbertVec.ofVec (blockGradientRealization e F ω x)‖ ^ 2) Q := by
      have hh := (memLp_two_iff_integrable_sq_norm hω.aestronglyMeasurable).mp hω
      have he (x : Vec d) : HilbertVec.ofVec (blockGradientRealization e F ω x) =
          shellRealization G ω x := by
        change HilbertVec.ofVec (e + (shellRealization (⇑F) ω x).toVec) = _
        rw [show ∀ a b : Vec d, HilbertVec.ofVec (a + b) =
          HilbertVec.ofVec a + HilbertVec.ofVec b from (HilbertVec.ofVecL d).map_add]
        rw [HilbertVec.ofVec_toVec]
        rfl
      change Integrable (fun x => ‖HilbertVec.ofVec (blockGradientRealization e F ω x)‖ ^ 2) η
      simpa only [he] using hh
    rw [Real.norm_of_nonneg (show 0 ≤ D r ω from mul_nonneg (Real.sqrt_nonneg _)
      (normalizedL2On_nonneg _ _))]
    exact block_energy_le_of_scale_le z ν σ _ hrs hg
  have he : (fun ω => K * D s ω) = K • D s := rfl
  refine (eLpNorm_mono_ae_real hD hae).trans_eq ?_
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]

private theorem energy_eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Ω → ℝ} (hD : AEStronglyMeasurable D μ) :
    eLpNorm (fun ω => D ω ^ (2 : ℕ)) 32 μ = eLpNorm D 64 μ ^ (2 : ℝ) := by
  have he : (fun ω => ‖D ω‖ ^ (2 : ℝ)) = fun ω => D ω ^ (2 : ℕ) := by
    funext ω
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← he, eLpNorm_norm_rpow D hD (by norm_num : (0 : ℝ) < 2),
    show (32 : ℝ≥0∞) * ENNReal.ofReal 2 = 64 by norm_num]

/-- At every larger integer scale the order-64 energy norm is bounded by the
order-64 norm on the base cube, including arbitrary translates. The squared
energy is a stationary average, so the tiling estimate acts in order 32. -/
theorem block_energy_integer_moment {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν σ : ℝ) (hνσ : 0 ≤ ν / σ) (e : Vec d) (F : ShellGradientL2 P)
    (z : Vec d) (m n : ℤ) (hmn : m ≤ n) :
    let D (y : Vec d) (t : ℤ) (ω : ShellSequence d) := blockNormalizedEnergy ν σ
      (openCube y ((3 : ℝ) ^ t)) (blockGradientRealization e F ω)
    eLpNorm (D z n) 64 P.toMeasure ≤ eLpNorm (D 0 m) 64 P.toMeasure := by
  intro D
  let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
  let f (ω : ShellSequence d) := (ν / σ) * ‖G ω‖ ^ 2
  have hG : MemLp G 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have hf : Integrable f P.toMeasure :=
    ((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG).const_mul _
  have hs (y : Vec d) (t : ℤ) :
      (fun ω => D y t ω ^ 2) = fun ω =>
        volumeAverage (openCube y ((3 : ℝ) ^ t)) (shellRealization f ω) := by
    funext ω
    dsimp only [D]
    rw [block_normalized_energy_sq hνσ]
    symm
    change volumeAverage (openCube y ((3 : ℝ) ^ t))
      ((ν / σ) • (fun x => ‖shellRealization G ω x‖ ^ 2)) = _
    rw [volumeAverage_smul]
    rfl
  have hsq := Fixed.fixed_stationary_average_moment_of_base hP hf (by norm_num : (1 : ℝ≥0∞) ≤ 32)
    m (C := eLpNorm (fun ω => D 0 m ω ^ 2) 32 P.toMeasure) (by rw [hs]) z n hmn
  rw [← hs] at hsq
  have hm (y : Vec d) (t : ℤ) : AEStronglyMeasurable (D y t) P.toMeasure :=
    block_normalized_energy_aestronglyMeasurable hP ν σ _ (energy_cube_volume_lt_top y (by positivity)) e F
  rw [energy_eLpNorm_sq (hm z n), energy_eLpNorm_sq (hm 0 m)] at hsq
  have hh := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using hh

end SpontaneousStochasticity.Energy
