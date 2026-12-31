module

public import MatrixChaos.Common.Ito.Exist.Finite
public import MatrixChaos.Common.Ito.Exist.Conv
public import MatrixChaos.Common.Ito.Exist.Limit
public import MatrixChaos.Frozen.Defs.stochSum
import MatrixChaos.Common.Law.Convergence
import Mathlib.Topology.Instances.Matrix

/-! # The Euler limit solves the Itô equation

`sections/06-pf-brownian.tex:12` (Step 1: `dX = dB X`, `X(0) = Id`), without stochastic calculus:
the dyadic Itô sums `∑ ΔB_j Y(s_j)` of any version of the Euler limit converge in probability to
`Y_t - 1`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

theorem itoEx_stochSum_zero_one_left (Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (N : ℕ) (ω : Ω) :
    stochSum 0 B (fun _ _ => 1) Y 0 t N ω =
      ∑ j ∈ range N, itoInc B t N j ω * Y (itoTime t N j) ω := by
  simp only [stochSum, itoInc, itoTime, tsub_zero, zero_add, Nat.cast_add, Nat.cast_one,
    zero_smul, add_zero, one_smul, one_mul]

theorem itoTime_self {t : ℝ≥0} {N : ℕ} (hN : N ≠ 0) : itoTime t N N = t := by
  have : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [itoTime]
  field_simp

/-- **Existence for the Itô equation (left products).** For a Step-1 driver `B` on `[0, Λ]` and
any version `Y` of the `L²` limits of its dyadic Euler products, the dyadic Itô sums
`∑ ΔB_j Y(s_j)` converge in probability to `Y_t - 1`, entrywise. -/
theorem tendstoInMeasure_stochSum_zero_left (h : IsEulerDriver P Λ C₀ B Sig)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) (i j : Fin d) :
    TendstoInMeasure P (fun n ω => stochSum 0 B (fun _ _ => 1) Y 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j) := by
  have := h.isProbabilityMeasure
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht0
  · -- the degenerate interval: both sides vanish
    have h1 : Y 0 =ᵐ[P] fun _ => 1 := by
      refine (hY 0 ht).ae_eq (A := fun n : ℕ => eulerProd B (uniformPartition 0 (2 ^ n))) ?_
      refine ⟨fun a b => memLp_const _, fun a b => ?_⟩
      simp
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => (measure_mono_null ?_
      (ae_iff.1 h1)).symm)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hω1
    refine absurd hω (not_le.2 ?_)
    simp [itoEx_stochSum_zero_one_left, itoInc, itoTime, hω1]
    exact hη
  let k := varianceRate d C₀
  let c : ℕ → ℝ := fun n => (d * k ^ 2 * Real.exp (k * Λ)) * (d * Real.exp (k * Λ)) *
    (t : ℝ) ^ 2 / ((2 ^ n : ℕ) : ℝ)
  have hbound (n : ℕ) : P {ω | η ≤ ‖stochSum 0 B (fun _ _ => 1) Y 0 t (2 ^ n) ω i j -
      (Y t ω - 1) i j‖} ≤ ENNReal.ofReal (4 * c n / η ^ 2) := by
    have hN : 0 < 2 ^ n := by positivity
    obtain ⟨φ, hφ, hae⟩ := exists_ae_tendsto_itoProd h hY ht hN
    let S (m : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ := ∑ l ∈ range (2 ^ n),
      itoInc B t (2 ^ n) l ω * itoProd B t (2 ^ n) (2 ^ φ m) l ω -
        (itoProd B t (2 ^ n) (2 ^ φ m) (2 ^ n) ω - 1)
    have hE (m : ℕ) := itoEx_energy_le h ht0 ht hN (K := 2 ^ φ m) (by positivity)
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun m => S m ω i j) atTop
        (𝓝 (stochSum 0 B (fun _ _ => 1) Y 0 t (2 ^ n) ω i j - (Y t ω - 1) i j)) := by
      filter_upwards [hae] with ω hω
      have hT : Tendsto (fun m => S m ω) atTop (𝓝 (∑ l ∈ range (2 ^ n),
          itoInc B t (2 ^ n) l ω * Y (itoTime t (2 ^ n) l) ω - (Y t ω - 1))) := by
        refine (tendsto_finsetSum _ fun l hl => ?_).sub
          (((itoTime_self hN.ne' ▸ hω (2 ^ n) le_rfl)).sub tendsto_const_nhds)
        exact ((continuous_const.matrix_mul continuous_id).tendsto _).comp
          (hω l (Nat.lt_succ_iff.1 (mem_range.1 hl |>.trans (Nat.lt_succ_self _))))
      have hev : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have e : stochSum 0 B (fun _ _ => 1) Y 0 t (2 ^ n) ω i j - (Y t ω - 1) i j =
          (∑ l ∈ range (2 ^ n), itoInc B t (2 ^ n) l ω * Y (itoTime t (2 ^ n) l) ω -
            (Y t ω - 1)) i j := by
        rw [itoEx_stochSum_zero_one_left]
        simp only [Matrix.sub_apply, Matrix.sum_apply]
      rw [e]
      exact (hev.tendsto _).comp hT
    have hZ := tendstoInMeasure_of_tendsto_ae (μ := P) (f := fun m ω => S m ω i j)
      (fun m => ((hE m).1 i j).aestronglyMeasurable) hlim
    have hb := itoEx_measure_le hZ hη (b := ENNReal.ofReal (4 * c n / η ^ 2)) fun m => by
      refine (itoEx_measure_sq_le ((hE m).1 i j) (c := c n)
        (((entry_sq_le_energy (hE m).1 i j).trans (hE m).2).trans_eq (by simp [c, k]))
        (by positivity)).trans_eq ?_
      congr 1
      field_simp
      ring
    simpa [Real.norm_eq_abs] using hb
  have hc0 : Tendsto (fun n => ENNReal.ofReal (4 * c n / η ^ 2)) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => ((2 ^ n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide))
    have h1 : Tendsto (fun n => (4 * ((d * k ^ 2 * Real.exp (k * Λ)) * (d * Real.exp (k * Λ)) *
        (t : ℝ) ^ 2) / η ^ 2) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    have h2 := (ENNReal.tendsto_ofReal h1)
    simp only [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    simp only [c]
    ring_nf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc0 (fun _ => zero_le) hbound

end MatrixChaos
