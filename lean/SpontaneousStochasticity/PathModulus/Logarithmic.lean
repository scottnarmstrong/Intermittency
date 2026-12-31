module

public import SpontaneousStochasticity.PathModulus.GridAlmostSure
public import Algsuperdiff.Section5.Support.VecGauge
import SpontaneousStochasticity.PathModulus.GridInterpolation
import SpontaneousStochasticity.PathModulus.InvertScale
import SpontaneousStochasticity.SelectionGrid.Scales

/-! # The uniform logarithmic modulus on the selection event -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal

/-- The selected laws satisfy the logarithmic modulus of `sections/08-limit.tex:231`.
The constant is uniform in the sample, sign, starting point and horizon. -/
theorem ae_logarithmic_pathModulus
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ProbabilityMeasure (ShellSequence d))
        (cc : Set (ShellSequence d)), Interfaces.Closed.isClosedCubeEvent hd hg P cc →
      ∀ (A : ℤ → ℤ → Vec d → Set (ShellSequence d)),
        (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
          ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
            isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
      ∀ (k : {m : ℤ // m ≠ 0} → ℕ), (∀ m, isLimitGridGap d c m.1 (k m)) →
      ∀ (j : OmegaReg d gamma), j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A) →
      ∀ (neg : Bool) (L : Vec d → PathLaw d),
        isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L →
      ∀ (T : ℝ≥0) (x : Vec d), ∀ᵐ w ∂(L x).toMeasure,
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
          ∀ s t : ℝ≥0, s < t → t ≤ T → (t : ℝ) - (s : ℝ) ≤ δ →
            vecNorm (w t - w s) ≤
              C * δ ^ (1 / (2 - gamma)) * (Real.log (2 / δ)) ^ ((1 - gamma) / (2 - gamma)) := by
  obtain ⟨C, hC, hCB⟩ := SelectionGrid.limitKmStmt_cond d hd c hc hc1
  let D := (27 * (4 / c) * (3 : ℝ) ^ (2 - gamma) * (C / Real.log 3) ^ (1 - gamma)) ^
    (1 / (2 - gamma))
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨2 * Real.sqrt d * D, by dsimp [D]; positivity, ?_⟩
  intro P cc hcc A hA k hk j hj neg L hL T x
  have hkB (m : {m : ℤ // m ≠ 0}) := (hCB P A (fun m n h z hz => ⟨(hA m n h z hz).1, (hA m n h z hz).2.1⟩)
    m.1 m.2 (k m) (hk m)).2.1
  have hgrid := ae_modulusGridGood hd hg P cc hcc c hc hc1
    A hA k hk j hj neg L hL T x
  filter_upwards [hgrid] with w hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw
  let m₀ := modulusNegativeScale N
  refine ⟨modulusGridTime gamma c m₀.1 (k m₀), modulusGridTime_pos hc _ _, ?_⟩
  intro δ hδ s t hst ht hdist
  obtain ⟨n, hn, hδ₁, hδ₂⟩ := modulusGridTime_bracket hg hc1 k N hδ.1 hδ.2
  let m := modulusNegativeScale n
  let h := modulusGridTime gamma c m.1 (k m)
  have hh : 0 < h := modulusGridTime_pos hc _ _
  have hdist' : (t : ℝ) - (s : ℝ) ≤ (h.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hh.le]
    exact hdist.trans hδ₂
  have hG := modulusGridGood_vecNorm_le (Real.toNNReal_pos.mpr hh) (hN n hn) hst.le ht hdist'
  have hB := modulus_scale_le_logarithmic hg hc hc1 hC k hk hkB n hδ.1 hδ₁ hδ₂
  exact hG.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by
    dsimp [D]
    ring))

end SpontaneousStochasticity.PathModulus
