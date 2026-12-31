module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Spectra.Addresses.Subdivision
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import MatrixChaos.Spectra.TiltAssembly.Cells
import MatrixChaos.Spectra.TiltAssembly.CellTime
import MatrixChaos.Spectra.TiltUniform.NetMass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The bad masses of the triadic grids of one cube, summed over nets of tilts
(`12-spectra.tex:163`). -/

public section

open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ}

/-- The bad mass of the triadic cells is at most the bad mass of the grid cubes contained in the
open triple of the root. -/
private theorem sum_bad_triadicCell_le_tsum {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (n : ℕ) (hu : 0 < r / 3 ^ n)
    (B : (Fin d → ℤ) → Prop) :
    (∑ k : TriadicIndex d n, {k : TriadicIndex d n | B fun i => (k i : ℤ)}.indicator
      (fun k => ν (triadicCell a hr n k)) k) ≤
      ∑' k : Fin d → ℤ, {k | gridCube a (r / 3 ^ n) hu k ⊆ tripleCube a r hr ∧ B k}.indicator
        (fun k => ν (gridCube a (r / 3 ^ n) hu k)) k := by
  classical
  let ι : TriadicIndex d n → Fin d → ℤ := fun k i => (k i : ℤ)
  have hι : Function.Injective ι := fun k l h => funext fun i =>
    Fin.ext (Int.ofNat_inj.1 (congrFun h i))
  have hroot : closedCube a r hr ⊆ tripleCube a r hr := by
    have hc : (fun i : Fin d => (a - WithLp.toLp 2 (fun _ : Fin d => r)) i + 3 * r / 2) =
        fun i => a i + r / 2 := by
      ext i
      simp only [PiLp.sub_apply]
      ring
    intro x hx
    change dist (WithLp.ofLp x) (fun i => a i + r / 2) ≤ r / 2 at hx
    change dist (WithLp.ofLp x) _ < 3 * r / 2
    rw [hc]
    linarith
  rw [← tsum_fintype (L := .unconditional _)]
  refine (ENNReal.tsum_le_tsum fun k => ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective hι _)
  by_cases hk : B (ι k)
  · rw [indicator_of_mem (show k ∈ {k : TriadicIndex d n | B fun i => (k i : ℤ)} from hk),
      indicator_of_mem (show ι k ∈ {k | gridCube a (r / 3 ^ n) hu k ⊆ tripleCube a r hr ∧ B k} from
        ⟨(triadicCell_subset_root a hr n k).trans hroot, hk⟩)]
    exact le_rfl
  · rw [indicator_of_notMem (show k ∉ {k : TriadicIndex d n | B fun i => (k i : ℤ)} from hk)]
    exact zero_le

/-- A first-moment bound `C u ^ c` for the bad mass at each tilt of `K` and each grid of side `u`
gives nets of `K` on which the total bad mass is finite almost surely, for all rational tolerances
at once. -/
theorem exists_nets_ae_tsum_badMass_ne_top {K : Set (Fin d → ℝ)} (hK : Bornology.IsBounded K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {σ : (Fin d → ℝ) → Ω → Measure (EuclideanSpace ℝ (Fin d))} {lev rate : (Fin d → ℝ) → ℝ}
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hbad : ∀ (δ : ℝ) (hδ : 0 < δ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ θ ∈ K,
      ∀ (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1),
        let H := fun ω => ∑' k : Fin d → ℤ, {k | gridCube a u hu k ⊆ tripleCube a r hr ∧
          IsBadCube (μ ω) (σ θ ω) (lev θ) (rate θ) δ hδ a u hu hu1 k}.indicator
            (fun k => σ θ ω (gridCube a u hu k)) k
        AEMeasurable H P ∧ (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (C * u ^ c)) :
    ∃ T : ℕ → Finset (Fin d → ℝ), (∀ n, (↑(T n) : Set (Fin d → ℝ)) ⊆ K) ∧
      (∀ n : ℕ, ∀ θ ∈ K, ∃ θ' ∈ T n, dist θ θ' ≤ 1 / (Real.log 3 * ((n : ℝ) + 1))) ∧
      ∀ᵐ ω ∂P, ∀ (δ : ℚ) (hδ : (0 : ℝ) < δ), (∑' n, ∑ θ ∈ T n, ∑ k,
        {k : TriadicIndex d n | IsBadCube (μ ω) (σ θ ω) (lev θ) (rate θ) (δ / 2) (half_pos hδ) a
          (r / 3 ^ n) (by positivity)
          ((div_le_self hr.le (one_le_pow₀ (by norm_num))).trans hr1)
          (fun i => (k i : ℤ))}.indicator (fun k => σ θ ω (triadicCell a hr n k)) k) ≠ ⊤ := by
  obtain ⟨-, -, T, hTK, -, hTnet, hsum⟩ := exists_tiltNets_ae_summable_badMass hK one_le_log_three
  refine ⟨T, hTK, hTnet, ?_⟩
  rw [ae_all_iff]
  intro δ
  by_cases hδ : (0 : ℝ) < δ
  swap
  · exact .of_forall fun _ h => absurd h hδ
  obtain ⟨C, c, hC, hc, hb⟩ := hbad (δ / 2) (half_pos hδ)
  have hu (n : ℕ) : 0 < r / 3 ^ n := by positivity
  have hu1 (n : ℕ) : r / 3 ^ n ≤ 1 := (div_le_self hr.le (one_le_pow₀ (by norm_num))).trans hr1
  let H (n : ℕ) (θ : Fin d → ℝ) (ω : Ω) : ℝ≥0∞ :=
    ∑' k : Fin d → ℤ, {k | gridCube a (r / 3 ^ n) (hu n) k ⊆ tripleCube a r hr ∧
      IsBadCube (μ ω) (σ θ ω) (lev θ) (rate θ) (δ / 2) (half_pos hδ) a (r / 3 ^ n) (hu n)
        (hu1 n) k}.indicator (fun k => σ θ ω (gridCube a (r / 3 ^ n) (hu n) k)) k
  have hside (n : ℕ) : C * (r / 3 ^ n) ^ c ≤
      C * 3 ^ c * Real.exp (-c * (Real.log 3 * ((n : ℝ) + 1))) := by
    have he : Real.exp (-c * (Real.log 3 * ((n : ℝ) + 1))) = (1 / 3 ^ (n + 1)) ^ c := by
      rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv, Real.log_pow]
      congr 1
      push_cast
      ring
    rw [he, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu n).le ?_ hc.le) hC.le
    rw [pow_succ, mul_one_div, div_mul_cancel_right₀ (by norm_num), ← one_div]
    gcongr
  have h := hsum P H (M := C * 3 ^ c) (by positivity) hc fun n θ hθ =>
    ⟨(hb θ (hTK n hθ) _ (hu n) (hu1 n)).1, (hb θ (hTK n hθ) _ (hu n) (hu1 n)).2.trans
      (ENNReal.ofReal_le_ofReal (hside n))⟩
  filter_upwards [h] with ω hω _
  refine ne_top_of_le_ne_top hω (ENNReal.tsum_le_tsum fun n => Finset.sum_le_sum fun θ _ => ?_)
  exact sum_bad_triadicCell_le_tsum a hr n (hu n)
    (IsBadCube (μ ω) (σ θ ω) (lev θ) (rate θ) (δ / 2) (half_pos hδ) a (r / 3 ^ n) (hu n) (hu1 n))

end MatrixChaos.Spectra
