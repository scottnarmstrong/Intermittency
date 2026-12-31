module

public import IntermittentField.Inviscid.Cells.Matrix
public import IntermittentField.Inviscid.Cells.Rep
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
import IntermittentField.Inviscid.Limit.Dict
import AnomalousScaling.Prelim.Shared.OrthogonalHaar
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# The cell matrices differ by at most the oscillation (07:116-125)

On the regularity event, for a cell `Q = c + □_n ⊆ □_m` the matrices `𝔹_Q^{(m,ν)}` and `𝔹_Q^{(m,0)}` of the faces
formulas differ entrywise by at most `2·3^{-n}` times the oscillation `ivlim_osc` of the corresponding column, since the
face points lie in `□̄_m`, where `|u^ν - u^0| ≤ osc_ν` (the `L^∞(□_m)` bound is a pointwise bound on `□̄_m` for continuous
functions).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The `L^∞(□_m)` distance of `u^ν_m[ξ]` to the inviscid solution. -/
@[expose] noncomputable def ivcells_dist (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) (ν : {v : ℝ // 0 < v}) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ ivlim_sol m ξ ω ν x - inviscidSolution m ξ ω x) ⊤ (volume.restrict (cube 0 m))

/-- The `L^∞(□_m)` distance of `u^ν` to the inviscid limit is at most the oscillation over viscosities `≤ ν`. -/
theorem ivcells_linf_le_osc_aux {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d} {u : Vec d → ℝ}
    (hu : IsInviscidLimit m ξ ω u) (ν : {v : ℝ // 0 < v}) :
    eLpNorm (fun x ↦ ivlim_sol m ξ ω ν x - u x) ⊤ (volume.restrict (cube 0 m)) ≤ ivlim_osc m ξ ω ν.1 := by
  obtain ⟨hu1, -, h3⟩ := ivlim_isInviscidLimit_iff.1 hu
  have := ivlim_neBot
  have hb := (tendsto_const_nhds (x := ivlim_osc m ξ ω ν.1)).add h3
  rw [add_zero] at hb
  refine ge_of_tendsto hb ?_
  filter_upwards [tendsto_comap.eventually (Ioc_mem_nhdsGT ν.2)] with t ht
  have hsplit : (fun x ↦ ivlim_sol m ξ ω ν x - u x) = (fun x ↦ ivlim_sol m ξ ω ν x - ivlim_sol m ξ ω t x) +
      (fun x ↦ ivlim_sol m ξ ω t x - u x) := by
    funext x; simp
  rw [hsplit]
  refine (eLpNorm_add_le le_top).trans ?_
  gcongr
  exact ivlim_le_osc ⟨le_rfl, ht.2⟩

theorem ivcells_dist_le_osc {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    (hu : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω)) (ν : {v : ℝ // 0 < v}) :
    ivcells_dist m ξ ω ν ≤ ivlim_osc m ξ ω ν.1 :=
  ivcells_linf_le_osc_aux hu ν

theorem ivcells_tendsto_dist {m : ℤ} {ξ : Vec d} {ω : ℤ → ShellField d}
    (hu : IsInviscidLimit m ξ ω (inviscidSolution m ξ ω)) :
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ivcells_dist m ξ ω ν) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) :=
  (ivlim_isInviscidLimit_iff.1 hu).2.2

omit [NeZero d] in
/-- A pointwise bound on a bounded set bounds the average. -/
theorem ivcells_abs_volumeAverage_le {U : Set (Vec d)} (hU : Bornology.IsBounded U) {f : Vec d → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x ∈ U, |f x| ≤ B) : |volumeAverage U f| ≤ B := by
  unfold volumeAverage
  set V := (volume U).toReal with hV
  by_cases h0 : V = 0
  · simp [h0, hB0]
  have hVp : 0 < V := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) hU.measure_lt_top hB
  rw [Real.norm_eq_abs, measureReal_def] at this
  rw [abs_mul, abs_inv, abs_of_pos hVp, inv_mul_le_iff₀ hVp]
  exact this.trans (le_of_eq (mul_comm _ _))

omit [NeZero d] in
/-- Moving one coordinate of a point of a cell `Q ⊆ □_m` within the cell's range stays in `□̄_m`. -/
theorem ivcells_update_mem_closure {m n : ℤ} {c : Vec d} (hQ : cube c n ⊆ cube 0 m) (i : Fin d) :
    ∀ x ∈ cube c n, ∀ s ∈ Icc (c i - (3 : ℝ) ^ n / 2) (c i + (3 : ℝ) ^ n / 2),
      Function.update x i s ∈ closure (cube (0 : Vec d) m) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  intro x hx s hs
  refine closure_mono hQ ?_
  rw [TwoLevel.chain_cube_eq_pi, closure_pi_set]
  intro j _
  by_cases h : j = i
  · subst h
    simp only [Function.update_self]
    rw [closure_Ioo (by linarith)]
    exact hs
  · rw [Function.update_of_ne h]
    exact subset_closure ((TwoLevel.chain_cube_eq_pi c n ▸ hx) j (mem_univ j))

/-- Entrywise: `|𝔹^{(m,ν)}_Q - 𝔹^{(m,0)}_Q|_{ik} ≤ 2·3^{-n} osc_ν(e_k)`. -/
theorem ivcells_entry_le (hd : 2 ≤ d) (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hT : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
    (hinv : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
    {m n : ℤ} {c : Vec d} (hQ : cube c n ⊆ cube 0 m) (ν : {v : ℝ // 0 < v}) (i k : Fin d) :
    ENNReal.ofReal |cubeMatrix ν.2 m 0 (cube c n) ω i k - inviscidCellMatrix m c n ω i k| ≤
      ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) * ivcells_dist m (Pi.single k 1) ω ν := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  have hK : 0 < 2 * ((3 : ℝ) ^ n)⁻¹ := by positivity
  by_cases ht : ivcells_dist m (Pi.single k 1 : Vec d) ω ν = ⊤
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ ivcells_dist m (Pi.single k 1 : Vec d) ω ν = ENNReal.ofReal δ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ht).symm⟩
  obtain ⟨v, hvc, hv0, hva⟩ := ivcells_rep hd M hγ hω hT m ν (Pi.single k 1)
  set u := inviscidSolution m (Pi.single k 1 : Vec d) ω with hu
  obtain ⟨huc, -, -⟩ := ivlim_isInviscidLimit_iff.1 (hinv m (Pi.single k 1))
  have hD : ∀ x ∈ closure (cube (0 : Vec d) m), |v x - u x| ≤ δ := by
    refine ivlim_abs_le_of_linf (hvc.sub huc).continuousOn hδ0 ?_
    rw [← hδ]
    refine le_of_eq (eLpNorm_congr_ae ?_)
    filter_upwards [hva] with x hx
    simp only [Pi.sub_apply, hx]
  have hQd := cube_isDomain c n
  have hQb : Bornology.IsBounded (cube c n) := hQd.2.1
  have hmem := ivcells_update_mem_closure hQ i
  have hi : ∀ s : ℝ, Continuous fun x : Vec d ↦ Function.update x i s := fun s ↦
    continuous_id.update i continuous_const
  have hfi : ∀ w : Vec d → ℝ, Continuous w → ∀ s : ℝ, IntegrableOn (fun x ↦ w (Function.update x i s)) (cube c n) :=
    fun w hw s ↦ ((hw.comp (hi s)).continuousOn.integrableOn_compact hQb.isCompact_closure).mono_set
      subset_closure
  have hb : ∀ s ∈ Icc (c i - (3 : ℝ) ^ n / 2) (c i + (3 : ℝ) ^ n / 2), ∀ x ∈ cube c n,
      |v (Function.update x i s) - u (Function.update x i s)| ≤ δ := fun s hs x hx ↦ hD _ (hmem x hx s hs)
  have hbp : c i + (3 : ℝ) ^ n / 2 ∈ Icc (c i - (3 : ℝ) ^ n / 2) (c i + (3 : ℝ) ^ n / 2) :=
    ⟨by linarith, le_rfl⟩
  have hbm : c i - (3 : ℝ) ^ n / 2 ∈ Icc (c i - (3 : ℝ) ^ n / 2) (c i + (3 : ℝ) ^ n / 2) :=
    ⟨le_rfl, by linarith⟩
  have hv' := (hfi v hvc (c i + (3 : ℝ) ^ n / 2)).sub (hfi v hvc (c i - (3 : ℝ) ^ n / 2))
  have hu' := (hfi u huc (c i + (3 : ℝ) ^ n / 2)).sub (hfi u huc (c i - (3 : ℝ) ^ n / 2))
  have key : |volumeAverage (cube c n) (fun x ↦ v (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
        v (Function.update x i (c i - (3 : ℝ) ^ n / 2))) -
      volumeAverage (cube c n) (fun x ↦ u (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
        u (Function.update x i (c i - (3 : ℝ) ^ n / 2)))| ≤ 2 * δ := by
    have : volumeAverage (cube c n) (fun x ↦ v (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
        v (Function.update x i (c i - (3 : ℝ) ^ n / 2))) -
      volumeAverage (cube c n) (fun x ↦ u (Function.update x i (c i + (3 : ℝ) ^ n / 2)) -
        u (Function.update x i (c i - (3 : ℝ) ^ n / 2))) = volumeAverage (cube c n) (fun x ↦
        (v (Function.update x i (c i + (3 : ℝ) ^ n / 2)) - v (Function.update x i (c i - (3 : ℝ) ^ n / 2))) -
        (u (Function.update x i (c i + (3 : ℝ) ^ n / 2)) - u (Function.update x i (c i - (3 : ℝ) ^ n / 2)))) := by
      unfold volumeAverage
      rw [← mul_sub]
      exact congrArg _ (integral_sub hv' hu').symm
    rw [this]
    refine ivcells_abs_volumeAverage_le hQb (by linarith) fun x hx ↦ ?_
    have h1 := hb _ hbp x hx
    have h2 := hb _ hbm x hx
    calc _ = |(v (Function.update x i (c i + (3 : ℝ) ^ n / 2)) - u (Function.update x i (c i + (3 : ℝ) ^ n / 2))) -
          (v (Function.update x i (c i - (3 : ℝ) ^ n / 2)) - u (Function.update x i (c i - (3 : ℝ) ^ n / 2)))| := by
          congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  rw [ivcells_cubeMatrix_entry hQ i k hvc hv0 hva, hδ, ← ENNReal.ofReal_mul hK.le]
  simp only [inviscidCellMatrix, Matrix.of_apply]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos h3]
  calc ((3 : ℝ) ^ n)⁻¹ * _ ≤ ((3 : ℝ) ^ n)⁻¹ * (2 * δ) := by gcongr
    _ = _ := by ring

/-- The operator norm of `𝔹^{(m,ν)}_Q - 𝔹^{(m,0)}_Q` is at most `2 d 3^{-n} Σ_k ‖u^ν[e_k] - u⁰[e_k]‖_{L^∞(□_m)}`. -/
theorem ivcells_opNorm_le (hd : 2 ≤ d) (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hT : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
    (hinv : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
    {m n : ℤ} {c : Vec d} (hQ : cube c n ⊆ cube 0 m) (ν : {v : ℝ // 0 < v}) :
    ENNReal.ofReal (matrixOperatorNorm (cubeMatrix ν.2 m 0 (cube c n) ω - inviscidCellMatrix m c n ω)) ≤
      (d : ℝ≥0∞) * ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) * ∑ k, ivcells_dist m (Pi.single k 1) ω ν := by
  set A := cubeMatrix ν.2 m 0 (cube c n) ω - inviscidCellMatrix m c n ω with hA
  have h1 : matrixOperatorNorm A ≤ ∑ i, ∑ k, |A i k| :=
    (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans (matrixFrobeniusNorm_le_sum_abs_entries A)
  calc ENNReal.ofReal (matrixOperatorNorm A) ≤ ENNReal.ofReal (∑ i, ∑ k, |A i k|) := ENNReal.ofReal_le_ofReal h1
    _ = ∑ i, ∑ k, ENNReal.ofReal |A i k| := by
        exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _).trans
          (Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _)
    _ ≤ ∑ _i : Fin d, ∑ k, ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) * ivcells_dist m (Pi.single k 1) ω ν :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          ivcells_entry_le hd M hγ hω hT hinv hQ ν i k
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        ring

end IntermittentField
