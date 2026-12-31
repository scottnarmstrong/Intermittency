module

public import IntermittentField.Inviscid.Cells.Diff
public import IntermittentField.Inviscid.Cells.Lp
public import AnomalousScaling.Frozen.Defs.latticePt
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Inviscid.Limit.Sup

/-!
# `𝔹_Q^{(m,ν)} → 𝔹_Q^{(m,0)}` almost surely and in `L^p` (07:116-125, (e.A.cells))

On the almost sure event where the inviscid limit exists, the entries of the cell matrices differ by at most
`2·3^{-n}` times the `L^∞(□_m)` distance of `u^ν` to `u^0` (`ivcells_entry_le`), which tends to `0` by definition of the
limit. For the `L^p` convergence, that distance is bounded by the oscillation, which at scale `m` is bounded by `3^m`
times the oscillation at scale `0` of the dilated sample (`ivlim_osc_scale_le`); its `p`-th moment tends to `0`
(`ivcells_tendsto_lintegral_osc`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- A pointwise bound, valid on the good event, of the `p`-th power of the matrix difference. -/
theorem ivcells_rpow_le (hd : 2 ≤ d) (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hT : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M)
    (hinv : ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω))
    {m n : ℤ} {c : Vec d} (hQ : cube c n ⊆ cube 0 m) (ν : {v : ℝ // 0 < v}) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (matrixOperatorNorm (cubeMatrix ν.2 m 0 (cube c n) ω - inviscidCellMatrix m c n ω)) ^ p ≤
      (((d : ℝ≥0∞) * ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((3 : ℝ) ^ m)) * d) ^ p *
        ∑ k, ivlim_osc 0 (Pi.single k 1 : Vec d) (Shell.dilate M.gamma m ω)
          ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) ^ p := by
  set G : Fin d → ℝ≥0∞ := fun k ↦ ivlim_osc 0 (Pi.single k 1 : Vec d) (Shell.dilate M.gamma m ω)
    ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) with hG
  set Cst : ℝ≥0∞ := (d : ℝ≥0∞) * ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((3 : ℝ) ^ m) with hCst
  have h1 := ivcells_opNorm_le hd M hγ hω hT hinv hQ ν
  have h2 : ∑ k, ivcells_dist m (Pi.single k 1 : Vec d) ω ν ≤ ENNReal.ofReal ((3 : ℝ) ^ m) * ∑ k, G k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      (ivcells_dist_le_osc (hinv m _) ν).trans (ivlim_osc_scale_le M hγ.1 hω m _ ν.1)
  have h3 : ENNReal.ofReal (matrixOperatorNorm (cubeMatrix ν.2 m 0 (cube c n) ω -
      inviscidCellMatrix m c n ω)) ≤ Cst * ∑ k, G k := by
    refine h1.trans ?_
    calc _ ≤ (d : ℝ≥0∞) * ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) *
          (ENNReal.ofReal ((3 : ℝ) ^ m) * ∑ k, G k) := by gcongr
      _ = _ := by rw [hCst]; ring
  obtain ⟨k0, -, hk0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G
  have h4 : ∑ k, G k ≤ (d : ℝ≥0∞) * G k0 := by
    calc ∑ k, G k ≤ ∑ _k : Fin d, G k0 := Finset.sum_le_sum fun k _ ↦ by
          exact (Finset.le_sup (f := G) (Finset.mem_univ k)).trans hk0.le
      _ = _ := by simp
  have h5 : (∑ k, G k) ^ p ≤ (d : ℝ≥0∞) ^ p * ∑ k, G k ^ p := by
    refine (ENNReal.rpow_le_rpow h4 hp.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    gcongr
    exact Finset.single_le_sum (f := fun k ↦ G k ^ p) (fun _ _ ↦ zero_le) (Finset.mem_univ k0)
  calc _ ≤ (Cst * ∑ k, G k) ^ p := ENNReal.rpow_le_rpow h3 hp.le
    _ = Cst ^ p * (∑ k, G k) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
    _ ≤ Cst ^ p * ((d : ℝ≥0∞) ^ p * ∑ k, G k ^ p) := by gcongr
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg Cst (d : ℝ≥0∞) hp.le, mul_assoc]

/-- (e.A.cells): almost sure and `L^p` convergence of the cell matrices. -/
theorem ivcells_tendsto_cubeMatrix (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (m n : ℤ) (y : Fin d → ℤ), cube (latticePt n y) n ⊆ cube 0 m →
        (∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω) (comap Subtype.val (𝓝[>] 0))
            (𝓝 (inviscidCellMatrix m (latticePt n y) n ω))) ∧
        ∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
          ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
            (cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω -
              inviscidCellMatrix m (latticePt n y) n ω) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  obtain ⟨γ1, hγ1, hinvs⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ2, hγ2, hlp⟩ := ivcells_tendsto_lintegral_osc d hd cstar hcstar
  refine ⟨min (min γ1 γ2) (1 / 32), lt_min (lt_min hγ1 hγ2) (by norm_num), fun γ hγ hle M hM hrot m n y hQ ↦ ?_⟩
  have h1 : γ ≤ γ1 := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have h2 : γ ≤ γ2 := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have h4 : γ ≤ 1 / 32 := hle.trans (min_le_right _ _)
  obtain ⟨α, -, hα⟩ := hinvs γ hγ h1
  have hae_inv := (hα M hM hrot).1
  have hP := ivbridge_shellLaw M hM hcstar.1
  have hprop := ivbridge_regEvent_properties M hM hcstar.1
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  have hlp' := hlp γ hγ h2 M hM hrot
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  have hgood : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M ∧
      ∀ (m : ℤ) (ξ : Vec d), IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) := by
    filter_upwards [hreg, hae_inv] with ω h1 h2
    exact ⟨h1, fun m ξ ↦ (h2 m ξ).1⟩
  have hT : ∀ ω ∈ ivbridge_regEvent M, ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M :=
    fun ω hω k ↦ (hprop.2.2 k ω).2 hω
  have := ivlim_neBot
  refine ⟨?_, fun p hp ↦ ?_⟩
  · filter_upwards [hgood] with ω ⟨hω, hinv⟩
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun k ↦ ?_
    have hd0 := ivcells_tendsto_dist (hinv m (Pi.single k 1))
    have hb : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ENNReal.ofReal |cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω i k -
        inviscidCellMatrix m (latticePt n y) n ω i k|) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
        (fun ν ↦ ivcells_entry_le hd M ⟨hγ, h4⟩ hω (hT ω hω) hinv hQ ν i k)
      simpa using ENNReal.Tendsto.const_mul hd0 (Or.inr (ENNReal.ofReal_ne_top (r := 2 * ((3 : ℝ) ^ n)⁻¹)))
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
    simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h5
    exact tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using h5)
  · set K0 : ℝ≥0∞ := ((d : ℝ≥0∞) * ENNReal.ofReal (2 * ((3 : ℝ) ^ n)⁻¹) * ENNReal.ofReal ((3 : ℝ) ^ m)) * d with hK0
    have hK0' : K0 ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
        ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top d))
    have hmeas : ∀ k : Fin d, ∀ ν : {v : ℝ // 0 < v}, Measurable fun ω : ℤ → ShellField d ↦
        ivlim_osc 0 (Pi.single k 1 : Vec d) (Shell.dilate M.gamma m ω)
          ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) ^ p := fun k ν ↦
      (((ivlim_measurable_osc (Pi.single k 1 : Vec d) _).comp
        (Shell.measurePreserving_dilate hP m).measurable)).pow_const p
    have hlim : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ K0 ^ p * ∑ k : Fin d, ∫⁻ ω,
        ivlim_osc 0 (Pi.single k 1 : Vec d) ω ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) ^ p ∂M.P.toMeasure)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
      have hs : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∑ k : Fin d, ∫⁻ ω,
          ivlim_osc 0 (Pi.single k 1 : Vec d) ω ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) ^ p ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ ↦
          (hlp' (Pi.single k 1) p hp).comp (tendsto_comap.comp (ivlim_tendsto_viscosity M.gamma m))
        simp only [Finset.sum_const_zero] at this
        exact this
      simpa using ENNReal.Tendsto.const_mul hs (Or.inr hK0')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) (fun ν ↦ ?_)
    calc _ ≤ ∫⁻ ω, K0 ^ p * ∑ k : Fin d, ivlim_osc 0 (Pi.single k 1 : Vec d) (Shell.dilate M.gamma m ω)
          ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) ^ p ∂M.P.toMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgood] with ω ⟨hω, hinv⟩
          rw [← ENNReal.ofReal_rpow_of_nonneg (matrixOperatorNorm_nonneg _) hp.le]
          exact ivcells_rpow_le hd M ⟨hγ, h4⟩ hω (hT ω hω) hinv hQ ν hp
      _ = K0 ^ p * ∑ k : Fin d, ∫⁻ ω, ivlim_osc 0 (Pi.single k 1 : Vec d) (Shell.dilate M.gamma m ω)
          ((3 : ℝ) ^ (-M.gamma * (m : ℝ)) * ν.1) ^ p ∂M.P.toMeasure := by
          rw [lintegral_const_mul' _ _ hK0', lintegral_finsetSum _ fun k _ ↦ hmeas k ν]
      _ = _ := by
          refine congrArg (K0 ^ p * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          exact (Shell.measurePreserving_dilate hP m).lintegral_comp
            ((ivlim_measurable_osc (Pi.single k 1 : Vec d) _).pow_const p)

end IntermittentField
