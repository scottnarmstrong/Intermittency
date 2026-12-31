module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidSolution
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Limit.Conv
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Limit.Solution
import QuenchedIntermittency.Common.Rates.BorelCantelli
import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Levels.Surfaces.CellEstimate

/-!
# Oscillation in a cell (Lemma 7.3)

`sections/07-levels.tex:57-63`. The bound at positive viscosity passes to the limit `ν ↓ 0` along a sequence, with the same
bound for the probability of the exceptional event, since the solutions converge uniformly. The sum over the cells of `D` of
scale `-m` and over `m` is finite, and the Borel-Cantelli lemma gives the claim.
-/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField QuenchedIntermittency Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Levels.Surfaces

variable {d : ℕ}

private theorem normalizedL2On_eq (Q : Set (Vec d)) (l : ℤ) (u : Vec d → ℝ) :
    normalizedL2On Q (fun x ↦ u x - volumeAverage Q u) = (3 : ℝ) ^ l * cubeOscillation Q l u := by
  rw [cubeOscillation, ← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]

/-- **The limit `ν ↓ 0`.** If the bound of a cell holds along a subsequence of viscosities, it holds for `ν = 0`. -/
private theorem abs_sub_le_of_frequently [NeZero d] {ν : ℕ → {v : ℝ // 0 < v}} {ω : ℤ → ShellField d} {c : Vec d} {k k' : ℤ}
    (hc : cube c k ⊆ cube 0 0) (hk : cube c k' ⊆ cube c k) {A : ℝ} {ξ : Vec d}
    (hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] 0))) (hlim : IsInviscidLimit 0 ξ ω (inviscidSolution 0 ξ ω))
    (hosc : Tendsto (fun n ↦ cubeOscillation (cube c k) k (orderViscousSolution (ν n) ξ ω)) atTop
      (𝓝 (cubeOscillation (cube c k) k (inviscidSolution 0 ξ ω))))
    (h : ∃ᶠ n in atTop, ∀ u : H1Function (cube c k), IsDivFormWeakSolutionOn (coeffField (ν n).1 0 ω) (cube c k) u 0 →
      ∀ᵐ x ∂volume.restrict (cube c k'), |u.toFun x - volumeAverage (cube c k) u.toFun| ≤
        A * normalizedL2On (cube c k) (fun x ↦ u.toFun x - volumeAverage (cube c k) u.toFun)) :
    ∀ x ∈ cube c k', ∀ y ∈ cube c k', |inviscidSolution 0 ξ ω x - inviscidSolution 0 ξ ω y| ≤
      2 * A * normalizedL2On (cube c k) (fun x ↦ inviscidSolution 0 ξ ω x - volumeAverage (cube c k) (inviscidSolution 0 ξ ω)) := by
  intro x hx y hy
  set v := inviscidSolution 0 ξ ω with hv
  set R : ℝ := A * normalizedL2On (cube c k) (fun x ↦ v x - volumeAverage (cube c k) v) with hR
  have hcont : Continuous v := hlim.1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hR' : Tendsto (fun n ↦ A * ((3 : ℝ) ^ k * cubeOscillation (cube c k) k (orderViscousSolution (ν n) ξ ω))) atTop (𝓝 R) := by
    rw [hR, normalizedL2On_eq _ k]
    exact (hosc.const_mul _).const_mul _
  have hsup := (hlim.2.2.comp hν).eventually_le_const (ENNReal.ofReal_pos.2 (show 0 < ε / 4 by positivity))
  obtain ⟨n, hn, hn1, hn2⟩ := (h.and_eventually ((hR'.eventually_le_const (show R < R + ε / 4 by linarith)).and hsup)).exists
  set w := orderViscousSolution (ν n) ξ ω with hw
  obtain ⟨u, -, hu1, -, hu2⟩ := Weighted.exists_h1_of_isWeakSolution (compare_cube_domain (0 : Vec d) 0).1
    ((eq_solution_iff (cube 0 0) (cube_isDomain 0 0) (coeffField (ν n).1 0 ω)
      (coeffField_isUniformlyElliptic (ν n).2 0 ω (cube_isDomain 0 0).2.1) ξ 0 _).1 rfl)
  have hu3 : IsDivFormWeakSolutionOn (coeffField (ν n).1 0 ω) (cube 0 0) u 0 := by
    intro φ
    rw [hu2 φ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube (0 : Vec d) 0))] with z hz
    rw [hz]
  have hopen : IsOpen (cube c k) := (cube_isDomain c k).1
  have huw : u.toFun =ᵐ[volume.restrict (cube c k)] w := ae_restrict_of_ae_restrict_of_subset hc hu1
  have havg : volumeAverage (cube c k) u.toFun = volumeAverage (cube c k) w := by
    rw [volumeAverage, volumeAverage, integral_congr_ae huw]
  have hnrm : normalizedL2On (cube c k) (fun x ↦ u.toFun x - volumeAverage (cube c k) u.toFun) =
      (3 : ℝ) ^ k * cubeOscillation (cube c k) k w := by
    rw [← normalizedL2On_eq, havg, normalizedL2On, normalizedL2On, volumeAverage, volumeAverage]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [huw] with z hz
    rw [hz]
  have h1 := hn (u.restrict hopen hc)
    (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hopen hc hu3)
  rw [show (u.restrict hopen hc).toFun = u.toFun from rfl, hnrm] at h1
  set a := volumeAverage (cube c k) u.toFun
  have hae : ∀ᵐ z ∂volume.restrict (cube c k'), |v z - a| ≤ R + ε / 2 := by
    have h2 : ∀ᵐ z ∂volume.restrict (cube (0 : Vec d) 0), |w z - v z| ≤ ε / 4 := by
      filter_upwards [ae_le_eLpNormEssSup (f := fun z ↦ w z - v z) (μ := volume.restrict (cube (0 : Vec d) 0))] with z hz
      have h3 := (hz.trans eLpNormEssSup_le_eLpNorm_top).trans hn2
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hk huw, ae_restrict_of_ae_restrict_of_subset (hk.trans hc) h2]
      with z hz1 hz2 hz3
    rw [hz2] at hz1
    have hz4 := hz1.trans hn1
    rw [abs_le] at hz3 hz4 ⊢
    constructor <;> linarith [hz3.1, hz3.2, hz4.1, hz4.2]
  have hall (z : Vec d) (hz : z ∈ cube c k') : |v z - a| ≤ R + ε / 2 := by
    by_contra! hlt
    have hW : IsOpen (cube c k' ∩ {z | R + ε / 2 < |v z - a|}) :=
      (cube_isDomain c k').1.inter (isOpen_lt continuous_const (by fun_prop))
    refine (hW.measure_pos volume ⟨z, hz, hlt⟩).ne' ?_
    rw [Set.inter_comm, ← Measure.restrict_apply' (cube_isDomain c k').1.measurableSet]
    exact measure_mono_null (fun z hz ↦ not_le.2 hz) (ae_iff.1 hae)
  have h4 := abs_le.1 (hall x hx)
  have h5 := abs_le.1 (hall y hy)
  rw [mul_assoc, ← hR]
  exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩

/-- The sum of the bounds over the cells of scale `-m` is at most `K e^{-m}`. -/
private theorem exists_eventually_total_le (hd : 1 ≤ d) : ∃ K : ℝ, ∀ᶠ m : ℕ in atTop,
    (3 * 1 / (3 : ℝ) ^ (-(m : ℤ))) ^ d *
      ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)) + (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m) ≤
        K * Real.exp (-1 * m) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hlim : Tendsto (fun m : ℕ ↦ (3 : ℝ) ^ d * ((m : ℝ) + 1) ^ (-2 : ℝ)) atTop (𝓝 (3 ^ d * 0)) :=
    ((tendsto_rpow_neg_atTop two_pos).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at hlim
  refine ⟨3 ^ d * (6001 * d * (486000 * d) ^ d) + 3 ^ d, ?_⟩
  filter_upwards [hlim.eventually_le_const (Real.exp_pos (-1)), eventually_ge_atTop (3 * d + 2)] with m hm hm'
  have hm'' : 3 * (d : ℝ) + 2 ≤ m := by exact_mod_cast hm'
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) + 1 ≤ Real.exp m := Real.add_one_le_exp _
  have hpow : 3 * 1 / (3 : ℝ) ^ (-(m : ℤ)) = 3 * 3 ^ m := by
    rw [zpow_neg, zpow_natCast, mul_one, div_inv_eq_mul]
  have hexp (n : ℕ) (x : ℝ) : Real.exp x ^ n = Real.exp (n * x) := (Real.exp_nat_mul x n).symm
  have hA : (3 * 1 / (3 : ℝ) ^ (-(m : ℤ))) ^ d *
      ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2))) ≤
        3 ^ d * (6001 * d * (486000 * d) ^ d) * Real.exp (-1 * m) := by
    calc _ ≤ (3 * Real.exp 2 ^ m) ^ d *
          ((6001 * d * Real.exp m) * (486000 * d * Real.exp m) ^ d * Real.exp (-((m : ℝ) ^ 2))) := by
          rw [hpow]
          gcongr
          calc (m : ℝ) + 6000 * d * (m + 1) ≤ 6001 * d * (m + 1) := by nlinarith
            _ ≤ _ := by gcongr
      _ = 3 ^ d * (6001 * d * (486000 * d) ^ d) *
          (Real.exp ((d : ℝ) * (m * 2)) * Real.exp m * Real.exp (d * m) * Real.exp (-((m : ℝ) ^ 2))) := by
          rw [mul_pow, mul_pow, hexp, hexp, hexp]
          ring
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          gcongr
          nlinarith
  have hB : (3 * 1 / (3 : ℝ) ^ (-(m : ℤ))) ^ d * (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m ≤ 3 ^ d * Real.exp (-1 * m) := by
    calc _ = 3 ^ d * (3 ^ d * ((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m := by
          rw [hpow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m d]
          ring
      _ ≤ 3 ^ d * Real.exp (-1) ^ m := by gcongr
      _ = _ := by rw [hexp, mul_comm (m : ℝ)]
  rw [mul_add ((3 * 1 / (3 : ℝ) ^ (-(m : ℤ))) ^ d), add_mul (3 ^ d * (6001 * d * (486000 * d) ^ d) : ℝ)]
  exact add_le_add hA hB

/-- The bound of the oscillations of all the solutions at `ν = 0` in the cell of scale `-m` and centre `c`. -/
private def InviscidCellBound [NeZero d] (C : ℝ) (m : ℕ) (c : Vec d) (ω : ℤ → ShellField d) : Prop :=
  ∀ ξ : Vec d, ∀ x ∈ cube c (2 - (m : ℤ)), ∀ y ∈ cube c (2 - (m : ℤ)),
    |inviscidSolution 0 ξ ω x - inviscidSolution 0 ξ ω y| ≤ 2 * (m : ℝ) ^ C * normalizedL2On (cube c (3 - (m : ℤ)))
      (fun x ↦ inviscidSolution 0 ξ ω x - volumeAverage (cube c (3 - (m : ℤ))) (inviscidSolution 0 ξ ω))

/-- **The bound of one cell at `ν = 0`**, with the probability of the exceptional event. -/
private theorem exists_measure_not_inviscid_bound_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      IsRotationInvariant M → 0 < γ → γ ≤ γ₀ → ∀ c : Vec d, cube c (3 - (m : ℤ)) ⊆ cube 0 0 →
        M.P.toMeasure {ω | ¬ InviscidCellBound C m c ω} ≤
        ENNReal.ofReal ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)) +
          (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m) := by
  obtain ⟨γ₁, C, hγ₁, hC, H⟩ := exists_measure_not_cell_bound_le d hd hc
  obtain ⟨γ₂, hγ₂, Hlim⟩ := ivlim_ae_inviscidSolution d hd cstar hc
  obtain ⟨γ₃, hγ₃, Hosc⟩ := order_ae_tendsto_oscillation d hd cstar hc
  obtain ⟨ν, hν⟩ := order_exists_seq_viscosity
  refine ⟨min γ₁ (min γ₂ γ₃), C, by positivity, hC, ?_⟩
  filter_upwards [H, eventually_ge_atTop 1] with m H hm γ M hM hrot hγ0 hγ c hcD
  simp only [le_min_iff] at hγ
  obtain ⟨α, -, Hlim⟩ := Hlim γ hγ0 hγ.2.1
  let B (n : ℕ) : Set (ℤ → ShellField d) := {ω | ¬ ∀ u : H1Function (cube c (3 - (m : ℤ))),
    IsDivFormWeakSolutionOn (coeffField (ν n).1 0 ω) (cube c (3 - (m : ℤ))) u 0 →
      ∀ᵐ x ∂volume.restrict (cube c (2 - (m : ℤ))), |u.toFun x - volumeAverage (cube c (3 - (m : ℤ))) u.toFun| ≤ (m : ℝ) ^ C *
        normalizedL2On (cube c (3 - (m : ℤ))) (fun x ↦ u.toFun x - volumeAverage (cube c (3 - (m : ℤ))) u.toFun)}
  set q := ENNReal.ofReal ((m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)) +
    (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m) with hq
  have hB (n : ℕ) : M.P.toMeasure (B n) ≤ q := by
    have hMν : IsShellModel { M with nu := (ν n).1, nu_pos := (ν n).2 } γ cstar := hM
    have h := H γ { M with nu := (ν n).1, nu_pos := (ν n).2 } hMν hrot hγ.1 c
    refine h.trans ?_
    rw [hq, ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    exact add_le_add (measure_shellEvent_compl_le (by omega) M c hm) le_rfl
  have hsub : ∀ᵐ ω ∂M.P.toMeasure, (∃ᶠ n in atTop, ω ∉ B n) → InviscidCellBound C m c ω := by
    filter_upwards [(Hlim M hM hrot).1, Hosc γ hγ0 hγ.2.2 M hM hrot] with ω h1 h2 hω ξ
    refine abs_sub_le_of_frequently hcD ?_ hν (h1 0 ξ).1 ((h2 ξ c _ hcD).comp hν)
      (hω.mono fun n hn ↦ not_not.1 hn)
    rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
    refine Metric.ball_subset_ball ?_
    gcongr
    · norm_num
    · norm_num
  have hmono : Monotone fun N : ℕ ↦ ⋂ n ∈ Set.Ici N, B n := fun N N' hN ↦
    Set.biInter_subset_biInter_left (Set.Ici_subset_Ici.2 hN)
  calc _ ≤ M.P.toMeasure (⋃ N : ℕ, ⋂ n ∈ Set.Ici N, B n) := by
        refine measure_mono_ae ?_
        filter_upwards [hsub] with ω hω hbad
        have h := mt hω hbad
        rw [not_frequently] at h
        obtain ⟨N, hN⟩ := eventually_atTop.1 h
        exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ not_not.1 (hN n hn)⟩
    _ = ⨆ N : ℕ, M.P.toMeasure (⋂ n ∈ Set.Ici N, B n) := hmono.measure_iUnion
    _ ≤ q := iSup_le fun N ↦ (measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.2 le_rfl))).trans (hB N)

end ScalarMultifractal.Levels.Surfaces

namespace ScalarMultifractal

noncomputable section

open Levels.Surfaces

/-- **Lemma 7.3 (oscillation in a cell).** `γ_osc` and `C` depend only on the data. For every law, almost surely, for every
compact `K ⊂ D`, for all large `m`, every cell `I = 3^{-m} y + □_{-m}` with centre in `K` and every unit `ξ`, `u_ξ ∈ L²(27I)`
and `osc_{9I} u_ξ ≤ m^C ‖u_ξ - (u_ξ)_{27I}‖_{L̲²(27I)}`, where `9I`, `27I` are the cubes of scales `2 - m`, `3 - m` with the
centre of `I`. -/
theorem oscillation_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γosc C : ℝ, 0 < γosc ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γosc →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ᶠ m : ℕ in atTop, ∀ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K →
          ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            let u : Vec d → ℝ := inviscidSolution 0 ξ ω
            let c : Vec d := latticePt (-(m : ℤ)) y
            MemLp u 2 (volume.restrict (cube c (3 - (m : ℤ)))) ∧
            Metric.ediam (u '' cube c (2 - (m : ℤ))) ≤
              ENNReal.ofReal ((m : ℝ) ^ C *
                Algsuperdiff.Section4.Support.normalizedL2On (cube c (3 - (m : ℤ)))
                  (fun x ↦ u x - volumeAverage (cube c (3 - (m : ℤ))) u)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₀, C, hγ₀, hC, H⟩ := exists_measure_not_inviscid_bound_le d hd hcstar.1
  obtain ⟨A, hA⟩ := exists_eventually_total_le (d := d) (by omega)
  refine ⟨γ₀, C + 1, hγ₀, by positivity, fun γ hγ0 hγ M hM hrot ↦ ?_⟩
  have key : ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ m : ℕ in atTop, ω ∉ {ω | ∃ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ cube 0 0 ∧
      cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ)) ⊆ cube 0 0 ∧ ¬ InviscidCellBound C m (latticePt (-(m : ℤ)) y) ω} := by
    refine Common.qicommon_ae_eventually_notMem_exp M.P.toMeasure one_pos A ?_
    filter_upwards [H, hA, eventually_ge_atTop 1] with m H hA hm1
    obtain ⟨F, hF, hcard⟩ := exists_finset_latticePt (0 : Vec d) (-(m : ℤ)) (s := 1)
      (by simpa only [zpow_add₀ (three_ne_zero (α := ℝ)), zpow_one, mul_comm] using
        zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : -(m : ℤ) + 1 ≤ 0))
    set q := (m + 6000 * d * (m + 1)) * (486000 * d * (m + 1)) ^ d * Real.exp (-((m : ℝ) ^ 2)) +
      (((m : ℝ) + 1) ^ (-2 : ℝ)) ^ m with hq
    have hq0 : 0 ≤ q := by positivity
    classical
    calc _ ≤ M.P.toMeasure (⋃ y ∈ F.filter fun y ↦ cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ)) ⊆ cube 0 0,
          {ω | ¬ InviscidCellBound C m (latticePt (-(m : ℤ)) y) ω}) := by
          refine measure_mono fun ω hω ↦ ?_
          obtain ⟨y, hy, hyD, hbad⟩ := hω
          refine Set.mem_iUnion₂.2 ⟨y, Finset.mem_filter.2 ⟨hF y ?_, hyD⟩, hbad⟩
          rw [Dimension.cube_eq_ball, zpow_zero, Metric.mem_ball, dist_eq_norm] at hy
          linarith
      _ ≤ ∑ y ∈ F.filter fun y ↦ cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ)) ⊆ cube 0 0, ENNReal.ofReal q :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y hy ↦
            H γ M hM hrot hγ0 hγ _ (Finset.mem_filter.1 hy).2)
      _ ≤ ENNReal.ofReal (F.card * q) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          gcongr
          exact Finset.filter_subset _ _
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard hq0).trans hA)
  filter_upwards [key] with ω hω K hK hKD
  obtain ⟨n₀, hn₀⟩ := Cells.exists_scale_closure_cube_subset hK (cube_isDomain (0 : Vec d) 0).1 hKD 3
  filter_upwards [hω, eventually_ge_atTop (max 2 (-n₀).toNat)] with m hm hm' y hy ξ _
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm'
  have hmn : -(m : ℤ) ≤ n₀ := by have := (le_max_right _ _).trans hm'; omega
  intro u c
  have hcD : cube c (3 - (m : ℤ)) ⊆ cube 0 0 := by
    have h := hn₀ _ hmn c ⟨c, subset_closure (by
      rw [Dimension.cube_eq_ball]
      exact Metric.mem_ball_self (by positivity)), hy⟩
    rw [show (3 : ℤ) - m = -(m : ℤ) + (3 : ℕ) by push_cast; ring]
    exact subset_closure.trans h
  have hgood : InviscidCellBound C m c ω := by
    by_contra hbad
    exact hm ⟨y, hKD hy, hcD, hbad⟩
  refine ⟨exosc_memLp_of_continuous (cube_isDomain c _).1.measurableSet (cube_isDomain c _).2.1
    (continuous_inviscidSolution 0 ξ ω), Metric.ediam_le ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ((hgood ξ x hx x' hx').trans (mul_le_mul_of_nonneg_right ?_ (normalizedL2On_nonneg _ _)))
  rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
  gcongr

end

end ScalarMultifractal
