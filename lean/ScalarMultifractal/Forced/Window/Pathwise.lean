module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Weighted.Defs.Homogeneity
import IntermittentField.Exponents.Oscillation.Pow
import IntermittentField.Ext.Local.Poincare
import IntermittentField.Inviscid.PreA.HolderData
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import ScalarMultifractal.Forced.Resolvent.LoadSize
import ScalarMultifractal.Forced.Trunc.Main

/-!
# Window moments of the viscous resolvent, for one sample (Lemma 13.4)

Source: `sections/14-forced.tex:92-104`. On the cube `W = x + □_l` of a window the viscous resolvent
`θ^{ν,K}` for the shells up to `K ≥ l`, with its load, is an admissible pair for the cutoff field
`a_K`, of normalized size at most `Φ⁺_l = 3^{-l} λ⁻¹ c + C_δ C_F √γ 3^{(1-γ)l} c` if `|f| ≤ c`. So
its cell moments are at most `(Φ⁺_l)^p S^♭_{w,∞}`, and `K → ∞` gives the same bound for `θ^ν`. The
printed proof solves instead a Dirichlet problem on `W` for each top.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
  LagrangianIntermittency
open QuenchedIntermittency.Moments SpontaneousStochasticity
  SpontaneousStochasticity.Interfaces.Energyform
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The bound for `θ^{ν,K}`, the resolvent for the shells up to `K ≥ l`, in one direction `e'`. -/
private theorem truncated_windowCellMoment_le (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ CF γ₀ : ℝ, 0 < CF ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))), (∀ᵐ x, |f x| ≤ c) →
    ∀ (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (w : Window d) (K : ℤ),
    w.rot = 1 → w.scale ≤ K → isWholeSpaceWeakResolvent hγ
      ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ⟨M.nu, M.nu_pos⟩ lam f u →
    ∀ {Cδ : ℝ}, 0 ≤ Cδ → ∀ {p : ℝ}, 0 < p → ∀ {n : ℤ}, n + 2 ≤ w.scale → ∀ {e' : Vec d}, e' ≠ 0 →
      ENNReal.ofReal (windowCellMoment n e' p w fun x ↦ WithLp.ofLp (u.2 x)) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-w.scale) * (lam⁻¹ * c) +
          Cδ * (CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (w.scale : ℝ)) * c)) ^ p *
          maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu K ω) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, H⟩ := viscousResolvent_truncateShells_local hd
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hdiff⟩ := hdiff cstar hcstar
  refine ⟨3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * C, γ₀, by positivity, hγ₀.1, ?_⟩
  intro γ M hM hγ0 hγ ω hω lam c hlam hc f hf u w K hw hK hu Cδ hCδ p hp n hn e' he'
  obtain ⟨U, F, hU, hUg, hF, hweak, hhol⟩ := H hγ hω ⟨M.nu, M.nu_pos⟩ hlam hc K f u hu hf
    w.centre w.scale
  have hcar : w.carrier = cube w.centre w.scale := by
    rw [Window.carrier, hw]
    exact compare_rotCube_one _ _
  have hdom := isDomain_window w
  have hae {q : Vec d → Prop} (h : ∀ᵐ x ∂volume.restrict (cube w.centre w.scale), q x) :
      ∀ᵐ x ∂volume.restrict w.carrier, q x := by rwa [hcar]
  let V := U.restrict hdom.1 hcar.le
  have hadm : IsAdmissiblePair w (coeffField M.nu K ω) V F :=
    ⟨by rwa [hcar], isDivFormWeakSolutionOn_restrict hdom.1 hcar.le hweak⟩
  have hbound : ∀ᵐ x ∂volume.restrict w.carrier, |V.toFun x| ≤ lam⁻¹ * c := by
    filter_upwards [hae hU,
      ae_restrict_of_ae ((viscousResolvent_bounds hd hγ _ _ hlam f u hu).2.2 c hf)] with x h1 h2
    change |U.toFun x| ≤ _
    rwa [h1]
  have hosc : cubeOscillation w.carrier w.scale V.toFun ≤ (3 : ℝ) ^ (-w.scale) * (lam⁻¹ * c) := by
    have hv : 0 < volume w.carrier := hdom.1.measure_pos volume hdom.2.2
    exact mul_le_mul_of_nonneg_left (ivpre_oscillation_le_sup hv hdom.2.1.measure_lt_top.ne V.memL2
      (by positivity) hbound) (by positivity)
  have hsize : sizeDelta (sigmaBar M) w.scale w.carrier F ≤
      ENNReal.ofReal (3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * C * Real.sqrt γ *
        (3 : ℝ) ^ ((1 - γ) * (w.scale : ℝ)) * c) := by
    rw [hcar]
    refine (sizeDelta_le_of_holder (K := 3 / 2 * cstar ^ (-(1 / 2 : ℝ))) hγ.2
      (by positivity) hC hc le_rfl (Annealed.sigmaBar M _).2 ?_
      .rfl hhol).trans_eq (congrArg _ (by ring))
    rw [Real.rpow_neg zero_le_three]
    exact (le_mul_inv_iff₀ (by positivity)).2 ((hdiff γ M hM).2 hγ0 w.scale w.scale le_rfl).2.2
  have hN : normalizedSize (sigmaBar M) Cδ w.scale w.carrier V.toFun F ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-w.scale) * (lam⁻¹ * c) + Cδ *
        (3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * C *
        Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (w.scale : ℝ)) * c)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hCδ]
    exact add_le_add (ENNReal.ofReal_le_ofReal hosc) (mul_le_mul' le_rfl hsize)
  rw [← windowCellMoment_congr_ae hn e' p (hae hUg)]
  exact (ofReal_windowCellMoment_le_maximalObservable (sigmaBar M) Cδ he' hp hn
    (coeffField_isUniformlyElliptic M.nu_pos K ω hdom.2.1) hadm).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hN hp.le) le_rfl)

/-- **Window moments for one sample.** On a window `w` of scale `l ≥ n + 2` without rotation, the
average of `|(∇θ^ν)_Q|^p` over the cells of scale `n` of the inner cube is at most
`(d Φ⁺_l)^p ∑_a S^♭_{w,∞}[e_a]`, with `S^♭_{w,∞} = sup_{l' ≥ l} S*_w(a_{l'})`. Here `v` is a
continuous version of `θ^ν` and `|f| ≤ c`. -/
theorem viscousResolvent_window_moment_le (d : ℕ) (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ CF γ₀ : ℝ, 0 < CF ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))), (∀ᵐ x, |f x| ≤ c) →
    ∀ (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ j ⟨M.nu, M.nu_pos⟩ lam f u →
    ∀ v : Vec d → ℝ, Continuous v → u.1 =ᵐ[volume] v → ∀ w : Window d, w.rot = 1 →
    ∀ {Cδ : ℝ}, 0 ≤ Cδ → ∀ {p : ℝ}, 1 ≤ p → ∀ {n : ℤ}, n + 2 ≤ w.scale →
      ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube w.centre (w.scale - 2)}
          fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n v) ^ p) ≤
        ENNReal.ofReal ((d * ((3 : ℝ) ^ (-w.scale) * (lam⁻¹ * c) +
          Cδ * (CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (w.scale : ℝ)) * c))) ^ p) *
          ∑ a : Fin d, ⨆ (l : ℤ) (_ : w.scale ≤ l),
            maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p w (coeffField M.nu l j.1) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨CF, γ₀, hCF, hγ₀, H⟩ := truncated_windowCellMoment_le d hd hcstar
  refine ⟨CF, γ₀, hCF, hγ₀, ?_⟩
  intro γ M hM hγ0 hγ j lam c hlam hc f hf u hu v hv huv w hw Cδ hCδ p hp n hn
  have hp0 : 0 < p := one_pos.trans_le hp
  have hfin := finite_cellIndex_window (d := d) (show n ≤ w.scale - 2 by omega)
  set Φ := (3 : ℝ) ^ (-w.scale) * (lam⁻¹ * c) + Cδ *
    (CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (w.scale : ℝ)) * c)
  have hΦ : 0 ≤ Φ := by positivity
  set S : Fin d → ℝ≥0∞ := fun a ↦ ⨆ (l : ℤ) (_ : w.scale ≤ l),
    maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p w (coeffField M.nu l j.1)
  set G : Vec d → Vec d := fun x ↦ WithLp.ofLp (u.2 x)
  -- the limit `K → ∞` in one direction
  have hdir (a : Fin d) : ENNReal.ofReal (windowCellMoment n (Pi.single a 1) p w G) ≤
    ENNReal.ofReal Φ ^ p * S a := by
    choose W hW using fun K : ℤ ↦ (existsUnique_viscousResolvent hd hγ
      ⟨truncateShells K j.1, truncateShells_mem_omegaReg K j.2⟩ ⟨M.nu, M.nu_pos⟩ hlam f).exists
    have hlim := tendsto_viscousResolvent_truncateShells hd hγ j.2 ⟨M.nu, M.nu_pos⟩ hlam f u hu W hW
    have hcell : Tendsto (fun K ↦ windowCellMoment n (Pi.single a 1) p w fun x ↦
      WithLp.ofLp ((W K).2 x)) atTop
        (𝓝 (windowCellMoment n (Pi.single a 1) p w G)) := by
      simp only [windowCellMoment, finsum_mem_eq_finite_toFinset_sum _ hfin]
      refine (tendsto_finsetSum _ fun z _ ↦ ?_).div_const _
      have hQ := rotCube_isDomain w.rot.2 (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n
      have h := tendsto_volumeAverageVec_of_tendsto_L2 ((continuous_snd.tendsto _).comp hlim)
        hQ.1.measurableSet
        hQ.2.1.measure_lt_top.ne
      refine Tendsto.rpow_const (Tendsto.abs ?_) (.inr hp0.le)
      simp only [vecDot]
      exact tendsto_finsetSum _ fun i _ ↦ (tendsto_pi_nhds.1 h i).const_mul _
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hcell)
      ((eventually_ge_atTop w.scale).mono fun K hK ↦ ?_)
    exact (H M hM hγ0 hγ j.2 hlam hc f hf (W K) w K hw hK (hW K) hCδ hp0 hn (by simp)).trans
      (mul_le_mul' le_rfl (le_iSup₂ (f := fun (l : ℤ) (_ : w.scale ≤ l) ↦
        maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p w (coeffField M.nu l j.1)) K hK))
  -- the sum over the directions
  obtain ⟨z₀, hz₀⟩ := qiwinB2_centre_lattice w hn
  have hrot : (w.rot : Mat d) = 1 := by rw [hw]; rfl
  obtain ⟨w₁, hw₁, hw₂⟩ := exists_h1Function_viscousResolvent hu
  have hface (z : Fin d → ℤ) : cubeFaceGrad (latticePt n (z + z₀)) n v =
      volumeAverageVec (cube (w.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) G := by
    rw [exlocal_faceGrad_eq _ n (w₁.restrict (cube_isDomain _ n).1 (Set.subset_univ _)) hv,
      qiwinB2_latticePt_add w hz₀]
    · exact congrArg _ hw₂
    · exact ae_restrict_of_ae ((Filter.EventuallyEq.of_eq hw₁).trans huv)
  have hreal : cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube w.centre (w.scale - 2)}
      (fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n v) ^ p) ≤
        (d : ℝ) ^ (p - 1) * ∑ a, windowCellMoment n (Pi.single a 1) p w G := by
    rw [qiwinB2_cellAvg_eq w hz₀ fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n v) ^ p]
    simp only [windowCellMoment, finsum_mem_eq_finite_toFinset_sum _ hfin, hface, hrot,
      compare_rotCube_one]
    rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ ↦ ?_) (Nat.cast_nonneg _)
    refine (exosc_vecNorm_rpow_le _ hp).trans_eq (congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_))
    rw [show matVecMul (1 : Mat d) (Pi.single a 1) = Pi.single a 1 from Matrix.one_mulVec _,
      vecDot_comm,
      vecDot_single_right]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    windowCellMoment_nonneg _ _ _ _ _]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ hdir a)).trans ?_
  rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hΦ hp0.le,
    ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow (by positivity) hΦ]
  gcongr
  linarith only

end ScalarMultifractal.Forced
