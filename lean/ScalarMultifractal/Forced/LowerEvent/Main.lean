module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Balance.LpLim.Cauchy
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
import QuenchedIntermittency.Lower.Cells.Index
import ScalarMultifractal.Forced.LowerEvent.Truncated
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Trunc.Main

/-! # The lower bound for the forced scalar on one event (Lemma 13.5(a))

Source: `sections/14-forced.tex:120-126, 134-158`. For the field with all shells: `G` is the event
that the events `G_K` of `viscousResolvent_truncateShells_lowerBound` hold for infinitely many `K`.
Its complement has the same bound, and on it the resolvents for the shells up to `K` converge to the
resolvent, with the energy of `U` and the averages of the gradient. The cube is
`U = 3^{m'} y + □_{m'}`; the printed centres `x_U ∈ 3^{m'-2} ℤ^d` follow by a translation of the
sample. The sample `ω` is the one whose stream enters the equation, that is, the reversed shells of
the paper, which have the same law. -/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- The moments of the cell averages converge if the gradients converge in `L²(ℝ^d)`. -/
private theorem tendsto_cellAvg_volumeAverageVec {d : ℕ} {n m : ℤ} (hnm : n ≤ m) (y : Fin d → ℤ)
    {p : ℝ} (hp : 0 ≤ p)
    {v : ℤ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    {v₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))} (hv : Tendsto v atTop (𝓝 v₀))
      :
    Tendsto (fun K ↦ cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m y) m} fun z ↦
        vecNorm (volumeAverageVec (cube (latticePt n z) n) fun x ↦ WithLp.ofLp (v K x)) ^ p) atTop
      (𝓝 (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m y) m} fun z ↦
        vecNorm (volumeAverageVec (cube (latticePt n z) n) fun x ↦ WithLp.ofLp (v₀ x)) ^ p)) := by
  have hfin : {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m y) m}.Finite :=
    lowCellsOf_finite hnm y
  have := hfin.to_subtype
  have := Fintype.ofFinite {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m y) m}
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine (tendsto_finsetSum _ fun z _ ↦ Tendsto.rpow_const ?_ (.inr hp)).div_const _
  exact (ShellQuadrupole.continuous_vecNorm.tendsto _).comp
    (tendsto_volumeAverageVec_of_tendsto_L2 hv (measurableSet_cube _ _)
    (volume_cube_lt_top _ _).ne)

/-- **Lemma 13.5(a) (lower bound for the forced scalar).** The constants depend only on `d, c_*, κ`;
the threshold `k₁` only on these and on `γ, m', η, λ` and the bounds `c_f ≥ ‖f‖_∞`, `c₂ ≥ ‖f‖₂`. For
`k₁ ≤ k ≤ m' - n - k_in` there is an event `G`, the same for all such `f`, with
`P[Gᶜ] ≤ C₁ e^{-c₀ k}`, on which `∫_U ν|∇θ^ν|² ≥ η` implies (e.fo.low). -/
theorem viscousResolvent_lowerBound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ c₂ C₁ C₆ γ0 : ℝ) (k₀ : ℕ), 0 < cflat ∧ 0 < c₀ ∧ 0 < c₂ ∧ 1 ≤ C₁ ∧ 1 ≤ C₆ ∧
      0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ (m' : ℤ) (η lam cf c2 : ℝ), 0 < η → 0 < lam →
    ∃ k₁ : ℕ, k₀ ≤ k₁ ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    let kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / blockLength κ γ → ∀ (y : Fin d → ℤ)
      (k : ℤ) (_ : (k₁ : ℤ) ≤ k) (_ : k ≤ m' - n - kin) (hkn : n + 2 ≤ m' - k + 2),
    ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
      ∀ ω ∈ G, ∀ (hω : ω ∈ OmegaReg d γ) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
        (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        (∀ᵐ x, |f x| ≤ cf) → ‖f‖ ≤ c2 →
        isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ⟨M.nu, M.nu_pos⟩ lam f u →
        η ≤ (∫ x in cube (latticePt m' y) m', M.nu * ‖u.2 x‖ ^ 2) →
        ∀ e' : Vec d, vecNorm e' = 1 →
        ENNReal.ofReal (c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2)) *
            structureFn M e' p (m' - k + 2) n hkn ≤
          ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'} fun z ↦
            vecNorm (volumeAverageVec (cube (latticePt n z) n) fun x ↦ WithLp.ofLp (u.2 x)) ^
              p) := by
  obtain ⟨cflat, c₀, c₂, C₁, C₆, γ0, k₀, hcf, hc₀, hc₂, hC₁, hC₆, hγ0, hγ0', H⟩ :=
    viscousResolvent_truncateShells_lowerBound d hd cstar hcstar κ hκ
  refine ⟨cflat, c₀, c₂ * Real.sqrt (1 / 2), C₁, C₆, γ0, k₀, hcf, hc₀, by positivity, hC₁, hC₆,
    hγ0, hγ0', ?_⟩
  intro γ hγ hγγ m' η lam cf c2 hη hlam
  obtain ⟨k₁, hk₁, H⟩ := H γ hγ hγγ m' (η / 2) lam cf c2 (half_pos hη) hlam
  refine ⟨k₁, hk₁, ?_⟩
  intro M hM hR p hp hpc kin n hn y k hk hkmax hkn
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  choose! G hG HG using H M hM hR p hp hpc n hn y k hk hkmax hkn
  refine ⟨{ω | ∃ᶠ K : ℤ in atTop, ω ∈ G K}, ?_, fun ω hωG hω f u hf hf2 hu hηu e' he' ↦ ?_⟩
  · have hT : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine (measure_mono fun ω hω ↦ ?_).trans (ivbal_measure_liminf_le (S := fun N : ℕ ↦ (G N)ᶜ)
      (n₀ := (m' + 1).toNat) fun N hN ↦ hG N (by omega))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (not_frequently.1 hω))
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 hN⟩
  · choose w hw using fun K : ℤ ↦ (existsUnique_viscousResolvent hd hγ
      ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ⟨M.nu, M.nu_pos⟩ hlam f).exists
    have hlim : Tendsto (fun K ↦ (w K).2) atTop (𝓝 u.2) := (continuous_snd.tendsto u).comp
      (tendsto_viscousResolvent_truncateShells hd hγ hω ⟨M.nu, M.nu_pos⟩ hlam f u hu w hw)
    have hen :=
      (tendsto_setIntegral_norm_sq_of_tendsto_L2 hlim (cube (latticePt m' y) m')).const_mul M.nu
    simp only [← integral_const_mul] at hen
    have hev := (hen.eventually_const_le ((half_lt_self hη).trans_le hηu)).and
      (eventually_ge_atTop (m' + 1))
    have hconst : (c₂ * Real.sqrt (1 / 2)) ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η)
      ^ (p / 2) =
        c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * (η / 2)) ^ (p / 2) := by
      have h : Real.sqrt (1 / 2) ^ p = (1 / 2 : ℝ) ^ (p / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [Real.mul_rpow hc₂.le (Real.sqrt_nonneg _), h, mul_assoc,
        ← Real.mul_rpow (by norm_num) (by positivity)]
      ring_nf
    rw [hconst]
    exact ge_of_tendsto_of_frequently
      ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_cellAvg_volumeAverageVec (by omega)
        y hp0 hlim))
      ((hωG.and_eventually hev).mono fun K hK ↦
        HG K hK.2.2 ω hK.1 hω f (w K) hf hf2 (hw K) hK.2.1 e' he')

end ScalarMultifractal.Forced
