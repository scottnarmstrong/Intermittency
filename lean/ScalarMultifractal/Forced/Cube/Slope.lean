module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Ext.Readout.Excess
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Forced.Cube.Chain
import ScalarMultifractal.Forced.Cube.Cutoff

/-! # Slope and excess with a load (Lemma 13.3)

Source: `sections/14-forced.tex:78-88`, for the field with a finite top `m`. On the good cell
`I = x + □_l` (`LowTopErrors`: `e(x + □_r; m'') ≤ ε₂` for `r ∈ [l+2, l+2+b]`, `m'' ≥ r`), with
`V_I = x + □_L`, `L = l+2+b`, `W_I = x + □_{l+2}`, let `φ` solve `-∇·a_m∇φ = ∇·F` on `V_I` with a
load of size `δ_r(x + □_r; F) ≤ Φ` for `r ∈ [l+2, L]`. The first bound is Lemma 13.2(b), (d) on
`V_I`; the bounds of the slope and of the excess on `W_I` come from the one-step decay AZ (5.4) with
the load, iterated by `foCube_chain` with `T = M_* = M(V_I; φ) + ε₂⁻¹ Φ`.

The paper also assumes `3^{γ b} ≤ 2`. It is not needed: the first bound uses only
`σ̄_{l+2} ≤ 2 σ̄_L`, which holds for all `b`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- **AZ (5.4) with a load** on `x + □_r`, in real numbers: if `δ_r(x + □_r; g) ≤ Φ` and
`e(x + □_r; m) ≤ ε₂ ≤ ε`, then
`E(u, x + □_{r-k}) ≤ 3^{-k/4} E(u, x + □_r) + C' (ε₂ |∇ℓ(u, x + □_r)| + Φ)`. -/
theorem foCube_step (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε C' : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ C' ∧
      ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) {r m : ℤ}, r ≤ m →
      ∀ ε₂ : ℝ, ε₂ ≤ ε → pathError M.nu (sigmaBar M) ∅ 1 ω x r m ≤ ε₂ →
      ∀ g : Vec d → Vec d, MemVectorL2 (cube x r) g →
      ∀ Φ : ℝ, 0 ≤ Φ → sizeDelta (sigmaBar M) r (cube x r) g ≤ ENNReal.ofReal Φ →
      ∀ u : H1Function (cube x r), IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x r) u g →
      ∀ (a : ℝ) (ξ : Vec d), IsAffineMinimizer (cube x r) u.toFun a ξ →
        affineExcessScaled (r - k) (cube x (r - k)) u.toFun ≤
          (3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcessScaled r (cube x r) u.toFun +
            C' * (ε₂ * vecNorm ξ + Φ) := by
  obtain ⟨k, ε, C', hk, hε, hC', H⟩ := Readout.exists_pathError_excess_oneStep d
  refine ⟨k, ε, C', hk, hε, hC', fun M ω x r m hrm ε₂ hε₂ he g hg Φ hΦ hload u hu a ξ hmin ↦ ?_⟩
  have h := H M ∅ (one_mem _) ω x hrm
  dsimp only at h
  rw [pathCentre_empty, compare_rotCube_one, compare_rotCube_one] at h
  have h1 := h g hg u hu a ξ hmin (he.trans hε₂)
  have hξ : slopeMagnitude ξ = vecNorm ξ := by
    rw [slopeMagnitude, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  have hE : 0 ≤ (3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcessScaled r (cube x r) u.toFun :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _))
  have hε0 : 0 ≤ ε₂ := (homogErrorS_nonneg (by norm_num) ..).trans he
  have hR : 0 ≤ ε₂ * vecNorm ξ := mul_nonneg hε0 (vecNorm_nonneg ξ)
  rw [TwoLevel.chainA_affineExcess_cube, TwoLevel.chainA_affineExcess_cube, hξ] at h1
  replace h1 := h1.trans (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right he (vecNorm_nonneg ξ))) hload)))
  rwa [← ENNReal.ofReal_add hR hΦ, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add hE (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1

/-- **Lemma 13.3, slope and excess with a load**, for the field with top `m` and any load. The
constants `k`, `ε`, `C_exc`, `C_s` depend on `d` only; `γ₀` depends on `d` and `c_*`. -/
theorem foCube_slope (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε Cexc Cs : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧ 1 ≤ Cs ∧
      ∀ {cstar : ℝ}, 0 < cstar → ∃ γ0 : ℝ, 0 < γ0 ∧
      ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ0 →
      ∀ (b : ℕ) (ε₂ : ℝ), k + 4 ≤ b → ε₂ ∈ Set.Ioc 0 ε → Cexc * b * ε₂ ≤ 1 →
      ∀ (ω : ℤ → ShellField d) (l m : ℤ) (z : Fin d → ℤ), l + 2 + b ≤ m →
        LowTopErrors M ω ε₂ b l z →
      let x := latticePt l z
      let L := l + 2 + (b : ℤ)
      ∀ (φ : H1Function (cube x L)) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 (cube x L) F →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x L) φ F →
      (∀ r ∈ Finset.Icc (l + 2) L, sizeDelta (sigmaBar M) r (cube x r) F ≤ ENNReal.ofReal Φ) →
      let Mst := cubeOscillation (cube x L) L φ.toFun + ε₂⁻¹ * Φ
      sigmaBar M (l + 2) * cubeOscillation (cube x L) L φ.toFun ^ 2 ≤
          Cs * (volumeAverage (cube x L) (fun y ↦ M.nu * vecNormSq (φ.grad y)) +
            sigmaBar M (l + 2) * Φ ^ 2) ∧
      (∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) φ.toFun c ζ → vecNorm ζ ≤
        Cs * Mst) ∧
      affineExcessScaled (l + 2) (cube x (l + 2)) φ.toFun ≤
        Cs * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) * Mst := by
  obtain ⟨k, ε, C', hk, hε, hC', Hstep⟩ := foCube_step d
  obtain ⟨Co, hCo, Hosc⟩ := loadedCube_osc_energy d
  obtain ⟨Cch, hCch, Hch⟩ := foCube_chain d k (by lia) ((3 : ℝ) ^ (-(1 / 4) : ℝ))
    (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hpow (n : ℕ) : ((3 : ℝ) ^ (-(1 / 4) : ℝ)) ^ n = (3 : ℝ) ^ (-((n : ℝ) / 4)) := by
    rw [← Real.rpow_mul_natCast three_pos.le]
    ring_nf
  simp only [hpow] at Hch
  have hCC : 1 ≤ Cch * C' := one_le_mul_of_one_le_of_one_le hCch hC'
  refine ⟨k, ε, Cch * C', 2 * Co + Cch * C', hk, hε, hCC, by linarith only [hCo, hCC],
    fun hcstar ↦ ?_⟩
  obtain ⟨_, γ0, _, hγ0, Hσ⟩ := Root.sigmaBar_root_bounds d hcstar
  refine ⟨γ0, hγ0, ?_⟩
  intro γ M hM hγ b ε₂ _ hε₂ hsmall ω l m z hLm ht x L φ F Φ hΦ hF hφ hload Mst
  have hlL : l + 2 ≤ L := by lia
  have hL : L ∈ Finset.Icc (l + 2) L := Finset.mem_Icc.2 ⟨hlL, le_rfl⟩
  have hE : 0 ≤ volumeAverage (cube x L) fun y ↦ M.nu * vecNormSq (φ.grad y) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  have hσ (j : ℤ) : 0 < sigmaBar M j := (Annealed.sigmaBar M j).2
  have hO : 0 ≤ cubeOscillation (cube x L) L φ.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have hε0 := hε₂.1
  have hMst : 0 ≤ Mst := add_nonneg hO (by positivity)
  constructor
  · -- Lemma 13.2 on `V_I`, and `σ̄_{l+2} ≤ 2 σ̄_L`
    have ⟨h, _⟩ := Hosc M ω x (r := L) hLm ((ht L hL m hLm).trans (hε₂.2.trans hε.2)) φ F hF hφ Φ hΦ
      (hload L hL)
    have h2 : sigmaBar M (l + 2) ≤ 2 * sigmaBar M L :=
      (Hσ M hM.2.1 (hM.1 ▸ hγ) (l + 2) L hlL).2.1
    set O := cubeOscillation (cube x L) L φ.toFun
    set E := volumeAverage (cube x L) fun y ↦ M.nu * vecNormSq (φ.grad y)
    have h3 : O ^ 2 ≤ Co * ((sigmaBar M L)⁻¹ * E + Φ ^ 2) := by
      refine le_of_mul_le_mul_left (h.trans_eq ?_) (hσ L)
      field_simp [(hσ L).ne']
    have h4 : sigmaBar M (l + 2) * (sigmaBar M L)⁻¹ ≤ 2 := (mul_inv_le_iff₀ (hσ L)).2 h2
    have h5 := mul_le_mul_of_nonneg_right h4 hE
    have h6 : 0 ≤ sigmaBar M (l + 2) * Φ ^ 2 := mul_nonneg (hσ _).le (sq_nonneg _)
    calc _ ≤ sigmaBar M (l + 2) * (Co * ((sigmaBar M L)⁻¹ * E + Φ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (hσ _).le
      _ = Co * (sigmaBar M (l + 2) * (sigmaBar M L)⁻¹ * E + sigmaBar M (l + 2) * Φ ^ 2) := by ring
      _ ≤ Co * (2 * (E + sigmaBar M (l + 2) * Φ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h5, h6]) (by linarith only [hCo])
      _ = 2 * Co * (E + sigmaBar M (l + 2) * Φ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCC]) (add_nonneg hE h6)
  -- the chain of cubes, for any closest affine function on `W_I`
  have hsub {r : ℤ} (hr : r ≤ L) := TwoLevel.chainA_cube_subset x hr
  have hmem {r : ℤ} (hr : r ≤ L) : MemLp φ.toFun 2 (volume.restrict (cube x r)) :=
    φ.memL2.mono_measure (Measure.restrict_mono (hsub hr) le_rfl)
  have hfit {r : ℤ} (hr : r ≤ L) :=
    TwoLevel.affineMinimizer_toLp (TwoLevel.isBox_cube x r).affineDomain (hmem hr)
  have key (c : ℝ) (ζ : Vec d) (hζ : IsAffineMinimizer (cube x (l + 2)) φ.toFun c ζ) :
      vecNorm ζ ≤ Cch * Mst ∧ affineExcessScaled (l + 2) (cube x (l + 2)) φ.toFun ≤
        Cch * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + C' * ε₂) * Mst := by
    have hex (r : ℤ) (hr : r ∈ Finset.Icc (l + 2) L) : ∃ p : ℝ × Vec d,
        IsAffineMinimizer (cube x r) φ.toFun p.1 p.2 ∧ (r = l + 2 → p = (c, ζ)) := by
      by_cases h : r = l + 2
      · exact ⟨(c, ζ), h ▸ hζ, fun _ ↦ rfl⟩
      · obtain ⟨a, ha⟩ := hfit (Finset.mem_Icc.1 hr).2
        exact ⟨(a, _), ha, fun h' ↦ absurd h' h⟩
    choose! p hp hpl using hex
    have hl : l + 2 ∈ Finset.Icc (l + 2) L := Finset.mem_Icc.2 ⟨le_rfl, hlL⟩
    have h := Hch x (l + 2) b φ.toFun φ.memL2 (fun r ↦ (p r).1) (fun r ↦ (p r).2) hp (C' * ε₂) Mst
      (by positivity) (by linarith only [hsmall]) (le_add_of_nonneg_right (by positivity))
      (fun r hr ↦ ?_)
    · have h1 := h.1 _ hl
      simp only [hpl _ hl rfl] at h1
      have h2 : 0 ≤ cubeOscillation (cube x (l + 2)) (l + 2) φ.toFun :=
        mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
      exact ⟨by linarith only [h1, h2], h.2⟩
    · obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
      have hr' : r ∈ Finset.Icc (l + 2) L :=
        Finset.mem_Icc.2 ⟨(le_add_of_nonneg_right (Int.natCast_nonneg k)).trans hr1, hr2⟩
      have hopen := (compare_cube_domain x r).1.isOpen
      refine (Hstep M ω x (hr2.trans hLm) ε₂ hε₂.2 (ht r hr' m (hr2.trans hLm)) F
        (hF.mono_measure (Measure.restrict_mono (hsub hr2) le_rfl)) Φ hΦ (hload r hr')
        (φ.restrict hopen (hsub hr2)) (isDivFormWeakSolutionOn_restrict hopen (hsub hr2) hφ)
        _ _ (hp r hr')).trans (add_le_add le_rfl ?_)
      have hΦ' : Φ ≤ ε₂ * Mst := by
        rw [mul_add, mul_inv_cancel_left₀ hε0.ne']
        exact le_add_of_nonneg_left (mul_nonneg hε0.le hO)
      calc _ ≤ C' * (ε₂ * vecNorm (p r).2 + ε₂ * Mst) := by gcongr
        _ = _ := by ring
  have hc : Cch ≤ 2 * Co + Cch * C' := by
    linarith only [hCo, le_mul_of_one_le_right (by linarith only [hCch] : 0 ≤ Cch) hC']
  refine ⟨fun c ζ hζ ↦ (key c ζ hζ).1.trans (mul_le_mul_of_nonneg_right hc hMst), ?_⟩
  obtain ⟨a, ha⟩ := hfit hlL
  refine (key a _ ha).2.trans (mul_le_mul_of_nonneg_right ?_ hMst)
  have h3 : (0 : ℝ) ≤ 3 ^ (-((b : ℝ) / 4)) := by positivity
  calc _ ≤ Cch * (C' * (3 : ℝ) ^ (-((b : ℝ) / 4)) + C' * ε₂) := by
        gcongr
        exact le_mul_of_one_le_left h3 hC'
    _ = Cch * C' * ((3 : ℝ) ^ (-((b : ℝ) / 4)) + ε₂) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCo]) (add_nonneg h3 hε0.le)

end ScalarMultifractal.Forced
