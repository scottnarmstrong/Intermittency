module

import AnomalousScaling.LocalStability.Collar.LowOrder
public import AnomalousScaling.LocalStability.Collar.Expansion
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.LocalStability.Energies.Factors

/-!
# The near factors

AZ `sections/12-local-stability.tex:410-414`, display `(e.loc.nearfactors)`: for a Whitney
cube `Q` of scale `L' - 2 ≤ l_Q ≤ L' - 1` (these include the near cubes) and a root window of
scale `L' - h`, with cutoff `L'`, the factors `p_Q` and `e_Q` have expansions of rate zero and
degree at most `3 M₀` and `3 (M₀ + 1)`, with `𝔫_q(p_Q) ≤ C` and `𝔫_q(e_Q) ≤ C √(pγ)` for
`q ≤ 2¹⁰ p`. The errors `ē_Q` are expanded by Theorem `t.root.expansion`(a), and `E_Q` is
measurable over the outside σ-algebra.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem near_measurable_smooth_pi (γ : ℝ) (S : Set (Vec d)) (l m : ℤ) :
    Measurable fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
      (patchSmoothSize γ (fun k ↦ (shellSize γ k S (ω k)).toReal) l m) := by
  unfold patchSmoothSize shellSum
  exact ENNReal.measurable_ofReal.comp (measurable_const.add
    ((Finset.measurable_sum _ fun k _ ↦
      (((measurable_shellSize γ k S).comp (measurable_pi_apply k)).ennreal_toReal).const_mul
        _).const_mul _))

private theorem near_measurable_smooth (M : ABKModel d) {c l : ℤ} (hcl : c ≤ l) (m : ℤ)
    (γ : ℝ) (S : Set (Vec d)) :
    Measurable[sigmaGT M c] fun ω : ℤ → ShellField d ↦ ENNReal.ofReal
      (patchSmoothSize γ (fun k ↦ (shellSize γ k S (ω k)).toReal) l m) := by
  unfold patchSmoothSize shellSum
  refine ENNReal.measurable_ofReal.comp (measurable_const.add
    ((Finset.measurable_sum _ fun k hk ↦ ?_).const_mul _))
  have hk' : c < k := hcl.trans_lt (Finset.mem_Ioc.1 hk).1
  have h : Measurable[MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance]
      fun ω : ℤ → ShellField d ↦ (shellSize γ k S (ω k)).toReal :=
    (measurable_shellSize γ k S).ennreal_toReal.comp (comap_measurable _)
  refine (h.mono ?_ le_rfl).const_mul _
  exact (le_iSup₂ (f := fun j (_ : c < j) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω j) inferInstance) k hk').trans le_sup_left

/-- **`(e.loc.nearfactors)`** (`12:412`). -/
theorem exists_loc_nearfactors_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∀ s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32), ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Nstar : ℕ, 1 ≤ Nstar →
    ∀ Ct : ℝ, 1 ≤ Ct → ∀ M₀ : ℕ,
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (0 < γ ∧ γ ≤ γ₀ ∧ 1 ≤ p ∧
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
    ∀ (L' L m : ℤ), L' + h ≤ L →
    ∀ V : Window d, (V.rot : Mat d) = 1 → V.scale = L' - h →
    ∀ T : Finset ℤ, IsMarkedScales h T → V.scale ∈ T →
    ∀ (CX δcnt ε₀ : ℝ) (Q : TriadicCube d), L' - 2 ≤ Q.scale → Q.scale ≤ L' - 1 →
      let ebar := fun ω ↦ patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun ω : ℤ → ShellField d ↦ patchSmoothSize γ
        (fun k ↦ (shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      HasLocExpansion (completedLaw M) (outsideSigma M V)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
          (rootError M.nu γ (sigmaBar M) V L' s₀ rs) CX (radiusProfile Ct p γ rs)
          (3 * M₀) 0 (ENNReal.ofReal (2 ^ 10 * p))
          (fun ω ↦ ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω))) (ENNReal.ofReal C) ∧
        HasLocExpansion (completedLaw M) (outsideSigma M V)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
          (rootError M.nu γ (sigmaBar M) V L' s₀ rs) CX (radiusProfile Ct p γ rs)
          (3 * (M₀ + 1)) 0 (ENNReal.ofReal (2 ^ 10 * p))
          (fun ω ↦ ENNReal.ofReal (patchError M₀ (ebar ω) (E ω)))
          (ENNReal.ofReal (C * √(p * γ))) := by
  intro s₀ hs₀ cT hcT Nstar hN Ct hCt M₀
  obtain ⟨Cr, cr, hCr, hcr, H⟩ :=
    exists_loc_window_error_of_one_le d hd hcstar hκ Nstar hs₀ hcT hCt
  obtain ⟨Cs, hCs, Hs⟩ := eLpNorm_patchSmoothSize_le d
  -- the one order at which `ē_Q` and `E_Q` are estimated is `K p`
  set K : ℝ := (M₀ + 1) * (2 * 2 ^ 10) with hK
  have hM0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hM0) (by norm_num)
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  set B : ℝ := (2 * Cr + Cs) * √K with hB
  have hB0 : 0 ≤ B := mul_nonneg (by linarith only [hCr, hCs]) (Real.sqrt_nonneg _)
  refine ⟨(1 + B) ^ M₀ * (1 + B), cr, ?_, hcr, fun c hc ↦ ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right hB0))
      (le_add_of_nonneg_right hB0)
  obtain ⟨γr, hγr, H⟩ := H c hc
  obtain ⟨γt, hγt, -, Ht⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 4
    (a := 1 / 2) (by norm_num) (3 / 2) (c' := cr / K) (div_pos hcr.1 hK0)
  refine ⟨min γr γt, ⟨lt_min hγr.1 hγt, (min_le_left _ _).trans hγr.2⟩, ?_⟩
  intro γ p hr M hM hR h rs L' L m hL V hVrot hV T hT hVT CX δcnt ε₀ Q hQl hQu ebar E
  have hγ0 : 0 < γ := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨h4, hthr⟩ := Ht γ hγ0 (hr.2.1.trans (min_le_right _ _)) h hh
  have hh4 : 4 ≤ h := by exact_mod_cast h4
  have hhR : (0 : ℝ) < h := by linarith only [h4]
  -- `p γ h² ≤ γ^{1/2} h^{3/2}`
  have hpγh : p * γ * (h : ℝ) ^ 2 ≤ γ ^ (1 / 2 : ℝ) * (h : ℝ) ^ (3 / 2 : ℝ) := by
    have hpc : p ≤ (γ * h) ^ (-(1 / 2) : ℝ) := by
      have h1 : (blockLength κ γ : ℝ) = (h : ℝ) := by exact_mod_cast hh.symm
      refine hr.2.2.2.trans ?_
      rw [h1]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_nonneg hγ0.le hhR.le) _)
        (hc.2.trans hcr.2)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpc hγ0.le)
      (sq_nonneg _)).trans_eq ?_
    have e1 : γ ^ (-(1 / 2) : ℝ) * γ = γ ^ (1 / 2 : ℝ) := by
      nth_rewrite 2 [← Real.rpow_one γ]
      rw [← Real.rpow_add hγ0]
      norm_num
    have e2 : (h : ℝ) ^ (-(1 / 2) : ℝ) * (h : ℝ) ^ 2 = (h : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_add hhR]
      norm_num
    rw [Real.mul_rpow hγ0.le hhR.le, ← e1, ← e2]
    ring
  have horder : K * p ≤ cr / (γ * (h : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hγ0 (pow_pos hhR 2))]
    have h1 := (hpγh.trans hthr)
    rw [le_div_iff₀ hK0] at h1
    exact le_of_eq_of_le (by ring) h1
  have hpγ : p * γ ≤ 1 := by
    have h1 : cr / K ≤ 1 := (div_le_one hK0).2 (hcr.2.trans hK1)
    have h2 : p * γ * 1 ≤ p * γ * (h : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [h4])) (mul_nonneg hp0.le hγ0.le)
    rw [mul_one] at h2
    exact h2.trans ((hpγh.trans hthr).trans h1)
  set qs : ℝ := K * p with hqs
  have hqs1 : 1 ≤ qs := one_le_mul_of_one_le_of_one_le hK1 (by linarith only [hp])
  have hsq : √(qs * γ) = √K * √(p * γ) := by
    rw [hqs, mul_assoc, Real.sqrt_mul hK0.le]
  set μ := completedLaw M
  set outside := outsideSigma M V with houtside
  set countExp := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L'
  set error := rootError M.nu γ (sigmaBar M) V L' s₀ rs
  set profile := radiusProfile Ct p γ rs
  have hout : outside ≤ completedSigma M := outsideSigma_le_completedSigma M V
  -- the errors
  have hroot : IsRoot h Nstar V L' T := by
    have h1 : (h : ℤ) ≤ (Nstar : ℤ) * h :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hN)
    exact ⟨by omega, by omega, hVT, hT⟩
  have herr : ∀ i : ℤ, Q.scale + 2 ≤ i → i ≤ Q.scale + 4 →
      HasLocExpansion μ outside countExp error CX profile 3 0 (ENNReal.ofReal qs)
        (fun ω ↦ ENNReal.ofReal (TwoLevel.cubeError M (1 / 16) (cubeCenter Q) i L ω))
        (ENNReal.ofReal (Cr * √(qs * γ))) := fun i hi hi' ↦ by
    have hx : ∃ z : Fin d → ℤ, cubeCenter Q = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ) := by
      refine ⟨fun a ↦ Q.index a * 3 ^ (Q.scale - (V.scale - 2)).toNat, funext fun a ↦ ?_⟩
      have he : Q.scale = (V.scale - 2) + ((Q.scale - (V.scale - 2)).toNat : ℤ) := by omega
      simp only [cubeCenter, cubeScaleFactor, Pi.smul_apply, smul_eq_mul]
      push_cast
      conv_lhs => rw [he]
      rw [zpow_add₀ (three_ne_zero' ℝ), zpow_natCast]
      ring
    have h1 : (h : ℤ) ≤ (Nstar : ℤ) * h :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hN)
    obtain ⟨ι, hι, X, hX, hn⟩ := H ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩ M hM hR
      V hVrot L' T hroot (cubeCenter Q) i L hx (by omega)
      (by change i ≤ V.scale + (Nstar : ℤ) * h + 10; omega) (by omega) (1 / 16)
      ⟨hs₀.2.trans (by norm_num), by norm_num⟩ CX δcnt ε₀
    have hqs2 : 2 ≤ qs := (by dsimp only [K]; nlinarith only [hM0] : 2 ≤ K).trans
      (le_mul_of_one_le_right hK0.le hp)
    have hbound := hn qs ⟨hqs2, horder⟩
    rw [max_eq_right (le_mul_of_one_le_left hp0.le hK1)] at hbound
    exact ⟨ι, hι, X, fun α ↦ (hX α).1, hbound⟩
  -- the shell terms
  have hsmooth : HasLocExpansion μ outside countExp error CX profile 3 0 (ENNReal.ofReal qs)
      (fun ω ↦ ENNReal.ofReal (E ω)) (ENNReal.ofReal (Cs * √(qs * γ))) := by
    have hm : Measurable[outside] fun ω ↦ ENNReal.ofReal (E ω) :=
      (near_measurable_smooth M (c := V.scale) (by omega) m γ _).mono le_sup_left le_rfl
    refine (HasLocExpansion.of_outside hm ?_).mono (ae_of_all _ fun _ ↦ le_rfl)
      (Nat.zero_le _) le_rfl le_rfl le_rfl
    have hmM : Measurable[MeasurableSpace.pi] fun ω ↦ ENNReal.ofReal (E ω) :=
      near_measurable_smooth_pi γ (cube (cubeCenter Q) (Q.scale + 3)) Q.scale m
    rw [eLpNorm_completedLaw M hmM.aemeasurable]
    have hγM : M.gamma = γ := hM.1
    have h2 := Hs M (cubeCenter Q) Q.scale m qs hqs1
    rwa [hγM] at h2
  -- `ē_Q + E_Q`
  set Y : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (ebar ω) + ENNReal.ofReal (E ω)
  have hY : HasLocExpansion μ outside countExp error CX profile 3 0 (ENNReal.ofReal qs) Y
      (ENNReal.ofReal (B * √(p * γ))) := by
    have h1 := (herr (Q.scale + 2) le_rfl (by omega)).add (herr (Q.scale + 4) (by omega) le_rfl)
    refine (h1.add hsmooth).mono (ae_of_all _ fun ω ↦ ?_) le_rfl le_rfl le_rfl (le_of_eq ?_)
    · exact add_le_add ENNReal.ofReal_add_le le_rfl
    · have h0 : 0 ≤ Cr * √(qs * γ) :=
        mul_nonneg (zero_le_one.trans hCr) (Real.sqrt_nonneg _)
      have h0' : 0 ≤ Cs * √(qs * γ) := mul_nonneg (zero_le_one.trans hCs) (Real.sqrt_nonneg _)
      rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (add_nonneg h0 h0) h0', hsq, hB]
      congr 1
      ring
  have hOne : HasLocExpansion μ outside countExp error CX profile 3 0 (ENNReal.ofReal qs)
      (fun ω ↦ 1 + Y ω) (ENNReal.ofReal (1 + B)) := by
    refine (((HasLocExpansion.const (1 : ℝ≥0∞) (ENNReal.ofReal_pos.2
      (zero_lt_one.trans_le hqs1)).ne').mono (ae_of_all _ fun _ ↦ le_rfl) (Nat.zero_le _) le_rfl
      le_rfl le_rfl).add hY).mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl le_rfl ?_
    rw [ENNReal.ofReal_add zero_le_one hB0, ENNReal.ofReal_one]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hB0 (Real.sqrt_le_one.2 hpγ)))
  -- `p_Q` at the order `2^{11} p`
  have h2p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * 2 ^ 10 * p) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have hP : HasLocExpansion μ outside countExp error CX profile (3 * M₀) 0
      (ENNReal.ofReal (2 * 2 ^ 10 * p)) (fun ω ↦ (1 + Y ω) ^ M₀) (ENNReal.ofReal (1 + B) ^ M₀) := by
    have hle : ENNReal.ofReal (2 * 2 ^ 10 * p) ≤ ENNReal.ofReal qs :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by norm_num) (le_add_of_nonneg_left hM0)) hp0.le)
    rcases Nat.eq_zero_or_pos M₀ with h0 | h0
    · simp only [h0, pow_zero, mul_zero]
      exact HasLocExpansion.const 1 (zero_lt_one.trans_le h2p).ne'
    · obtain ⟨n, hn⟩ : ∃ n, M₀ = n + 1 := ⟨M₀ - 1, by omega⟩
      have horder' : ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (2 * 2 ^ 10 * p) ≤ ENNReal.ofReal qs := by
        have he : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal M₀ := by
          rw [ENNReal.ofReal_natCast, hn, Nat.cast_add_one]
        rw [he, ← ENNReal.ofReal_mul hM0, hqs, hK, mul_assoc ((M₀ : ℝ) + 1)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          zero_le_one) (mul_nonneg (by norm_num) hp0.le))
      have h1 := HasLocExpansion.pow hout h2p ENNReal.ofReal_ne_top n
        (hOne.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl horder' le_rfl)
      rw [hn, mul_comm 3]
      exact h1.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl (by omega) le_rfl le_rfl
  have hq10 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ 10 * p) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have h210 : 2 * ENNReal.ofReal (2 ^ 10 * p) = ENNReal.ofReal (2 * 2 ^ 10 * p) := by
    rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hebar : ∀ ω, 0 ≤ ebar ω := fun ω ↦
    add_nonneg (homogErrorS_nonneg (by norm_num) _ _ _ _ _)
      (homogErrorS_nonneg (by norm_num) _ _ _ _ _)
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω ↦ by
    refine add_nonneg (mul_nonneg hγ0.le (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _)
        ENNReal.toReal_nonneg))
  have hfac : ∀ ω, ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω)) = (1 + Y ω) ^ M₀ := fun ω ↦ by
    unfold patchFactor Y
    rw [ENNReal.ofReal_pow (add_nonneg (add_nonneg zero_le_one (hebar ω)) (hE0 ω)),
      ENNReal.ofReal_add (add_nonneg zero_le_one (hebar ω)) (hE0 ω),
      ENNReal.ofReal_add zero_le_one (hebar ω), ENNReal.ofReal_one, add_assoc]
  have hC1 : (1 + B) ^ M₀ ≤ (1 + B) ^ M₀ * (1 + B) :=
    le_mul_of_one_le_right (pow_nonneg (by linarith only [hB0]) _) (le_add_of_nonneg_right hB0)
  refine ⟨?_, ?_⟩
  · refine hP.mono (ae_of_all _ fun ω ↦ (hfac ω).le) le_rfl le_rfl
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by norm_num) one_le_two) hp0.le)) ?_
    rw [← ENNReal.ofReal_pow (by linarith only [hB0])]
    exact ENNReal.ofReal_le_ofReal hC1
  · have hY' : HasLocExpansion μ outside countExp error CX profile 3 0
        (2 * ENNReal.ofReal (2 ^ 10 * p)) Y (ENNReal.ofReal (B * √(p * γ))) := by
      refine hY.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl ?_ le_rfl
      rw [h210]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by norm_num) (le_add_of_nonneg_left hM0)) hp0.le)
    have h1 := HasLocExpansion.mul hout hq10 ENNReal.ofReal_ne_top (h210 ▸ hP) hY'
    refine h1.mono (ae_of_all _ fun ω ↦ le_of_eq ?_) (by omega) le_rfl le_rfl ?_
    · have h0 : 0 ≤ patchFactor M₀ (ebar ω) (E ω) :=
        pow_nonneg (add_nonneg (add_nonneg zero_le_one (hebar ω)) (hE0 ω)) _
      rw [patchError, ENNReal.ofReal_mul h0, hfac, ENNReal.ofReal_add (hebar ω) (hE0 ω)]
    · rw [← ENNReal.ofReal_pow (by linarith only [hB0]), ← ENNReal.ofReal_mul
        (pow_nonneg (by linarith only [hB0]) _), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one)
        (pow_nonneg (by linarith only [hB0]) _)) (Real.sqrt_nonneg _))

/-- The order-two specialization. -/
theorem exists_loc_nearfactors (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∀ s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32), ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Nstar : ℕ, 1 ≤ Nstar →
    ∀ Ct : ℝ, 1 ≤ Ct → ∀ M₀ : ℕ,
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
    ∀ (L' L m : ℤ), L' + h ≤ L →
    ∀ V : Window d, (V.rot : Mat d) = 1 → V.scale = L' - h →
    ∀ T : Finset ℤ, IsMarkedScales h T → V.scale ∈ T →
    ∀ (CX δcnt ε₀ : ℝ) (Q : TriadicCube d), L' - 2 ≤ Q.scale → Q.scale ≤ L' - 1 →
      let ebar := fun ω ↦ patchBarError (fun x k ↦ TwoLevel.cubeError M (1 / 16) x k L ω) Q
      let E := fun ω : ℤ → ShellField d ↦ patchSmoothSize γ
        (fun k ↦ (shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      HasLocExpansion (completedLaw M) (outsideSigma M V)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
          (rootError M.nu γ (sigmaBar M) V L' s₀ rs) CX (radiusProfile Ct p γ rs)
          (3 * M₀) 0 (ENNReal.ofReal (2 ^ 10 * p))
          (fun ω ↦ ENNReal.ofReal (patchFactor M₀ (ebar ω) (E ω))) (ENNReal.ofReal C) ∧
        HasLocExpansion (completedLaw M) (outsideSigma M V)
          (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V L')
          (rootError M.nu γ (sigmaBar M) V L' s₀ rs) CX (radiusProfile Ct p γ rs)
          (3 * (M₀ + 1)) 0 (ENNReal.ofReal (2 ^ 10 * p))
          (fun ω ↦ ENNReal.ofReal (patchError M₀ (ebar ω) (E ω)))
          (ENNReal.ofReal (C * √(p * γ))) := by
  have H := exists_loc_nearfactors_of_one_le
    d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact fun h ↦ ⟨h.1, h.2.1, one_le_two.trans h.2.2.1, h.2.2.2⟩

end AnomalousScaling.LocalStability
