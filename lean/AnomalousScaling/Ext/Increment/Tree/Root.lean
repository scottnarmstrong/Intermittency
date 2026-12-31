module

public import AnomalousScaling.Ext.Increment.Tree.Defs
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Ext.Increment.Tree.Estimate
import all AnomalousScaling.Ext.Tree.ChildBound
import all AnomalousScaling.Weighted.RootCor.Corollary
import AnomalousScaling.Weighted.Children.Minkowski
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Shells.Measurability
import AnomalousScaling.Weighted.Tree.ShellWeight
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-!
# Weighted moments of observables at the root

AZ Lemma `l.inc.tree` (`sections/14-increments.tex`): Corollary `c.wt.root` for an observable of
windows, and the bound at a child root (AZ `sections/08-weighted.tex:726–728`) for every top.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Lemma `l.inc.tree` for a measurable majorant of `S'*`, which does not depend on the weight. -/
theorem exists_observable_root_majorant :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ {Cb : ℝ}, 1 ≤ Cb →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T →
  ∃ S : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] S ∧
    (∀ ω, obsMaximal O (sigmaBar M) Cδ V (coeffField M.nu (residueScale n h r b) ω) ≤ S ω) ∧
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
        (ENNReal.ofReal (Real.sqrt 8 * Ctr) *
            E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p *
          obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, -, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, -, H⟩ :=
    exists_observable_root_estimate d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro Cb hCb κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hCb hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs hN4
  refine ⟨Cfr, hCfr, ?_⟩
  intro Cδ cT Ct hCδ hcT hCt
  obtain ⟨c₀, hc₀, H⟩ := H hCδ hcT hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh O hO hbase b V hV cV T hroot hT
  have hp : 1 ≤ p := hr.2.2.1
  obtain ⟨S, hSm, hS, H⟩ :=
    H hr M hM hrot h hh n r hrh O hO hbase b V hV cV V.scale T hroot hT le_rfl
  have hle : ∀ ω, obsMaximal O (sigmaBar M) Cδ V (coeffField M.nu (residueScale n h r b) ω) ≤ S ω :=
    fun ω ↦ by
      have h1 := hS ω
      rwa [obsFlat, Finset.Icc_self, Finset.sup_singleton, hV] at h1
  refine ⟨S, hSm, hle, fun Y ι _ E hE ↦ ?_⟩
  choose Ξ hΞm hΞ8 hΞ using fun α ↦ H (E.index α) (hE α).1 (hE α).2
  have key := wtRootCor_integrate (m := outsideSigma M V) (m₀ := completedSigma M)
    (μ := completedLaw M) (outsideSigma_le_completedSigma M V) hp
    (obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1))
    (Y := Y) (F := E.coeff)
    (G := fun α ↦ (E.index α).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
      (rootError M.nu M.gamma (sigmaBar M) V cV s₀ (rStar cT cstar γ h)))
    (A := fun α ↦ ENNReal.ofReal Ctr *
      (E.index α).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h)))
    (Ξ := Ξ) hSm E.measurable_coeff
    (fun α ↦ (measurable_pureFactor M M.nu_pos M.gamma
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T V
      hroot.1 s₀ _ (E.index α)).mono (sigmaLE_le_completedSigma M _ _) le_rfl)
    hΞm E.dominates
    (fun α ↦ (hΞ α).mono fun ω hω ↦ by
      rw [phiWeight_top_eq_one hcT.1.le, ENNReal.ofReal_one, mul_one] at hω
      exact hω)
    hΞ8
  refine key.trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc, Expansion.norm,
    ← ENNReal.tsum_mul_left (a := ENNReal.ofReal Ctr)]
  simp only [mul_assoc]

/-- **AZ Lemma `l.inc.tree`**: Corollary `c.wt.root` with the observables `S'*` and `𝖬'`, whose
constant is `K = 3^{C_b} C_b`. The constants `C_tr`, `c_b`, `C_δ` do not depend on `C_b`. -/
theorem observable_root :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ {Cb : ℝ}, 1 ≤ Cb →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T →
  ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
      (rStar cT cstar γ h) ι Y),
    (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
    ∫⁻ ω, Y ω ^ p * obsMaximal O (sigmaBar M) Cδ V
        (coeffField M.nu (residueScale n h r b) ω) ∂completedLaw M ≤
      (ENNReal.ofReal (Real.sqrt 8 * Ctr) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (2 * p))) ^ p *
        obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1) := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, H⟩ := exists_observable_root_majorant d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro Cb hCb κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hCb hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs hN4
  refine ⟨Cfr, hCfr, ?_⟩
  intro Cδ cT Ct hCδ hcT hCt
  obtain ⟨c₀, hc₀, H⟩ := H hCδ hcT hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh O hO hbase b V hV cV T hroot hT Y ι _ E hE
  obtain ⟨S, -, hS, H⟩ := H hr M hM hrot h hh n r hrh O hO hbase b V hV cV T hroot hT
  exact (lintegral_mono fun ω ↦ mul_le_mul_right (hS ω) _).trans (H Y ι E hE)

/-- The bound at a child root, for every top above the window (AZ `08:726–728`), for a
measurable majorant of `S'^♭_V`. -/
theorem observable_child_root :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Ctr ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ {Cb : ℝ}, 1 ≤ Cb →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
  ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
  ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
  ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
  Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
  max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
  ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cb → Cfr ≤ Ct →
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b →
  ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T → IsAdapted n h r b T →
  ∀ top : ℤ, V.scale ≤ top →
  ∃ S : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] S ∧
    (∀ ω, obsFlat O (sigmaBar M) Cδ M.nu top V ω ≤ S ω) ∧
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr * obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb)
            n h r p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p := by
  intro d _ hd cstar hcstar
  obtain ⟨Ctr, hCtr, Csl, hsl, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, hGauss, H⟩ :=
    exists_observable_root_estimate d hd hcstar
  refine ⟨3 * Ctr, by linarith only [hCtr], cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro Cb hCb κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hE hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hCb hκ hs hX hδ hε Nstar aStar D N hN hND hE hNs hN4
  refine ⟨Cfr, hCfr, ?_⟩
  intro Cδ cT Ct hCδ hcT hCt
  obtain ⟨γW, hγW, hweight⟩ := wtChildren_weight_moment_and_rare_of_one_le (K := 2)
    d hcstar.1 hκ.1 hcT.1 hcsg hsl (by norm_num [Set.mem_Icc])
  obtain ⟨c₀, hc₀, H⟩ := H hCδ hcT hCt
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨min γ₀ γW, ⟨lt_min hγ₀.1 hγW, (min_le_left ..).trans hγ₀.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh O hO hbase b V hV cV T hroot hT top htop
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain rfl : M.gamma = γ := hM.1
  obtain ⟨S, hSm, hS, H⟩ := H ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩ M hM hrot h hh n r hrh
    O hO hbase b V hV cV top T hroot hT htop
  refine ⟨S, hSm, hS, fun Y ι _ E hE ↦ ?_⟩
  choose Ξ hΞm hΞ8 hΞ using fun α ↦ H (E.index α) (hE α).1 (hE α).2
  let θ := thetaOne cT cstar M.gamma h
  let CΦ := phiCoefficient Csl (chiConstant d) (badConstant d h)
  have hXout := measurable_windowShellSum_outsideSigma M M.gamma top V
  have hG : (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum M.gamma top V ω ^ 2))
      ∂completedLaw M) ≤ 2 := by
    have hXm : Measurable fun ω ↦ windowShellSum M.gamma top V ω :=
      measurable_windowShellSum _ (ω := id) fun k _ ↦
        (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
    rw [wtChildren_lintegral_completedLaw M (((hXm.pow_const 2).const_mul csg).exp.ennreal_ofReal)]
    exact hGauss M V top
  have hΦ4 := (hweight (hc.2.trans hc₀.2) ⟨hr.1, hr.2.1.trans (min_le_right ..), hr.2.2⟩ h hh
    (μ := completedLaw M) (hXout.mono (outsideSigma_le_completedSigma M V) le_rfl)
    (windowShellSum_nonneg M.gamma top V) hG).1
  let R := obsRobustMax M O M.gamma θ (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1)
  let t := fun α : ι ↦ (E.index α).profile CX (radiusProfile Ct p M.gamma (rStar cT cstar M.gamma h))
  refine (wtChildren_lintegral_rpow_mul_le (outsideSigma_le_completedSigma M V)
      hp hSm (measurable_tree_phiWeight M V M.gamma csg θ CΦ p top) hΦ4 E.measurable_coeff
      (fun α ↦ (measurable_pureFactor M M.nu_pos M.gamma
        (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T V hroot.1 s₀ _ (E.index α)).mono
          (sigmaLE_le_completedSigma M _ _) le_rfl)
      hΞm hΞ8 (A := ENNReal.ofReal (3 * Ctr) * R ^ (1 / p)) (t := t) E.dominates fun α ↦ ?_)
  filter_upwards [hΞ α] with ω hω
  refine hω.trans ?_
  have hΦ := ENNReal.ofReal_le_ofReal (wtChildren_phiWeight_pressure_le (zero_le_one.trans hsl)
    (Cχ := chiConstant d) (Ch := badConstant d h) (by unfold chiConstant; positivity)
    (badConstant_pos d h).le hp0.le (csg := csg) (θ := θ) (x := windowShellSum M.gamma top V ω))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hp0.le, ENNReal.ofReal_ofNat] at hΦ
  refine (mul_le_mul' le_rfl hΦ).trans_eq ?_
  have hR : (R ^ (1 / p)) ^ p = R := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
  change (ENNReal.ofReal Ctr * t α) ^ p * R * Ξ α ω * (3 ^ p * ENNReal.ofReal (phiWeight csg θ CΦ p
    (windowShellSum M.gamma top V ω))) = _
  simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hR]
  ac_rfl

end AnomalousScaling.Weighted
