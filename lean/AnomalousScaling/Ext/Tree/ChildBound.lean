module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Ext.Tree.PressureRange
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Ext.HighOrder.Child.Weight
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Children.Minkowski
import AnomalousScaling.Weighted.Sizes.Lemma
import AnomalousScaling.Weighted.Tree.Estimate
import AnomalousScaling.Weighted.Tree.ShellWeight
import AnomalousScaling.Weighted.Shells.Measurability
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Weighted.Defs.Maximal
import Algsuperdiff.Section3.Provider.Orlicz.TwoTermCalculus

/-! # Integration at a child root, at high orders and in the pressure range -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- At every top above the root, compare the pressure-range tree weight with the
weight of AZ §8, lines 534–536, by paying a uniform factor in the tree constant. -/
private theorem wtChildren_phiWeight_pressure_le {csg θ Csl Cχ Ch p x : ℝ} (hsl : 0 ≤ Csl)
    (hχ : 0 ≤ Cχ) (hh : 0 ≤ Ch) (hp : 0 ≤ p) :
    phiWeight csg θ (4 * (1 + Csl * Cχ + 5 * Ch)) p x ≤
      (3 : ℝ) ^ p * phiWeight csg θ (phiCoefficient Csl Cχ Ch) p x := by
  have hC : 0 ≤ phiCoefficient Csl Cχ Ch := by unfold phiCoefficient; positivity
  have hcoef : 4 * (1 + Csl * Cχ + 5 * Ch) ≤ 3 * phiCoefficient Csl Cχ Ch := by
    unfold phiCoefficient
    linarith only [mul_nonneg hsl hχ, hh]
  have hpow := Real.rpow_le_rpow (by positivity) hcoef hp
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hC] at hpow
  unfold phiWeight
  rw [mul_add ((3 : ℝ) ^ p)]
  refine add_le_add (le_mul_of_one_le_left (show 0 ≤ psiWeight csg θ x from Real.exp_nonneg _)
    (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) hp)) ?_
  split_ifs
  · exact hpow
  · rw [mul_zero]

/-- AZ Proposition 8.18 at the root, with every top above the window, at the orders with
`√(pγ) ≤ γ ^ β`. The coefficient `csg / 128` of the shell weight `Φ` is a parameter: for
`m csg / 128 ≤ csg₀` the norm of `Φ` of order `m` is at most `3`. The constants `Ctr`, `Csl`,
`csg₀`, `cbT` and `Cδ₀` are chosen before `β`, `csg` and `m`; `Cfr` depends on `β`, and `γ₀` on all
three. The conditional second moment of the size is bounded given every σ-algebra `G ⊆ 𝒰_v` of
which `ℒ_v` is independent (*Quenched intermittency*, `e.mom.root`), in particular given the outside
σ-algebra of a parent of `v`. -/
theorem exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg₀ > (0 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1,
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    ∀ {β : ℝ}, β ∈ Set.Ioc 0 (1 / 4) → Estar * κ / Real.log 3 + 20 < β * N →
    Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct csg m : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cbT → Cfr ≤ Ct →
    csg ∈ Set.Ioc 0 csg₀ → 2 ≤ m → m * (csg / 128) ≤ csg₀ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    let cut := treeCutoff h v cv v
    let σ := sigmaBar M
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let θ₁ := thetaOne cT cstar γ h
    let q := ENNReal.ofReal (4 * p)
    let S := if v.scale = bottomScale n h r b then ∅
      else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let Qbar := childWeightBound d γ h
    let Φ := fun ω ↦ ENNReal.ofReal
      (phiWeight csg θ₁ (phiCoefficient Csl (chiConstant d) (badConstant d h)) p
        (windowShellSum γ top v ω))
    let Z := fun (i : PureIndex RootAtom) ↦ i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v cut)
      (rootError M.nu M.gamma σ v cut s₀ rs)
    Measurable[outsideSigma M v] Φ ∧ eLpNorm Φ (ENNReal.ofReal m) (completedLaw M) ≤ 3 ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum γ top v ω ^ 2)) ∂completedLaw M) ≤ 2 ∧
    (phiCoefficient Csl (chiConstant d) (badConstant d h)) ^ (m * p) *
      Real.exp (-(csg * θ₁ ^ 2 / 2)) ≤ 1 ∧
    ∃ ς : ℝ, ∃ F : ∀ (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T v cut z s₀ rs D aStar
        (fun ω ↦ Z i ω * childWeight M.nu M.gamma σ cbT θ₁ h (childWindow h v z) k ω),
      ∀ (i : PureIndex RootAtom), i.factors.length ≤ D → i.rate ≤ aStar →
        let P := i.profile CX ρ
        let Ξ := windowSize (completedLaw M) (outsideSigma M v) p P (Z i) S fun z ↦
          childSize (completedLaw M) (outsideSigma M v) p CX ρ (ENNReal.ofReal ς) P Qbar (F z i)
        (∀ z ∈ S, ∀ k, eLpNorm (F z i k).free q (completedLaw M) ≤ Qbar k * P ∧
          ∑ j, eLpNorm (fun ω ↦ (F z i k).mult j ω * (F z i k).selectedProfile CX ρ j ω)
            q (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * P) ∧
        Measurable[completedSigma M] (Z i) ∧ Measurable[outsideSigma M v] Ξ ∧
        (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
        (∀ G ≤ outsideSigma M v,
          @Indep _ (localSigma M v cut) G (completedSigma M) (completedLaw M) →
          ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M v) (completedLaw M)
            (fun η ↦ Z i η ^ p * flatObservable σ Cδ M.nu n e' p top v η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p *
            robustMax M M.nu γ θ₁ n h r e' p ((b : ℤ) - 1) * Ξ ω * Φ ω := by
  obtain ⟨Ctr, hCtr, Csl, hsl, csg₀, hsg, cb, hcb, Cδ₀, hδ₀, hGauss, H⟩ :=
    p_wt_tree_gaussian_le_of_rarePower d hd hcstar
  refine ⟨3 * Ctr, by linarith only [hCtr], Csl, hsl, csg₀, hsg, cb, hcb, Cδ₀, hδ₀, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hcap hNs β hβ hNβ hNcap
  obtain ⟨CfrT, hCfrT, H⟩ := H hκ hs hX hδ hε Nstar aStar D N hN hND hcap hNs hβ hNβ hNcap
  obtain ⟨CfrZ, γZ, -, hγZ, hsize⟩ :=
    exists_weighted_conditional_sizes_of_indep_of_rarePower d hd hcstar.1 hκ.1 hβ.1 hs
      (ε₀ := ε₀) ⟨hε.1, hε.2.trans (by norm_num)⟩ hδ (zero_le_one.trans hX) D aStar
  refine ⟨max CfrT CfrZ, le_max_of_le_left hCfrT, ?_⟩
  intro Cδ cT Ct csg m hCδ hcT hCt hcsg hm hcoef
  obtain ⟨γW, hγW, hweight⟩ := wtChildren_weight_moment_and_rare_of_rarePower (K := 2)
    d hcstar.1 hκ.1 hβ.1 hcT.1 hcsg.1 hsl (by norm_num [Set.mem_Icc]) hm hcoef
  obtain ⟨_, _, _, _, γT, hγT, H⟩ := H hCδ hcT ((le_max_left ..).trans hCt) hcsg
  refine ⟨min γT (min γZ γW), ⟨lt_min hγT.1 (lt_min hγZ.1 hγW.1),
    (min_le_left ..).trans hγT.2⟩, ?_⟩
  intro γ p hr hp₁ hpow M hM hR h hh n r hrh e' he' b v hv cv T hroot hT top htop
    cut σ rs ρ θ q S Qbar Φ Z
  have hp : 0 ≤ p := zero_le_one.trans hp₁
  have hγ' := hr.2.trans (min_le_right ..)
  obtain ⟨ς, -, -, F, hF, H⟩ := H ⟨hr.1, hr.2.trans (min_le_left ..)⟩ hp₁ hpow M hM hR h hh n r hrh
    e' he' b v hv cv top T hroot hT htop
  have hcut : v.scale ≤ cut := by simpa only [cut, treeCutoff, ite_true] using hroot.1
  have hXout := measurable_windowShellSum_outsideSigma M γ top v
  have hG : (∫⁻ ω, ENNReal.ofReal (Real.exp (csg₀ * windowShellSum γ top v ω ^ 2))
      ∂completedLaw M) ≤ 2 := by
    obtain rfl : M.gamma = γ := hM.1
    have hXm : Measurable fun ω ↦ windowShellSum M.gamma top v ω :=
      measurable_windowShellSum _ (ω := id) fun k _ ↦
        (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
    rw [wtChildren_lintegral_completedLaw M (((hXm.pow_const 2).const_mul csg₀).exp.ennreal_ofReal)]
    exact hGauss M v top
  obtain ⟨hΦm, hrare⟩ := hweight ⟨hr.1, hγ'.trans (min_le_right ..)⟩ hp₁ hpow h hh
    (μ := completedLaw M) (hXout.mono (outsideSigma_le_completedSigma M v) le_rfl) (windowShellSum_nonneg γ top v) hG
  refine ⟨measurable_tree_phiWeight M v γ csg θ _ p top, hΦm, hG, hrare, ς, F v, fun i hi ha ↦ ?_⟩
  intro P Ξ
  have hb (z) (hz : z ∈ S) (k) := by
    have hz' : v.scale ≠ bottomScale n h r b ∧ z ∈ cellIndex d 0 h := by
      unfold S at hz
      split_ifs at hz with hbot
      · simp at hz
      · exact ⟨hbot, (Set.Finite.mem_toFinset _).1 hz⟩
    exact hF v .root hz'.1 z hz'.2 i hi ha k
  obtain ⟨h8, hset⟩ := hsize ⟨hr.1, hγ'.trans (min_le_left ..)⟩ hp₁ hpow M hM hR hcT.1
    ((le_max_right ..).trans hCt) h hh T v cut hcut i hi ha (ENNReal.ofReal ς) Qbar S id
    (fun z k ↦ F v z i k) (fun z hz k ↦ (hb z hz k).1) (fun z hz k ↦ (hb z hz k).2)
  refine ⟨hb, ?_, ?_, h8, fun G hG hind ↦ ?_, ?_⟩
  · exact (measurable_pureFactor M M.nu_pos M.gamma (σbar := σ)
      (fun l ↦ Provider.Orlicz.sigmaBar_pos M l) CX δcnt ε₀ h T v hcut s₀ rs i).mono
      (sigmaLE_le_completedSigma M _ _) le_rfl
  · exact measurable_windowSize _ _ _ _ _ fun _ _ ↦ measurable_childSize _ inf_le_left _ _ _ _ _ _ _
  · have hGm := hG.trans (outsideSigma_le_completedSigma M v)
    refine ae_le_of_ae_le_trim (hm := hGm)
      (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _) fun A hA _ ↦ ?_)
    rw [setLIntegral_condLExp_trim hGm _ _ hA, setLIntegral_trim hGm measurable_const hA,
      setLIntegral_const]
    exact hset G hG hind A hA
  · filter_upwards [H v .root b hv i hi ha] with ω hω
    refine hω.trans ?_
    have hΦ := wtChildren_phiWeight_pressure_le (zero_le_one.trans hsl)
      (Cχ := chiConstant d) (Ch := badConstant d h) (by unfold chiConstant; positivity)
      (badConstant_pos d h).le hp (csg := csg) (θ := θ) (x := windowShellSum γ top v ω)
    have hΦ' := ENNReal.ofReal_le_ofReal hΦ
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hp, ENNReal.ofReal_ofNat] at hΦ'
    refine (mul_le_mul' le_rfl hΦ').trans_eq ?_
    let R := robustMax M M.nu γ θ n h r e' p ((b : ℤ) - 1)
    change (ENNReal.ofReal Ctr * P) ^ p * R * Ξ ω * (3 ^ p * Φ ω) =
      (ENNReal.ofReal (3 * Ctr) * P) ^ p * R * Ξ ω * Φ ω
    simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
      ENNReal.mul_rpow_of_nonneg _ _ hp]
    ac_rfl

/-- Proposition 8.18 at the root, in the pressure range at every top above the
window. The Gaussian moment and the rare-event bound use the same coefficient
as the measurable weight in the conditional estimate. -/
theorem exists_wtChildren_child_pointwise_gaussian_of_if_top_of_one_le
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    let cut := treeCutoff h v cv v
    let σ := sigmaBar M
    let rs := rStar cT cstar γ h
    let ρ := radiusProfile Ct p γ rs
    let θ₁ := thetaOne cT cstar γ h
    let q := ENNReal.ofReal (4 * p)
    let S := if v.scale = bottomScale n h r b then ∅
      else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
    let Qbar := childWeightBound d γ h
    let Φ := fun ω ↦ ENNReal.ofReal
      (phiWeight csg θ₁ (phiCoefficient Csl (chiConstant d) (badConstant d h)) p
        (windowShellSum γ top v ω))
    let Z := fun (i : PureIndex RootAtom) ↦ i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v cut)
      (rootError M.nu M.gamma σ v cut s₀ rs)
    Measurable[outsideSigma M v] Φ ∧ (∫⁻ ω, Φ ω ^ (4 : ℝ) ∂completedLaw M) ≤ 81 ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum γ top v ω ^ 2)) ∂completedLaw M) ≤ 2 ∧
    (phiCoefficient Csl (chiConstant d) (badConstant d h)) ^ (20 * p) *
      Real.exp (-(csg * θ₁ ^ 2 / 2)) ≤ 1 ∧
    ∃ ς : ℝ, ∃ F : ∀ (z : Fin d → ℤ) (i : PureIndex RootAtom) (k : Fin 3),
      RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T v cut z s₀ rs D aStar
        (fun ω ↦ Z i ω * childWeight M.nu M.gamma σ cbT θ₁ h (childWindow h v z) k ω),
      ∀ (i : PureIndex RootAtom), i.factors.length ≤ D → i.rate ≤ aStar →
        let P := i.profile CX ρ
        let Ξ := windowSize (completedLaw M) (outsideSigma M v) p P (Z i) S fun z ↦
          childSize (completedLaw M) (outsideSigma M v) p CX ρ (ENNReal.ofReal ς) P Qbar (F z i)
        (∀ z ∈ S, ∀ k, eLpNorm (F z i k).free q (completedLaw M) ≤ Qbar k * P ∧
          ∑ j, eLpNorm (fun ω ↦ (F z i k).mult j ω * (F z i k).selectedProfile CX ρ j ω)
            q (completedLaw M) ≤ ENNReal.ofReal ς * Qbar k * P) ∧
        Measurable[completedSigma M] (Z i) ∧ Measurable[outsideSigma M v] Ξ ∧
        (∫⁻ ω, Ξ ω ^ (2 : ℝ) ∂completedLaw M) ≤ 8 ∧
        ∀ᵐ ω ∂completedLaw M,
          condLExp (outsideSigma M v) (completedLaw M)
            (fun η ↦ Z i η ^ p * flatObservable σ Cδ M.nu n e' p top v η) ω ≤
          (ENNReal.ofReal Ctr * i.profile CX ρ) ^ p *
            robustMax M M.nu γ θ₁ n h r e' p ((b : ℤ) - 1) * Ξ ω * Φ ω := by
  obtain ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, H⟩ :=
    exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, Csl, hsl, csg, hsg, cb, hcb, Cδ₀, hδ₀, fun Cδ hCδ cT hcT ↦ ?_⟩
  intro s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hX hδ hε Nstar aStar D N hN hND hcap hNs (β := 1 / 4)
    ⟨by norm_num, le_rfl⟩ (by simpa only [one_div_mul_eq_div] using (max_lt_iff.1 hN4).1)
    (max_lt_iff.1 hN4).2
  refine ⟨Cfr, hCfr, fun Ct hCt ↦ exists_pressureRange_of_rarePower hκ.1 ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H hCδ hcT hCt (csg := csg) (m := 20) ⟨hsg, le_rfl⟩ (by norm_num)
    (by linarith only [hsg])
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hγ hp hpow M hM hR h hh n r hrh e' he' b v hv cv T hroot hT top htop
  obtain ⟨hΦ, hnorm, hG, hrare, ς, F, H⟩ :=
    H hγ hp hpow M hM hR h hh n r hrh e' he' b v hv cv T hroot hT top htop
  refine ⟨hΦ, lintegral_rpow_four_le_of_eLpNorm_le
    (hΦ.mono (outsideSigma_le_completedSigma M v) le_rfl) (by norm_num) hnorm,
    hG, hrare, ς, F, fun i hi ha ↦ ?_⟩
  obtain ⟨hb, hZ, hΞ, h8, -, htree⟩ := H i hi ha
  exact ⟨hb, hZ, hΞ, h8, htree⟩

/-- The integrated child-root estimate of AZ §8, lines 726–728, at every top above the window, at
the orders with `√(pγ) ≤ γ ^ β`. -/
theorem exists_wtChildren_child_bound_of_if_top_of_rarePower
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ Ctr ≥ (1 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ),
    ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    ∀ {β : ℝ}, β ∈ Set.Ioc 0 (1 / 4) → Estar * κ / Real.log 3 + 20 < β * N →
    Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ {Cδ cT Ct : ℝ}, Cδ₀ ≤ Cδ → cT ∈ Set.Ioc 0 cbT → Cfr ≤ Ct →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p := by
  obtain ⟨Ctr, hCtr, Csl, -, csg, hsg, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, ?_⟩
  intro κ hκ s₀ CX δcnt ε₀ hs hCX hδ hε Nstar aStar D N hN hND Estar hcap hNs β hβ hNβ hNcap
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hCX hδ hε Nstar aStar D N hN hND hcap hNs hβ hNβ hNcap
  refine ⟨Cfr, hCfr, fun {Cδ cT Ct} hCδ hcT hCt ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H hCδ hcT hCt (csg := csg) (m := 4) ⟨hsg, le_rfl⟩ (by norm_num)
    (by linarith only [hsg])
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr hp hpow M hM hrot h hh n r hrh e' he' b v hv cv T hroot hT top htop Y ι _ E hE
  obtain ⟨hΦ, hnorm, -, -, ς, F, H⟩ :=
    H hr hp hpow M hM hrot h hh n r hrh e' he' b v hv cv T hroot hT top htop
  have hΦ4 := lintegral_rpow_four_le_of_eLpNorm_le
    (hΦ.mono (outsideSigma_le_completedSigma M v) le_rfl) le_rfl hnorm
  have hp₀ := zero_lt_one.trans_le hp
  have hn : n + 2 ≤ v.scale := by
    rw [hv, residueScale]
    have : (0 : ℤ) ≤ (b : ℤ) * h := by positivity
    omega
  have hflat := (wtChildren_measurable_flatObservable M Cδ e' top hn hp₀.le).mono
    (pi_le_completedSigma M) le_rfl
  let R := robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1)
  let P := fun α : ι ↦ (E.index α).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h))
  have hIndex α := (H (E.index α) (hE α).1 (hE α).2).2
  let cut := treeCutoff h v cv v
  let Z := fun α : ι ↦ (E.index α).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v cut)
    (rootError M.nu M.gamma (sigmaBar M) v cut s₀ (rStar cT cstar γ h))
  have hcut : cut = cv := ite_eq_left rfl
  have hdom : ∀ᵐ ω ∂completedLaw M, Y ω ≤ ∑' α, E.coeff α ω * Z α ω := by
    simpa only [Z, hcut] using E.dominates
  refine wtChildren_lintegral_rpow_mul_le (outsideSigma_le_completedSigma M v)
    hp hflat hΦ hΦ4 E.measurable_coeff (fun α ↦ (hIndex α).1) (fun α ↦ (hIndex α).2.1)
    (fun α ↦ (hIndex α).2.2.1) (A := ENNReal.ofReal Ctr * R ^ (1 / p)) (t := P) hdom ?_
  intro α
  filter_upwards [(hIndex α).2.2.2.2] with ω hω
  refine hω.trans_eq ?_
  have hscale (x t : ℝ≥0∞) : (ENNReal.ofReal Ctr * x ^ (1 / p) * t) ^ p =
      (ENNReal.ofReal Ctr * t) ^ p * x := by
    rw [mul_right_comm, ENNReal.mul_rpow_of_nonneg _ (x ^ (1 / p)) hp₀.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
  rw [hscale]

/-- The integrated child-root estimate of AZ §8, lines 726–728, at every top
above the window, in the pressure range. -/
theorem exists_wtChildren_child_bound_of_if_top_of_one_le
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ top : ℤ, v.scale ≤ top →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p top v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p := by
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_bound_of_if_top_of_rarePower d hd hcstar
  refine ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, fun Cδ hCδ cT hcT ↦ ?_⟩
  intro s₀ CX δcnt ε₀ hs hCX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  obtain ⟨Cfr, hCfr, H⟩ := H hκ hs hCX hδ hε Nstar aStar D N hN hND hcap hNs (β := 1 / 4)
    ⟨by norm_num, le_rfl⟩ (by simpa only [one_div_mul_eq_div] using (max_lt_iff.1 hN4).1)
    (max_lt_iff.1 hN4).2
  exact ⟨Cfr, hCfr, fun Ct hCt ↦ exists_pressureRange_of_rarePower hκ.1 (H hCδ hcT hCt)⟩

/-- The integrated child-root estimate used in AZ 08:726–728 at order at least one. -/
theorem exists_wtChildren_child_bound_of_one_le (d : ℕ)
    [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Ctr ≥ (1 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ ≥ (1 : ℝ), ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e' : Vec d), vecNorm e' = 1 →
    ∀ (b : ℕ) (v : Window d), v.scale = residueScale n h r b →
    ∀ (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T → IsAdapted n h r b T →
    ∀ (Y : (ℤ → ShellField d) → ℝ≥0∞) (ι : Type) [Countable ι]
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι Y),
      (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
      ∫⁻ ω, Y ω ^ p * flatObservable (sigmaBar M) Cδ M.nu n e' p (v.scale + h) v ω
          ∂completedLaw M ≤
        (9 * (ENNReal.ofReal Ctr *
              robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ^ (1 / p)) *
          E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal (4 * p))) ^ p := by
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ, hCδ, htop⟩ :=
    exists_wtChildren_child_bound_of_if_top_of_one_le d hd hcstar hκ
  refine ⟨Ctr, hCtr, cb, hcb, Cδ, hCδ, ?_⟩
  intro cT hcT s₀ CX δcnt ε₀ hs hX hδ hε Nstar aStar D N hN hND Estar hcap hNs hN4
  rcases htop Cδ le_rfl cT hcT hs hX hδ hε Nstar aStar D N hN hND hcap hNs hN4 with ⟨Cfr, hCfr, hfr⟩
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  rcases hfr Ct hCt with ⟨c₀, hc₀, hcRange⟩
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc
  rcases hcRange c hc with ⟨γ₀, hγ₀, hγRange⟩
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hT
  exact hγRange hr M hM hrot h hh n r hrh e' he' b v hv cv T hroot hT
    (v.scale + h) (le_add_of_nonneg_right (Int.natCast_nonneg h))

end AnomalousScaling.Weighted
