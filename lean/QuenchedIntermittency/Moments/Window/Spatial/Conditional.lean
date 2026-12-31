module

public import QuenchedIntermittency.Moments.Window.Spatial.WeightMeasurable
public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Second.OrderRange
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
import QuenchedIntermittency.Moments.Window.Spatial.RootError
import QuenchedIntermittency.Moments.Window.Spatial.RootWeight
import QuenchedIntermittency.Moments.Window.Max.Root
import AnomalousScaling.Ext.Roots.LowOrderProfile
import AnomalousScaling.Ext.Tree.ChildBound
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Children.TreeChild
import QuenchedIntermittency.Moments.Window.Spatial.CondFactor
import AnomalousScaling.Weighted.Tree.Estimate

/-!
# The conditional window estimate

Step 3 of Proposition 5.4(b), first with the robust maximum of AZ in place of the structure
function.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.Second
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The conditional root estimate at orders at least `a ≥ 1`. Its input
is AZ's arbitrary-top Gaussian child estimate on that same range. -/
theorem qiwinB5_root_conditional_of_gaussian_child_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {a : ℝ} (ha : 1 ≤ a)
    (hChild :
    ∃ Ctr ≥ (1 : ℝ), ∃ Csl ≥ (1 : ℝ), ∃ csg > (0 : ℝ), ∃ cbT ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cbT,
    ∀ {s₀ CX δcnt ε₀ : ℝ}, s₀ ∈ Set.Ioc 0 (1 / 32) → 1 ≤ CX → δcnt ∈ Set.Ioc 0 1 →
    ε₀ ∈ Set.Ioc 0 (1 / 4) → ∀ (Nstar aStar D N : ℕ), 1 ≤ Nstar → 2 * N ≤ D →
    ∀ {Estar : ℝ}, splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    ∃ Cfr ≥ (1 : ℝ), ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ orderRange a κ c γ₀ →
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
            robustMax M M.nu γ θ₁ n h r e' p ((b : ℤ) - 1) * Ξ ω * Φ ω) :
    ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cb, ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ orderRange a κ c γ₀ →
    p * γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ (b : ℕ) (w : Window d), w.scale = residueScale n h r b → w.rot = 1 →
    ∀ top : ℤ, w.scale ≤ top →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[sigmaGT M w.scale] G ∧
        (∫⁻ ω, G ω ^ (20 : ℕ) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (20 : ℕ) ∧
        ∀ e : Vec d, vecNorm e = 1 → ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M w.scale ≤ g → g ≤ outsideSigma M w →
        @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M,
          condLExp g (completedLaw M)
            (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale top (fun _ : Fin 1 ↦ w.centre) η) ^ p *
              flatObservable (sigmaBar M) Cδ M.nu n e p top w η) ω ≤
          ENNReal.ofReal C ^ p *
            robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e p ((b : ℤ) - 1) * G ω := by
  obtain ⟨Ctr, hCtr, Csl, hCsl, csg, hcsg, cb, hcb, Cδ₀, hCδ₀, HT⟩ :=
    hChild
  obtain ⟨Cz, γz, hCz, hγz, HZ⟩ :=
    qiwinB3_root_error_of_one_le hd hcstar.1 (show 0 < csg / 1024 by positivity)
  obtain ⟨γP, hγP, HP⟩ := tProfile_rStar_le_of_one_le hκ.1 hcstar.1
  have hs₀ : (1 / 32768 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 32) := by norm_num [Set.mem_Ioc]
  have hspos : 0 < (1 / 32768 : ℝ) * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let E₀ := splitRareExponent d 1 32
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max 2 (max ((E₀ + max 1 (20 * Real.log 3 / κ)) / ((1 / 32768) * Real.log 3))
      (4 * max (E₀ * κ / Real.log 3 + 20) (E₀ / Real.log 3 + 2))))
  have hD : 3 ≤ 2 * N := by
    have h := (le_max_left ..).trans_lt hN
    exact_mod_cast (show (3 : ℝ) ≤ 2 * N by linarith)
  have hN₁ : E₀ + max 1 (20 * Real.log 3 / κ) < N * (1 / 32768) * Real.log 3 := by
    simpa only [mul_assoc] using (div_lt_iff₀ hspos).1
      ((le_max_left ..).trans_lt ((le_max_right ..).trans_lt hN))
  have hN₂ : max (E₀ * κ / Real.log 3 + 20) (E₀ / Real.log 3 + 2) < (N : ℝ) / 4 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    rw [mul_comm _ (4 : ℝ)]
    exact (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hN)
  obtain ⟨Csize, γsize, hCsize, hγsize, HS⟩ :=
    qiwinA_conditional_size_root_of_one_le d hd hcstar.1 hκ.1 hs₀ (ε₀ := 1 / 4) ⟨by norm_num, by norm_num⟩
      (δcnt := 1) ⟨one_pos, le_rfl⟩ (CX := 1) zero_le_one (2 * N) 32
  refine ⟨cb, hcb, Cδ₀, hCδ₀, fun Cδ hCδ cT hcT ↦ ?_⟩
  obtain ⟨Ctree, hCtree, HT⟩ := HT Cδ hCδ cT hcT hs₀ (CX := 1) le_rfl (δcnt := 1)
    ⟨one_pos, le_rfl⟩ (ε₀ := 1 / 4) ⟨by norm_num, le_rfl⟩ 10 32 (2 * N) N
    (by norm_num) le_rfl (Estar := E₀) le_rfl hN₁ hN₂
  let Ct := max Ctree Csize
  have hCt : 1 ≤ Ct := hCtree.trans (le_max_left ..)
  have hcT1 : cT ≤ 1 := hcT.2.trans hcb.2
  obtain ⟨c₀, hc₀, HT⟩ := HT Ct (le_max_left ..)
  let A := (4 * Ct) ^ (3 : ℕ)
  have hA : 1 ≤ A := one_le_pow₀ (by dsimp only [Ct]; linarith)
  refine ⟨9 * (Cz * (Ctr * A)), (by norm_num : (1 : ℝ) ≤ 9).trans
    (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hCz (one_le_mul_of_one_le_of_one_le hCtr hA))), c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γT, hγT, HT⟩ := HT c hc
  refine ⟨min γT (min γsize (min γz γP)), ⟨lt_min hγT.1 (lt_min hγsize.1 (lt_min hγz hγP)),
    (min_le_left ..).trans hγT.2⟩, ?_⟩
  intro γ p hr hpγ M hM hrot h hh n r hrh b w hw hrotw top htop
  obtain rfl : M.gamma = γ := hM.1
  have rangeT : (M.gamma, p) ∈ orderRange a κ c γT :=
    ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩
  have hrest := hr.2.1.trans (min_le_right γT (min γsize (min γz γP)))
  have rangeS : (M.gamma, p) ∈ pressureRange κ c γsize :=
    ⟨hr.1, hrest.trans (min_le_left ..), ha.trans hr.2.2.1, hr.2.2.2⟩
  have hrest' := hrest.trans (min_le_right γsize (min γz γP))
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 10) hw
  have hcut : treeCutoff h w w.scale w = w.scale := ite_eq_left rfl
  let θ := thetaOne cT cstar M.gamma h
  let CΦ := phiCoefficient Csl (chiConstant d) (badConstant d h)
  let ψ := windowShellSum M.gamma top w
  let Φ := fun ω ↦ ENNReal.ofReal (phiWeight csg θ CΦ p (ψ ω))
  let E := fun ω ↦ ENNReal.ofReal (Real.exp (csg / 1024 * ψ ω ^ 2))
  let G := fun ω ↦ ENNReal.ofReal (Real.exp (csg / 1024 * ψ ω ^ 2) * phiWeight csg θ CΦ p (ψ ω))
  have hEΦ (ω) : G ω = E ω * Φ ω := ENNReal.ofReal_mul (Real.exp_nonneg _)
  have hE1 (ω) : 1 ≤ E ω := by
    change 1 ≤ ENNReal.ofReal (Real.exp _)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  obtain ⟨hΦ, hG⟩ := qiwinB4_measurable_weights M w M.gamma csg θ CΦ p top
  have hψg : Measurable[sigmaGT M w.scale] ψ := qiwin_measurable_windowShellSum M w M.gamma top
  have hψ := hψg.mono ((show sigmaGT M w.scale ≤ outsideSigma M w from le_sup_left).trans
    (outsideSigma_le_completedSigma M w)) le_rfl
  have hE : Measurable[sigmaGT M w.scale] E :=
    (((hψg.pow_const 2).const_mul (csg / 1024)).exp).ennreal_ofReal
  have hbase := HT rangeT M hM hrot h hh n r hrh (Pi.single 0 1) (by simp [vecNorm]) b w hw w.scale T hroot hT top htop
  have hθ : 0 ≤ θ := by dsimp [θ, thetaOne]; exact mul_nonneg (mul_nonneg (mul_nonneg hcT.1.le
    (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))) (inv_nonneg.mpr (by positivity))
  have hCΦ : 0 ≤ CΦ := by dsimp [CΦ, phiCoefficient, chiConstant, badConstant]; positivity
  refine ⟨G, hG, @qiwinB3_root_weight_moment _ (completedSigma M) (completedLaw M) ψ hψ csg θ CΦ p hcsg.le hθ hCΦ hbase.2.2.2.1 hbase.2.2.1,
    fun e he g hgt hg hind ↦ ?_⟩
  have H := HT rangeT M hM hrot h hh n r hrh e he b w hw w.scale T hroot hT top htop
  dsimp only at H
  obtain ⟨_, _, _, _, ς, F, HF⟩ := H
  let rs := rStar cT cstar M.gamma h
  let ρ := radiusProfile Ct p M.gamma rs
  let S := if w.scale = bottomScale n h r b then ∅
    else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
  let Q := childWeightBound d M.gamma h
  let Y := fun (i : PureIndex RootAtom) ↦ i.eval (rootCountExp M.nu (sigmaBar M) 1 1 (1 / 4) h T w w.scale)
    (rootError M.nu M.gamma (sigmaBar M) w w.scale (1 / 32768) rs)
  let K := robustMax M M.nu M.gamma θ n h r e p ((b : ℤ) - 1)
  let L := flatObservable (sigmaBar M) Cδ M.nu n e p top w
  have hΦg : Measurable[g] Φ := hΦ.mono hgt le_rfl
  have hcomp := outsideSigma_le_completedSigma M w
  have hstep (i : PureIndex RootAtom) (hi : i.factors.length ≤ 2 * N) (hrate : i.rate ≤ 32) :
      ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M) (fun η ↦ Y i η ^ p * L η) ω ≤
        3 * (ENNReal.ofReal Ctr * i.profile 1 ρ) ^ p * K * Φ ω := by
    obtain ⟨hmom, _, hΞ, _, hcond⟩ := HF i hi hrate
    have hz := HS (hc.2.trans hc₀.2) rangeS M hM hrot hcT.1 (le_max_right Ctree Csize) h hh T w (treeCutoff h w w.scale w)
      (by rw [hcut]) i hi hrate (ENNReal.ofReal ς) Q S id (fun z k ↦ F z i k)
      (fun z hz k ↦ (hmom z hz k).1) (fun z hz k ↦ (hmom z hz k).2) g hg (by rwa [hcut])
    simpa only [hcut, mul_assoc] using qiwinB5_pull_root hg hcomp hΞ hΦg hcond hz
  have hpρ : ρ 0 ≤ ENNReal.ofReal (4 * Ct) := by
    have h := HP M.gamma hr.1 (hrest'.trans (min_le_right ..)) h hh cT hcT.1.le hcT1 Ct p
      (zero_le_one.trans hCt) hp
    have hs : Real.sqrt (p * M.gamma) ≤ 1 := Real.sqrt_le_one.2 hpγ
    simpa [ρ, radiusProfile, rs] using ENNReal.ofReal_le_ofReal
      (h.trans (mul_le_of_le_one_right (by positivity : 0 ≤ 4 * Ct) hs))
  have hA' : ρ 0 ^ 3 ≤ ENNReal.ofReal A :=
    (pow_le_pow_left' hpρ 3).trans_eq (ENNReal.ofReal_pow (by positivity) 3).symm
  have hn : n + 2 ≤ w.scale := by
    rw [hw, residueScale]
    have : (0 : ℤ) ≤ (b : ℤ) * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hLm : Measurable[completedSigma M] L :=
    (wtChildren_measurable_flatObservable M Cδ e top hn hp0).mono (pi_le_completedSigma M) le_rfl
  have hYm : Measurable[completedSigma M] (Y (qiwin_corIndex 3)) := by
    simpa only [hcut] using (HF (qiwin_corIndex 3) (by simpa [qiwin_corIndex] using hD) (by simp [qiwin_corIndex])).2.1
  let K' := ENNReal.ofReal (Ctr * A) ^ p * K
  have hstep' (k : ℕ) (hk : k ≤ 2 * N) (hkA : ρ 0 ^ k ≤ ENNReal.ofReal A) :
      ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M)
        (fun η ↦ Y (qiwin_corIndex k) η ^ p * L η) ω ≤ 3 * K' * Φ ω := by
    refine (hstep (qiwin_corIndex k) (by simpa [qiwin_corIndex] using hk)
      (by simp [qiwin_corIndex])).mono fun ω ho ↦ ho.trans ?_
    rw [qiwin_corIndex_profile, show 3 * K' = 3 * ENNReal.ofReal (Ctr * A) ^ p * K by
      simp only [K', mul_assoc], ENNReal.ofReal_mul (zero_le_one.trans hCtr)]
    gcongr
  have hb₀ := hstep' 0 (Nat.zero_le _) (by simpa using hA)
  simp only [Y, qiwin_corIndex_eval, pow_zero, ENNReal.one_rpow, one_mul] at hb₀
  have hfin := qiwin_condLExp_factor_le (J := ENNReal.ofReal Cz ^ p) (hg.trans hcomp) hLm (hYm.pow_const p)
    (hE.mono hgt le_rfl) hE1 (fun ω ↦ by
      refine (HZ hr.1 (hrest'.trans (min_le_left ..)) M hM hp hpγ w hrotw htop rs ω).trans_eq ?_
      simp only [Y, qiwin_corIndex_eval]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [E, ψ]) hb₀ (hstep' 3 hD hA')
  filter_upwards [hfin] with ω hω
  refine hω.trans ?_
  rw [← hEΦ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_mul (zero_le_one.trans hCz),
    ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0]
  have h9 : (9 : ℝ≥0∞) ≤ ENNReal.ofReal 9 ^ p := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 9) hp
  refine (mul_le_mul' (mul_le_mul' h9 le_rfl) le_rfl).trans_eq ?_
  dsimp only [K']
  simp only [mul_assoc]
  rfl

/-- The Step 3 root bound before comparing the robust maximum to the structure function.
The window factor uses the singleton replacement error and the maximal observable in
one direction. The weight is measurable on the upper shells and has twentieth moment
at most `3^20`. -/
theorem qiwinB5_root_conditional (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cb, ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    p * γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ (b : ℕ) (w : Window d), w.scale = residueScale n h r b → w.rot = 1 →
    ∀ top : ℤ, w.scale ≤ top →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[sigmaGT M w.scale] G ∧
        (∫⁻ ω, G ω ^ (20 : ℕ) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (20 : ℕ) ∧
        ∀ e : Vec d, vecNorm e = 1 → ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M w.scale ≤ g → g ≤ outsideSigma M w →
        @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M,
          condLExp g (completedLaw M)
            (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale top (fun _ : Fin 1 ↦ w.centre) η) ^ p *
              flatObservable (sigmaBar M) Cδ M.nu n e p top w η) ω ≤
          ENNReal.ofReal C ^ p *
            robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e p ((b : ℤ) - 1) * G ω := by
  exact qiwinB5_root_conditional_of_gaussian_child_bound d hd hcstar hκ (a := 2) one_le_two
    (exists_wtChildren_child_pointwise_gaussian_of_if_top p_wt_tree d hd hcstar hκ)

/-- The arbitrary-top conditional root bound in the pressure range. -/
theorem qiwinB5_root_conditional_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∀ cT ∈ Set.Ioc (0 : ℝ) cb, ∃ C ≥ (1 : ℝ), ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ p : ℝ}, (γ, p) ∈ orderRange 1 κ c γ₀ →
    p * γ ≤ 1 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
    ∀ (b : ℕ) (w : Window d), w.scale = residueScale n h r b → w.rot = 1 →
    ∀ top : ℤ, w.scale ≤ top →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞,
        Measurable[sigmaGT M w.scale] G ∧
        (∫⁻ ω, G ω ^ (20 : ℕ) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (20 : ℕ) ∧
        ∀ e : Vec d, vecNorm e = 1 → ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M w.scale ≤ g → g ≤ outsideSigma M w →
        @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M,
          condLExp g (completedLaw M)
            (fun η ↦ ENNReal.ofReal (qiresampleZ M w.scale top (fun _ : Fin 1 ↦ w.centre) η) ^ p *
              flatObservable (sigmaBar M) Cδ M.nu n e p top w η) ω ≤
          ENNReal.ofReal C ^ p *
            robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e p ((b : ℤ) - 1) * G ω := by
  exact qiwinB5_root_conditional_of_gaussian_child_bound d hd hcstar hκ (a := 1) le_rfl
    (exists_wtChildren_child_pointwise_gaussian_of_if_top_of_one_le d hd hcstar hκ)

end QuenchedIntermittency.Moments
