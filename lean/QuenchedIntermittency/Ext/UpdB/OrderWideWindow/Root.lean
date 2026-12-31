module

public import QuenchedIntermittency.Moments.Window.Spatial.Factors
public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Root.Defs.Expansion
import QuenchedIntermittency.Ext.UpdB.Extended.WindowMoments
import QuenchedIntermittency.Ext.Window.DirectionMoment
import QuenchedIntermittency.Moments.Window.Spatial.CondFactor
import QuenchedIntermittency.Moments.Window.Spatial.RootError
import QuenchedIntermittency.Moments.Window.Spatial.RootStructure
import QuenchedIntermittency.Moments.Window.Spatial.RootWeight
import QuenchedIntermittency.Moments.Window.Spatial.WeightMeasurable
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.HighOrder.Child.Window
import AnomalousScaling.Ext.Roots.LowOrderProfile
import AnomalousScaling.Ext.Tree.ChildBound
import AnomalousScaling.Prelim.Pullback.Haar
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import IntermittentField.Block.Objects.Scales
import IntermittentField.Exponents.Second.Step

/-!
# The conditional bound of a window factor at the orders `p ≤ Λ γ ^ (-1/2)`

`sections/12-order.tex`, Step 8.1 (ii): Step 3 of the proof of Proposition 5.4(b) with a fixed `R`, at the orders
`p ∈ [2, Λ γ ^ (-1/2)]` and with the error of the window at the order `t ∈ [p/2, 5p/4]`. The majorant is the running
maximum of the structure functions, and there is no condition on the molecular scale. The index which lists the
canonical root error four times bounds the power `t` of the error, since `3 t ≤ 4 p`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- For small `γ` the orders `p ≤ Λ γ ^ (-1/2)` satisfy `√(pγ) ≤ γ ^ (1/8)` and `K p γ ≤ 1`, for any fixed `K ≥ 0`. -/
theorem orderWideWindow_range (Λ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ γ ∈ Set.Ioc 0 γ₀, ∀ p : ℝ, p ≤ Λ * γ ^ (-(1 / 2) : ℝ) →
      Real.sqrt (p * γ) ≤ γ ^ (1 / 8 : ℝ) ∧ K * (p * γ) ≤ 1 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + |Λ| * (1 + K) := ⟨_, rfl⟩
  have hΛK : 0 ≤ |Λ| * K := by positivity
  have hA₁ : 1 ≤ A := by rw [hA]; exact le_add_of_nonneg_right (by positivity)
  have hAΛ : |Λ| ≤ A := by linarith only [hA, hΛK]
  have hAK : K * |Λ| ≤ A := by linarith only [hA, abs_nonneg Λ]
  have hA₀ : 0 < A := zero_lt_one.trans_le hA₁
  refine ⟨A⁻¹ ^ (4 : ℝ), ⟨by positivity, Real.rpow_le_one (by positivity)
    (inv_le_one_of_one_le₀ hA₁) (by norm_num)⟩, fun γ hγ p hp ↦ ?_⟩
  have hγ₁ : γ ≤ 1 := hγ.2.trans (Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hA₁) (by norm_num))
  have hquarter : A * γ ^ (1 / 4 : ℝ) ≤ 1 := by
    have h := Real.rpow_le_rpow hγ.1.le hγ.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h
    exact (mul_le_mul_of_nonneg_left h hA₀.le).trans_eq (mul_inv_cancel₀ hA₀.ne')
  have hpγ : p * γ ≤ |Λ| * γ ^ (1 / 2 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hp hγ.1.le).trans ?_
    rw [mul_assoc, ← Real.rpow_add_one hγ.1.ne', show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (le_abs_self Λ) (Real.rpow_nonneg hγ.1.le _)
  have hsplit : γ ^ (1 / 2 : ℝ) = γ ^ (1 / 4 : ℝ) * γ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hγ.1]
    norm_num
  have hq₀ : 0 ≤ γ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hγ.1.le _
  have hbound (x : ℝ) (hx : x ≤ A) : x * γ ^ (1 / 2 : ℝ) ≤ γ ^ (1 / 4 : ℝ) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_of_le_one_left hq₀ ((mul_le_mul_of_nonneg_right hx hq₀).trans hquarter)
  constructor
  · refine Real.sqrt_le_iff.2 ⟨Real.rpow_nonneg hγ.1.le _, (hpγ.trans (hbound _ hAΛ)).trans_eq ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.1.le]
    norm_num
  · calc K * (p * γ) ≤ K * (|Λ| * γ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hpγ hK
      _ ≤ γ ^ (1 / 4 : ℝ) := by rw [← mul_assoc]; exact hbound _ hAK
      _ ≤ 1 := Real.rpow_le_one hγ.1.le hγ₁ (by norm_num)

/-- The maximum of the structure functions along the residue of `l` in a unit direction `u`, against the
running maximum in a fixed unit direction `e`. -/
theorem orderWideWindow_runningMax {d : ℕ} [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hrot : IsRotationInvariant M) {p : ℝ} (hp : 1 ≤ p) {n l : ℤ} (hn : n + 2 ≤ l) {h r b : ℕ}
    (hl : l = residueScale n h r b) {e u : Vec d} (he : vecNorm e = 1) (hu : vecNorm u = 1) :
    max (structureFunction M n u u p (n + 2))
        ((Finset.range b).sup fun a ↦ structureFunction M n u u p (residueScale n h r a)) ≤
      ENNReal.ofReal ((d : ℝ) ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) := by
  have hdir (s : ℤ) (hs : n + 2 ≤ s) (hsl : s ≤ l) : structureFunction M n u u p s ≤
      ENNReal.ofReal ((d : ℝ) ^ p) * (Finset.Icc (n + 2) l).sup (structureFunction M n e e p) := by
    have hp₀ : 0 < p := zero_lt_one.trans_le hp
    refine le_trans ?_ (mul_le_mul' le_rfl (Finset.le_sup (Finset.mem_Icc.2 ⟨hs, hsl⟩)))
    rw [structureFunction_eq_cellAvg_of_pos M hrot hs hu hu hp₀,
      structureFunction_eq_cellAvg_of_pos M hrot hs he he hp₀]
    exact qwindow_structureFn_direction_le_of_one_le hd hcstar M hM hrot hp hs he hu
  refine max_le (hdir _ le_rfl hn) (Finset.sup_le fun a ha ↦ hdir _ ?_ ?_)
  · unfold residueScale
    linarith only [show (0 : ℤ) ≤ r + a * h by positivity]
  · rw [hl]
    unfold residueScale
    gcongr
    exact (Finset.mem_range.1 ha).le

/-- **The conditional bound of a window factor at the wide orders** (`12-order.tex`, Step 8.1 (ii)). For a window of
rotation `1` and scale at least `n + 2`, the error at the order `t ∈ [p/2, 5p/4]` times the maximal observables in the
coordinate directions at the order `p` has the conditional expectation at most `C ^ p S G`, where `S` is the running
maximum of the structure functions and the weight `G` depends on the shells above the window, with
`E[G ^ (2 R)] ≤ 3 ^ (2 R)`. -/
theorem orderWideWindow_root (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) {R : ℝ} (hR : 1 ≤ R) (Λ : ℝ) :
    ∃ Cδ₀ ≥ (1 : ℝ), ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ C ≥ (1 : ℝ), ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (Λ * γ ^ (-(1 / 2) : ℝ)),
    ∀ t ∈ Set.Icc (p / 2) (5 / 4 * p),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e : Vec d), vecNorm e = 1 → ∀ w : Window d, n + 2 ≤ w.scale → w.rot = 1 →
    ∀ m : ℤ, w.scale ≤ m →
      ∃ G : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M w.scale] G ∧
        (∫⁻ ω, G ω ^ (2 * R) ∂completedLaw M) ≤ (3 : ℝ≥0∞) ^ (2 * R) ∧
        ∀ g : MeasurableSpace (ℤ → ShellField d),
        sigmaGT M w.scale ≤ g → g ≤ outsideSigma M w →
        @Indep _ (localSigma M w w.scale) g (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M,
          condLExp g (completedLaw M) (qiwin_factor_of_orders M Cδ n m t p w) ω ≤
            ENNReal.ofReal C ^ p *
              (Finset.Icc (n + 2) w.scale).sup (structureFunction M n e e p) * G ω := by
  obtain ⟨CM, hCM, cb, hcb, Hrob⟩ := robustMax_le_structureMax_of_rarePower hd hcstar
  obtain ⟨Ctr, hCtr, Csl, hCsl, csg₀, hcsg₀, cbT, hcbT, Cδ₀, hCδ₀, Htree⟩ :=
    exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower d hd hcstar
  have hκ : (3 / 4 : ℝ) ∈ Set.Ioo (2 / 3) 1 := by norm_num
  have hβ : (1 / 8 : ℝ) ∈ Set.Ioc 0 (1 / 4) := by norm_num [Set.mem_Ioc]
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  -- the coefficient of the weight and the rate of the exponential in the bound of the error
  obtain ⟨csg, hcsg⟩ : ∃ csg : ℝ, csg = csg₀ / (16 * R) := ⟨_, rfl⟩
  have hcsg' : 0 < csg := by rw [hcsg]; positivity
  have hcsgR : csg₀ / (2 * R) = 8 * csg := by rw [hcsg]; field_simp; norm_num
  have hcsg_le : csg ≤ csg₀ := by rw [hcsg]; exact div_le_self hcsg₀.le (by linarith only [hR])
  have hcT : min cb cbT ∈ Set.Ioc 0 cbT := ⟨lt_min hcb.1 hcbT.1, min_le_right ..⟩
  obtain ⟨γ₁, hγ₁, Hrob⟩ := Hrob hκ hβ (min cb cbT) ⟨hcT.1, min_le_left ..⟩
  obtain ⟨N, hN, hNβ, hNcap⟩ := leaf_choose_threshold_rarePower (κ := 3 / 4) (s₀ := 1 / 32)
    (E := splitRareExponent d 1 1) (by norm_num) hβ.1
  obtain ⟨Ct, hCt, Htree⟩ := Htree hκ (s₀ := 1 / 32) (by norm_num [Set.mem_Ioc]) (CX := 1) le_rfl
    (δcnt := 1) (by norm_num) (ε₀ := 1 / 4) (by norm_num) 1 1 (2 * N + 4) N le_rfl (by omega) le_rfl
    hN hβ hNβ hNcap
  obtain ⟨Cz, γz, hCz, hγz, HZ⟩ := qiwinB3_root_error_of_one_le hd hcstar.1 hcsg'
  obtain ⟨γP, hγP, HP⟩ := tProfile_rStar_le_of_one_le hκ.1 hcstar.1
  obtain ⟨γr, hγr, Hr⟩ := orderWideWindow_range Λ (K := 5 / 4) (by norm_num)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (4 * Ct) ^ (4 : ℕ) := ⟨_, rfl⟩
  have hA : 1 ≤ A := by rw [hAdef]; exact one_le_pow₀ (by linarith only [hCt])
  have hCT : 1 ≤ 9 * ((2 * Cz ^ 2) * (Ctr * A)) := by
    have h₁ := one_le_mul_of_one_le_of_one_le hCtr hA
    have h₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCz (n := 2)) h₁
    linarith only [h₂]
  refine ⟨Cδ₀, hCδ₀, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, Htree⟩ := Htree hCδ hcT le_rfl ⟨hcsg', hcsg_le⟩ (m := 2 * R)
    (by linarith only [hR]) (by
      rw [hcsg, show 2 * R * (csg₀ / (16 * R) / 128) = csg₀ / 1024 by field_simp; norm_num]
      linarith only [hcsg₀])
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨(d : ℝ) ^ 2 * (9 * ((2 * Cz ^ 2) * (Ctr * A)) * CM),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_mul_of_one_le_of_one_le hCT hCM),
    min (min γ₁ γ₂) (min γz (min γP γr)),
    ⟨lt_min (lt_min hγ₁.1 hγ₂.1) (lt_min hγz (lt_min hγP hγr.1)),
      (min_le_left ..).trans ((min_le_left ..).trans hγ₁.2)⟩, ?_⟩
  intro γ hγ p hp t ht M hM hrot n e he w hn hw top htop
  obtain rfl : M.gamma = γ := hM.1
  obtain ⟨⟨hle₁, hle₂⟩, hlez, hleP, hler⟩ : (M.gamma ≤ γ₁ ∧ M.gamma ≤ γ₂) ∧ M.gamma ≤ γz ∧
      M.gamma ≤ γP ∧ M.gamma ≤ γr := by simpa only [le_min_iff] using hγ.2
  have hp₁ : 1 ≤ p := one_le_two.trans hp.1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp₁
  have ht₁ : 1 ≤ t := by linarith only [hp.1, ht.1]
  obtain ⟨hpow, hpγ⟩ := Hr M.gamma ⟨hγ.1, hler⟩ p hp.2
  have htγ : t * M.gamma ≤ 1 :=
    (mul_le_mul_of_nonneg_right ht.2 hγ.1.le).trans (by linarith only [hpγ])
  have hpγ' : p * M.gamma ≤ 1 := by
    linarith only [hpγ, mul_nonneg hp₀ hγ.1.le]
  -- the residue of the scale of the window
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (h : ℤ) = blockLength (3 / 4) M.gamma := ⟨_, Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)))⟩
  have hh₀ : 0 < (h : ℤ) := by
    have := AnomalousScaling.Range.four_le_block_length hγ.1 (hle₁.trans hγ₁.2) hκ.1 hh
    omega
  obtain ⟨r, b, -, hres, -, -⟩ := bkobj_residue (j₀ := 0) (j₁ := 0) hh₀
    (n := n) (m := w.scale) (by simpa using hn)
  have hrh : (r : ℕ) < h := r.isLt
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) hres
  have hcut : treeCutoff h w w.scale w = w.scale := ite_eq_left rfl
  have hcomp := outsideSigma_le_completedSigma M w
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = thetaOne (min cb cbT) cstar M.gamma h := ⟨_, rfl⟩
  obtain ⟨CΦ, hCΦdef⟩ : ∃ CΦ : ℝ, CΦ = phiCoefficient Csl (chiConstant d) (badConstant d h) :=
    ⟨_, rfl⟩
  have hθ : 0 ≤ θ := by
    have := hcT.1.le
    rw [hθdef]
    unfold thetaOne
    positivity
  have hCΦ : 0 ≤ CΦ := by
    have := zero_le_one.trans hCsl
    rw [hCΦdef]
    unfold phiCoefficient chiConstant badConstant
    positivity
  let ψ := windowShellSum M.gamma top w
  let Φ := fun ω ↦ ENNReal.ofReal (phiWeight csg θ CΦ p (ψ ω))
  let E := fun ω ↦ ENNReal.ofReal (Real.exp (csg * ψ ω ^ 2))
  let G := fun ω ↦ ENNReal.ofReal (Real.exp (csg * ψ ω ^ 2) * phiWeight csg θ CΦ p (ψ ω))
  have hEΦ (ω) : G ω = E ω * Φ ω := ENNReal.ofReal_mul (Real.exp_nonneg _)
  have hE1 (ω) : 1 ≤ E ω := by
    change 1 ≤ ENNReal.ofReal (Real.exp _)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  have hψ : Measurable[sigmaGT M w.scale] ψ := qiwin_measurable_windowShellSum M w M.gamma top
  have hE : Measurable[sigmaGT M w.scale] E := ((hψ.pow_const 2).const_mul csg).exp.ennreal_ofReal
  obtain ⟨hΦ, hG⟩ := qiwin_measurable_weights_of_rate M w csg M.gamma csg θ CΦ p top
  have Htree (u : Vec d) (hu : vecNorm u = 1) := Htree ⟨hγ.1, hle₂⟩ hp₁ hpow M hM hrot h hh n r hrh u hu
    b w hres w.scale T hroot hT top htop
  dsimp only at Htree
  rw [← hθdef, ← hCΦdef] at Htree
  obtain ⟨-, -, hgauss, hrare, -⟩ := Htree e he
  refine ⟨G, hG, ?_, fun g hgt hg hind ↦ ?_⟩
  · refine @qiwin_root_weight_moment_of_order _ (completedSigma M) (completedLaw M) ψ
      (hψ.mono ((show sigmaGT M w.scale ≤ outsideSigma M w from le_sup_left).trans hcomp) le_rfl)
      csg₀ csg csg θ CΦ p (2 * R) hcsg'.le hθ hCΦ (by linarith only [hR]) ?_ ?_ hrare hgauss
    · rw [hcsgR]
      linarith only [hcsg']
    · rw [hcsgR]
      have : csg / (2 * (2 * R)) ≤ csg := div_le_self hcsg'.le (by linarith only [hR])
      linarith only [this, hcsg']
  refine qiwin_condLExp_coordinate_sum M Cδ hp₁ hn hCT hCM _ G g fun j ↦ ?_
  have hu : vecNorm (Pi.single j 1 : Vec d) = 1 := extwo_vecNorm_single j
  obtain ⟨-, -, -, -, ς, F, HF⟩ := Htree _ hu
  let rs := rStar (min cb cbT) cstar M.gamma h
  let ρ := radiusProfile Ct p M.gamma rs
  let Y := fun i : PureIndex RootAtom ↦ i.eval (rootCountExp M.nu (sigmaBar M) 1 1 (1 / 4) h T w w.scale)
    (rootError M.nu M.gamma (sigmaBar M) w w.scale (1 / 32) rs)
  let L := flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p top w
  let K := robustMax M M.nu M.gamma θ n h r (Pi.single j 1) p ((b : ℤ) - 1)
  have hρ : ρ 0 ≤ ENNReal.ofReal (4 * Ct) := by
    have h₁ := HP M.gamma hγ.1 hleP h hh (min cb cbT) hcT.1.le (hcT.2.trans hcbT.2) Ct p
      (zero_le_one.trans hCt) hp₁
    simpa [ρ, radiusProfile, rs] using ENNReal.ofReal_le_ofReal
      (h₁.trans (mul_le_of_le_one_right (by positivity : 0 ≤ 4 * Ct) (Real.sqrt_le_one.2 hpγ')))
  have hρ₄ : ρ 0 ^ 4 ≤ ENNReal.ofReal A := by
    rw [hAdef, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hρ 4
  have hlen (k : ℕ) (hk : k ≤ 4) : (qiwin_corIndex k).factors.length ≤ 2 * N + 4 := by
    simpa [qiwin_corIndex] using hk.trans (Nat.le_add_left 4 (2 * N))
  -- the tree bound for the empty index and for the index of degree four
  have hstep (k : ℕ) (hk : k ≤ 4) (hkA : ρ 0 ^ k ≤ ENNReal.ofReal A) :
      ∀ᵐ ω ∂completedLaw M, condLExp g (completedLaw M) (fun η ↦ Y (qiwin_corIndex k) η ^ p * L η) ω ≤
        3 * (ENNReal.ofReal (Ctr * A) ^ p * K) * Φ ω := by
    obtain ⟨-, -, hΞ, -, hsize, hcond⟩ := HF (qiwin_corIndex k) (hlen k hk) (Nat.zero_le _)
    refine (qiwinB5_pull_root hg hcomp hΞ (hΦ.mono hgt le_rfl) hcond
      (hsize g hg (by rwa [hcut]))).mono fun ω hω ↦ ?_
    simp only [hcut] at hω
    refine hω.trans (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp₀) le_rfl)) le_rfl)
    rw [qiwin_corIndex_profile, ENNReal.ofReal_mul (zero_le_one.trans hCtr)]
    exact mul_le_mul' le_rfl hkA
  have hb₀ := hstep 0 (Nat.zero_le _) (by simpa using hA)
  simp only [Y, qiwin_corIndex_eval, pow_zero, ENNReal.one_rpow, one_mul] at hb₀
  have hYm : Measurable[completedSigma M] (Y (qiwin_corIndex 4)) := by
    simpa only [hcut] using (HF (qiwin_corIndex 4) (hlen 4 le_rfl) (Nat.zero_le _)).2.1
  have hLm : Measurable[completedSigma M] L :=
    (wtChildren_measurable_flatObservable M Cδ _ top hn hp₀).mono (pi_le_completedSigma M) le_rfl
  -- the power `t` of the error of the window
  have hU (ω : ℤ → ShellField d) : ENNReal.ofReal (qiresampleZ M w.scale top (fun _ : Fin 1 ↦ w.centre) ω) ^ t ≤
      ENNReal.ofReal (2 * Cz ^ 2) ^ p * (1 + Y (qiwin_corIndex 4) ω ^ p + E ω) := by
    refine (HZ hγ.1 hlez M hM ht₁ htγ w hw htop rs ω).trans ?_
    simp only [Y, qiwin_corIndex_eval]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    generalize canonicalError M.nu M.gamma (sigmaBar M) w w.scale .cor (1 / 32) rs ω = X
    change ENNReal.ofReal Cz ^ t * (1 + X ^ (3 * t) + E ω) ≤ _
    have hX : X ^ (3 * t) ≤ 1 + X ^ (((4 : ℕ) : ℝ) * p) := by
      rcases le_total X 1 with hX₁ | hX₁
      · exact (ENNReal.rpow_le_one hX₁ (by linarith only [ht₁])).trans le_self_add
      · refine (ENNReal.rpow_le_rpow_of_exponent_le hX₁ ?_).trans le_add_self
        push_cast
        linarith only [ht.2, hp₀]
    have hCz' : ENNReal.ofReal Cz ^ t ≤ ENNReal.ofReal (Cz ^ 2) ^ p := by
      rw [ENNReal.ofReal_pow (zero_le_one.trans hCz), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      refine ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hCz) ?_
      push_cast
      linarith only [ht.2, hp₀]
    have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 2 ^ p := by
      simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_one] using
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp₁
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ hp₀,
      mul_comm (ENNReal.ofReal 2 ^ p), mul_assoc]
    refine mul_le_mul' hCz' (le_trans ?_ (mul_le_mul' h2 le_rfl))
    calc 1 + X ^ (3 * t) + E ω ≤ 1 + (1 + X ^ (((4 : ℕ) : ℝ) * p)) + E ω := by gcongr
      _ ≤ 1 + (1 + X ^ (((4 : ℕ) : ℝ) * p)) + E ω + (X ^ (((4 : ℕ) : ℝ) * p) + E ω) := le_self_add
      _ = 2 * (1 + X ^ (((4 : ℕ) : ℝ) * p) + E ω) := by ring
  have hK : K ≤ ENNReal.ofReal (CM ^ p) * (ENNReal.ofReal ((d : ℝ) ^ p) *
      (Finset.Icc (n + 2) w.scale).sup (structureFunction M n e e p)) := by
    have h₁ := Hrob ⟨hγ.1, hle₁⟩ hp₁ hpow M hM hrot h hh n r hrh _ _ hu hu b
    rw [← hθdef] at h₁
    exact h₁.trans (mul_le_mul' le_rfl
      (orderWideWindow_runningMax hd hcstar M hM hrot hp₁ hn hres he hu))
  filter_upwards [qiwin_condLExp_factor_le (hg.trans hcomp) hLm (hYm.pow_const p) (hE.mono hgt le_rfl)
    hE1 hU hb₀ (hstep 4 le_rfl hρ₄)] with ω hω
  refine hω.trans ?_
  rw [← hEΦ, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Cz ^ 2),
    ENNReal.mul_rpow_of_nonneg _ _ hp₀, ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  have h9 : (9 : ℝ≥0∞) ≤ ENNReal.ofReal 9 ^ p := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 9) hp₁
  refine mul_le_mul' ((mul_le_mul' h9 (mul_le_mul' le_rfl (mul_le_mul' le_rfl hK))).trans_eq ?_) le_rfl
  simp only [mul_assoc]

end QuenchedIntermittency
