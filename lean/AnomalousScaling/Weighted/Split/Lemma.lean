module

public import AnomalousScaling.Weighted.Defs.Decomposition
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Ext.HighOrder.Tree.Budgets
import AnomalousScaling.Ext.HighOrder.Tree.PureFactor
import AnomalousScaling.Weighted.Split.ErrorBranches
import AnomalousScaling.Weighted.Split.BandWeight
import AnomalousScaling.Weighted.Split.Assembly
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Weighted.Split.Numerics
import AnomalousScaling.Root.CountA.Regions
import AnomalousScaling.Prelim.Shared.Subdivision
import Mathlib.Data.Fintype.Powerset

/-! # Splitting at a child

AZ `l.wt.split` (sections/08-weighted.tex:485–508). The exceptional
multipliers are expanded only on branches that keep fewer than `N` errors.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

open Classical in
private theorem split_child_centre_mem {d h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) :
    (childWindow h w z).centre ∈ cube w.centre (w.scale - 2) := by
  have hz' : (fun i ↦ (z i : ℝ)) ∈ openCubeSet (originCube d (h : ℤ)) := by
    simpa only [cellIndex, Set.mem_ofPred_eq, zpow_zero, one_smul] using hz
  refine rootNear_mem_cube_iff.2 fun i ↦ ?_
  have hi : |(z i : ℝ)| < (3 : ℝ) ^ (h : ℤ) / 2 := by
    obtain ⟨hl, hu⟩ := mem_openCubeSet_originCube_iff.1 hz' i
    exact abs_lt.2 ⟨by linarith only [hl], by linarith only [hu]⟩
  have hpos : 0 < (3 : ℝ) ^ (w.scale - h - 2) := zpow_pos three_pos _
  simp only [childWindow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_pos hpos]
  refine (mul_lt_mul_of_pos_left hi hpos).trans_eq ?_
  rw [← mul_div_assoc, ← zpow_add₀ three_ne_zero]
  congr 2
  omega

private theorem split_fintype_powerIndex {β : Type*} [Fintype β] (n : ℕ) :
    Nonempty (Fintype (Expansion.PowerIndex β n)) := by
  induction n with
  | zero => exact ⟨inferInstanceAs (Fintype β)⟩
  | succ n ih =>
    obtain ⟨F⟩ := ih
    exact ⟨inferInstanceAs (Fintype (Expansion.PowerIndex β n × β))⟩

private theorem split_count_profile {Atom : Type*} (i : PureIndex Atom) (CX : ℝ)
    (ρ : ℕ → ℝ≥0∞) (a : ℕ) (hi : i.rate = 0) :
    ((⟨a, []⟩ : PureIndex Atom).append i).profile CX ρ =
      (⟨a, []⟩ : PureIndex Atom).profile CX ρ * i.profile 0 ρ := by
  simp only [PureIndex.append, hi, add_zero, List.nil_append, PureIndex.profile,
    List.map_nil, List.prod_nil, mul_one, Nat.zero_min, pow_zero, one_mul]

open Classical in
/-- **Splitting at a child** (AZ 08:485–489). The pure-factor moment holds for
both windows, and each of the three weights has a finite child decomposition
with the free-term and selected-profile bounds of (08:488). The orders are those with
`√(pγ) ≤ γ ^ β`, and the rare events are paid by `β N`. -/
theorem exists_weighted_child_split_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {CX δcnt ε₀ : ℝ} (hCX : 1 ≤ CX)
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (Nstar aStar D N : ℕ) (hNstar : 1 ≤ Nstar) (hND : 2 * N ≤ D)
    {Estar β : ℝ} (hβ : β ∈ Set.Ioc 0 (1 / 4)) (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hNβ : Estar * κ / Real.log 3 + 20 < β * N) (hNcap : Estar / Real.log 3 + 2 < (N : ℝ) / 4) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ {Ct cT cb : ℝ}, Cfr ≤ Ct → cT ∈ Set.Ioc 0 1 → cb ∈ Set.Ioc 0 1 →
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C * γ ^ b ∧
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (T : Finset ℤ) (w : Window d) (cw : ℤ), IsRoot h Nstar w cw T →
      ∀ (n : ℤ), n + 2 ≤ w.scale - h →
      ∀ z ∈ cellIndex d 0 h, (childWindow h w z).scale ∈ T →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        let v := childWindow h w z
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := i.profile CX ρ
        let Y := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma σ w cw s₀ rs)
        let Yv := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale)
          (rootError M.nu M.gamma σ v w.scale s₀ rs)
        let Q := childWeight M.nu M.gamma σ cb (thetaOne cT cstar γ h) h v
        let Qbar := childWeightBound d γ h
        let q := ENNReal.ofReal (4 * p)
        eLpNorm Y q (completedLaw M) ≤ P ∧ eLpNorm Yv q (completedLaw M) ≤ P ∧
        ∀ a : Fin 3,
          ∃ E : RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w cw z s₀ rs D aStar
              (fun ω ↦ Y ω * Q a ω),
            (a = 2 → E.free = (fun _ ↦ 0)) ∧
            eLpNorm E.free q (completedLaw M) ≤ Qbar a * P ∧
            (∑ j, eLpNorm (fun ω ↦ E.mult j ω * E.selectedProfile CX ρ j ω) q
              (completedLaw M)) ≤ ENNReal.ofReal ς * Qbar a * P := by
  have hCX₀ : 0 ≤ CX := zero_le_one.trans hCX
  have hεhalf : ε₀ ∈ Set.Ioc 0 (1 / 2) := ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  obtain ⟨Cm, γm, hCm, hγm, hmom⟩ :=
    exists_eLpNorm_pureFactor_le_profile_of_rarePower d hd hcstar.1 hκ.1 hβ.1 hs₀ hεhalf hδcnt hCX₀ D aStar
  obtain ⟨Cf, γf, hCf, hγf, hfac⟩ :=
    exists_errorBranches_child_of_rarePower d hd hcstar.1 hκ.1 hβ.1 hs₀ D
  obtain ⟨Cr, hCr, hrare⟩ := exists_splitRare_expansion_of_rarePower d hd hcstar.1 hκ.1 hβ hCX₀ aStar D N
    (by omega) hcap hNs hNβ hNcap
  obtain ⟨cε, hcε, hcnt⟩ := exists_splitCount_branches_of_budget d hd hcstar
  obtain ⟨cRange, hcRange, γc, hγc, hcnt⟩ := hcnt hκ hε₀ hδcnt hCX Nstar aStar hNstar
  refine ⟨max Cm (max Cf Cr), hCm.trans (le_max_left ..), ?_⟩
  intro Ct cT cb hCt hcT hcb
  obtain ⟨γr, hγr, hrare⟩ := hrare (((le_max_right ..).trans (le_max_right ..)).trans hCt)
    hcb.1 hcε.1 hε₀.1
  obtain ⟨csg, hcsg, hband⟩ := exists_eLpNorm_childBandWeight_le_of_budget d hcstar.1 hκ.1 hcT.1
  let Kb : ℝ := 2 + Real.log 2 + (1 + (d : ℝ) / 2) * Real.log 3
  let Rb : ℝ := 4 * (Real.log 2 + 8 * Kb)
  have hRb : 0 < Rb := by positivity
  obtain ⟨γb, hγb, hbudget⟩ := exists_rarePower_budget_threshold hκ.1 hβ.1
    (u := min (cRange / 32) (csg * (cT ^ 2 * cstar) / Rb))
    (lt_min (div_pos hcRange.1 (by norm_num))
      (div_pos (mul_pos hcsg (mul_pos (pow_pos hcT.1 2) hcstar.1)) hRb))
  obtain ⟨C, b, γs, hC, hb, hγs, hsmall⟩ :=
    exists_split_numerics d D N aStar hκ.1 hs₀.1 hCX hδcnt.1 hCf hcap hNs
  let γ₀ := min (min γm γf) (min (min γr γb) (min γs γc))
  have hs (g : ℝ) (hg : g ≤ γ₀) :
      g ≤ γm ∧ g ≤ γf ∧ g ≤ γr ∧ g ≤ γb ∧ g ≤ γs ∧ g ≤ γc := by
    dsimp only [γ₀] at hg
    simpa only [le_min_iff, and_assoc] using hg
  refine ⟨C, b, hC, hb, γ₀, ⟨lt_min (lt_min hγm.1 hγf.1) (lt_min (lt_min hγr.1 hγb.1) (lt_min hγs.1 hγc.1)),
    (hs γ₀ le_rfl).1.trans hγm.2⟩, ?_⟩
  intro γ p hr hp hpow h hh
  have hγ : 0 < γ := hr.1
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := hs γ hr.2
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨-, hbCount, hbBand⟩ := hbudget ⟨hγ, hg4⟩ hp₀.le hpow hh
  let δ := Cf * (3 : ℝ) ^ (-s₀ * (h : ℝ))
  let ε := 4 * Real.exp ((aStar : ℝ) * CX) * Real.exp (-CX * δcnt * h)
  let cap := Real.exp (splitRareExponent d CX aStar * h)
  let K := 2 * (2 : ℝ) ^ D
  let ς := K * (δ + ε + ((h : ℝ) + 1) * γ ^ 9)
  obtain ⟨hδ, hε, hcapδ, hς, hgeom⟩ := hsmall γ hγ hg5 h hh
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hε₁ : 0 ≤ ε := by dsimp [ε]; positivity
  have hς₀ : 0 ≤ ς := by dsimp [ς]; positivity
  refine ⟨ς, hς₀, hς, ?_⟩
  intro M hM hrot T w cw hw n hn z hz hvT i hi ha v σ rs ρ P Y Yv Q Qbar q
  have hvc : v.scale ≤ w.scale := by change w.scale - (h : ℤ) ≤ w.scale; omega
  have hMt : Cm ≤ Ct := (le_max_left ..).trans hCt
  refine ⟨hmom ⟨hγ, hg1⟩ hp hpow M hM hrot hcT.1 hMt h hh T w hw.1 i hi ha,
    hmom ⟨hγ, hg1⟩ hp hpow M hM hrot hcT.1 hMt h hh T v hvc i hi ha, ?_⟩
  let L := i.factors
  let ι := Fin L.length
  let base := Bool × Finset ι
  let b₀ : base := (false, ∅)
  let cnt := rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale
  let err := rootError M.nu M.gamma σ v w.scale s₀ rs
  let μ := completedLaw M
  have hsel : outsideSigma M w ⊓ localSigma M w cw ≤ completedSigma M :=
    inf_le_left.trans (outsideSigma_le_completedSigma M w)
  have hout : outsideSigma M v ⊓ localSigma M w cw ≤ completedSigma M :=
    inf_le_left.trans (outsideSigma_le_completedSigma M v)
  have hvc' : v.scale + (h : ℤ) = w.scale := sub_add_cancel _ _
  have hgap : w.scale - v.scale = h := by omega
  have hcentre := split_child_centre_mem (w := w) hz
  have hlarge : 1 ≤ h := by
    have := Range.four_le_block_length hγ (hg5.trans hγs.2) hκ.1 hh
    omega
  have qbig : 32 * p * (γ * (h : ℝ) ^ 2) ≤ cRange := by
    rw [mul_assoc]
    exact (le_div_iff₀' (by norm_num)).1 (hbCount.trans (min_le_left ..))
  have hbandBudget : Real.log 2 + (8 * p) * (Kb * (h : ℝ)) ≤
      csg * (thetaOne cT cstar γ h) ^ 2 / 4 := by
    have H := mul_height_le_thetaOne_sq hRb hcstar.1.le hγ hlarge (hbBand.trans (min_le_right ..))
    have hph : 1 ≤ p * (h : ℝ) := one_le_mul_of_one_le_of_one_le hp (by exact_mod_cast hlarge)
    have Hl := mul_le_mul_of_nonneg_left hph (Real.log_nonneg (one_le_two (α := ℝ)))
    dsimp only [Rb] at H
    linarith only [H, Hl]
  obtain ⟨O, A, hO, hA, hOc, hAc, hzero, hcntpt⟩ := hcnt ⟨hγ, hg6⟩ M hM hrot hh hw.2.2.2 (w := w) (v := v)
    rfl hw.2.2.1 hvT hcentre hgap hw.1 ha (q := 32 * p) (by linarith only [hp]) qbig
  obtain ⟨F, J, hF, hJ, hJdeg, hprod, hFn⟩ := hfac ⟨hγ, hg2⟩ hp hpow M hM hrot hcT.1 hcT.2
    (((le_max_left ..).trans (le_max_right ..)).trans hCt) h hh w hw.1 z hz L hi
  let rate (b : base) := if b.1 then i.rate else 0
  let I (b : base) (ω : ℤ → ShellField d) : PureIndex RootAtom :=
    (⟨rate b, []⟩ : PureIndex RootAtom).append (J b.2 ω)
  let B (b : base) := if b.1 then A else O
  let V (b : base) (ω : ℤ → ShellField d) := B b ω * F b.2 ω
  let S (b : base) (ω : ℤ → ShellField d) := V b ω * (I b ω).eval cnt err ω
  let P₀ : ℝ≥0∞ := ∏ j : ι, ρ L[j.val].2
  let cX (r : ℕ) := (⟨r, []⟩ : PureIndex RootAtom).profile CX ρ
  have hP : P = cX i.rate * P₀ := by
    simp only [P, cX, P₀, PureIndex.profile, List.map_nil, List.prod_nil, mul_one]
    rw [Fin.prod_univ_fun_getElem L (fun j ↦ ρ j.2)]
  have hIdeg (b : base) (ω : ℤ → ShellField d) : (I b ω).factors.length = b.2.card :=
    (hJdeg b.2 ω).2
  have hIrate (b : base) (ω : ℤ → ShellField d) : (I b ω).rate ≤ aStar := by
    change rate b + (J b.2 ω).rate ≤ aStar
    rw [(hJdeg b.2 ω).1, add_zero]
    cases hb : b.1 <;> simp only [rate, hb, Bool.false_eq_true, ite_false, ite_true]
    · exact Nat.zero_le _
    · exact ha
  have hI (b : base) (j : PureIndex RootAtom) :
      MeasurableSet[outsideSigma M w ⊓ localSigma M w cw] {ω | I b ω = j} :=
    split_measurableSet_map_index (hJ b.2) ((⟨rate b, []⟩ : PureIndex RootAtom).append ·) j
  have hB (b : base) : Measurable[outsideSigma M v ⊓ localSigma M w cw] (B b) := by
    cases hb : b.1 <;> simp only [B, hb, Bool.false_eq_true, ite_false, ite_true]
    · exact hO
    · exact hA
  have hV (b : base) : Measurable[outsideSigma M v ⊓ localSigma M w cw] (V b) := (hB b).mul (hF b.2)
  have hI0 (ω) : I b₀ ω = ⟨0, []⟩ := by
    have hf := hIdeg b₀ ω
    have hf' : (I b₀ ω).factors = [] := List.length_eq_zero_iff.1 (by simpa only [b₀, Finset.card_empty] using hf)
    have hR : (I b₀ ω).rate = 0 := by
      change 0 + (J ∅ ω).rate = 0
      rw [(hJdeg ∅ ω).1, add_zero]
    cases e : I b₀ ω with
    | mk r f =>
      rw [e] at hR hf'
      exact congrArg₂ PureIndex.mk hR hf'
  have hS0 (ω) : S b₀ ω = V b₀ ω := by simp [S, hI0, PureIndex.eval]
  have hcX (r : ℕ) : cX r = 4 ^ min r 1 * ENNReal.ofReal (Real.exp (r * CX)) := by
    simp only [cX, PureIndex.profile, List.map_nil, List.prod_nil, mul_one, ← ENNReal.ofReal_pow
      (Real.exp_nonneg CX), ← Real.exp_nat_mul]
  have hCnorm (b : base) : cX (rate b) *
      eLpNorm (B b) (ENNReal.ofReal (32 * p)) μ ≤
      (if b.1 then ENNReal.ofReal ε else 1) * cX i.rate := by
    rcases b with ⟨a, U⟩
    cases a with
    | false =>
      change cX 0 * eLpNorm O _ μ ≤ 1 * cX i.rate
      rw [hcX 0]
      simp only [Nat.zero_min, pow_zero, Nat.cast_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      by_cases hzrate : i.rate = 0
      · rw [(hzero hzrate).1, eLpNorm_const _ (ENNReal.ofReal_pos.2 (by positivity)).ne' (NeZero.ne μ),
          hzrate, hcX]
        simp [measure_univ]
      · rw [hcX, show min i.rate 1 = 1 by omega, pow_one]
        exact hOc.trans (by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
          exact mul_le_mul' (show (2 : ℝ≥0∞) ≤ 4 from by
            rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat]
            exact ENNReal.ofReal_le_ofReal (by norm_num)) le_rfl)
    | true =>
      change cX i.rate * eLpNorm A _ μ ≤ ENNReal.ofReal ε * cX i.rate
      rw [mul_comm (ENNReal.ofReal ε)]
      apply mul_le_mul' le_rfl
      refine hAc.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [ε]
      have hR : (i.rate : ℝ) * CX ≤ (aStar : ℝ) * CX :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha) hCX₀
      gcongr
      norm_num
  have hNorm (b : base) :
      eLpNorm (fun ω ↦ V b ω * (I b ω).profile CX ρ) (ENNReal.ofReal (16 * p)) μ ≤
        (if b.1 then ENNReal.ofReal ε else 1) * ENNReal.ofReal δ ^ b.2.card * P := by
    have hBnorm := hCnorm b
    have hFNorm := hFn b.2
    have hFB : Measurable[completedSigma M] (fun ω ↦ F b.2 ω * (J b.2 ω).profile 0 ρ) :=
      ((hF b.2).mono hout le_rfl).mul ((split_measurable_profile (hJ b.2) 0 ρ).mono hsel le_rfl)
    have hIprof (ω) : (I b ω).profile CX ρ = cX (rate b) * (J b.2 ω).profile 0 ρ :=
      split_count_profile _ _ _ _ (hJdeg b.2 ω).1
    have hformula : (fun ω ↦ V b ω * (I b ω).profile CX ρ) =
        fun ω ↦ cX (rate b) * (B b ω * (F b.2 ω * (J b.2 ω).profile 0 ρ)) :=
      funext fun ω ↦ by rw [hIprof]; dsimp only [V]; ac_rfl
    rw [hformula]
    have hBm := (hB b).mono hout le_rfl
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (c := cX (rate b))
      (g := fun ω ↦ B b ω * (F b.2 ω * (J b.2 ω).profile 0 ρ)) _
      ((hBm.mul hFB).const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by simp only [enorm_eq_self]; exact le_rfl)).trans ?_
    have hqmul : 2 * (16 * p) = 32 * p := by ring
    have HH := split_eLpNorm_mul_le (μ := μ) hBm hFB (q := 16 * p) (by positivity)
    rw [hqmul] at HH
    refine (mul_le_mul' le_rfl HH).trans ?_
    rw [← mul_assoc, hP]
    have hpow : (1 / 4 : ℝ≥0∞) ^ (L.length - b.2.card) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hFn' := hFNorm.trans (mul_le_mul' (mul_le_mul' hpow le_rfl) (le_rfl : P₀ ≤ P₀))
    rw [one_mul] at hFn'
    have hFn'' : eLpNorm (fun ω ↦ F b.2 ω * (J b.2 ω).profile 0 ρ) (ENNReal.ofReal (32 * p)) μ ≤
        ENNReal.ofReal δ ^ b.2.card * P₀ := hFn'
    exact (mul_le_mul' hBnorm hFn'').trans_eq (by ac_rfl)
  let H := splitCountExceptional M.nu M.gamma σ v w.scale rs (cε * ε₀) CX aStar h i.rate
  have hYle : ∀ᵐ ω ∂μ, Y ω ≤ (1 + H ω) * ∑ b, S b ω := by
    have hcTpos := hcT.1
    have hcs := hcstar.1
    have hh := hcntpt (rs := rs) (show 0 ≤ rs by dsimp [rs, rStar]; positivity)
    have hg : γ = M.gamma := hM.1.symm
    rw [hg] at hh
    filter_upwards [hh] with ω hω
    have hPprod : (L.map fun j ↦ rootError M.nu M.gamma σ w cw s₀ rs j ω).prod =
        ∏ j : ι, rootError M.nu M.gamma σ w cw s₀ rs L[j.val] ω :=
      (Fin.prod_univ_fun_getElem _ _).symm
    change rootCountExp M.nu σ CX δcnt ε₀ h T w cw ω ^ i.rate * _ ≤ _
    rw [hPprod]
    refine (mul_le_mul' hω (hprod ω)).trans_eq ?_
    rw [mul_assoc]
    apply congrArg ((1 + H ω) * ·)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_mul, Finset.mul_sum, Finset.mul_sum]
    simp only [S, V, B, I, rate, Bool.false_eq_true, ite_false, ite_true, PureIndex.eval]
    rw [add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [PureIndex.append, List.nil_append, (hJdeg s ω).1, add_zero, pow_zero, one_mul]
      ac_rfl
  -- Exceptional or ordinary pieces are assembled below.
  have hnormal (b : base) (hb : b ≠ b₀) :
      eLpNorm (fun ω ↦ V b ω * (I b ω).profile CX ρ) (ENNReal.ofReal (8 * p)) μ ≤
        ENNReal.ofReal (δ + ε) * P := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith only [hp]))).trans
      ((hNorm b).trans (mul_le_mul' ?_ le_rfl))
    have hδone : ENNReal.ofReal δ ≤ 1 := ENNReal.ofReal_le_one.2 hδ
    have hεone : ENNReal.ofReal ε ≤ 1 := ENNReal.ofReal_le_one.2 hε
    cases hbool : b.1 with
    | true =>
      simp only [ite_true]
      exact (mul_le_mul' le_rfl (pow_le_one₀ zero_le hδone)).trans
        (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hδ₀))
    | false =>
      have hcard : 0 < b.2.card := by
        by_contra! h
        exact hb (Prod.ext hbool (Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero h)))
      simp only [Bool.false_eq_true, ite_false, one_mul]
      exact (pow_le_pow_of_le_one zero_le hδone hcard).trans
        (by rw [pow_one]; exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε₁))
  have hfree : eLpNorm (V b₀) (ENNReal.ofReal (8 * p)) μ ≤ P := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
      (show 8 * p ≤ 16 * p by linarith only [hp]))).trans ?_
    simpa only [hI0, b₀, PureIndex.profile, List.map_nil, List.prod_nil, Nat.zero_min,
      pow_zero, one_mul, mul_one, Bool.false_eq_true, ite_false, Finset.card_empty] using hNorm b₀
  let Z : Option ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ↦
    splitRareMultiplier (splitRareExponent d CX aStar) h
      (k.elim (err ((.plus, false), 0)) fun j ω ↦
        ENNReal.ofReal (badError M.nu σ h v j ω / (if j = w.scale then 1 else h)))
      (k.elim (cε * ε₀) fun j ↦ cb / (h : ℝ) ^ (if j = w.scale then 1 else (2 : ℕ)))
  let RIdx := Unit × Expansion.PowerIndex Bool (N - 1)
  obtain ⟨fR⟩ := split_fintype_powerIndex (β := Bool) (N - 1)
  let : Fintype RIdx := inferInstanceAs (Fintype (Unit × Expansion.PowerIndex Bool (N - 1)))
  have hR (k : Option ℤ) (hk : ∀ j ∈ k, j ∈ Finset.Icc v.scale w.scale) (b : base) :
      ∃ E : ChildDecomposition μ (outsideSigma M w ⊓ localSigma M w cw)
          (outsideSigma M v ⊓ localSigma M w cw) cnt err D aStar (fun ω ↦ Z k ω * S b ω),
        E.free = (fun _ ↦ 0) ∧
        (∑ j, eLpNorm (fun ω ↦ E.mult j ω * E.selectedProfile CX ρ j ω)
          (ENNReal.ofReal (8 * p)) μ) ≤ ENNReal.ofReal (γ ^ 10) * P := by
    obtain ⟨E, hE, hEn⟩ := hrare ⟨hγ, hg3⟩ hp hpow M hM hrot hcT.1 hcT.2 h hh w hw.1 z hz δcnt T k hk
    have hδone : ENNReal.ofReal δ ≤ 1 := ENNReal.ofReal_le_one.2 hδ
    have hB₀ : (if b.1 then ENNReal.ofReal ε else 1) ≤ 1 := by cases b.1 <;> first | exact le_rfl | exact ENNReal.ofReal_le_one.2 hε
    have horder : 2 * (8 * p) = 16 * p := by ring
    exact exists_childDecomposition_mul_rare E hND hE (I b) (hI b) (hIdeg b)
      ((Finset.card_le_univ _).trans (by simpa only [ι, L, Fintype.card_fin] using hi))
      (hIrate b) (hV b) hsel hout CX ρ (q := 8 * p) (by positivity)
      (ENNReal.ofReal cap) (ENNReal.ofReal (γ ^ 10)) P
      (fun ω ↦ Set.indicator_le_self _ _ ω)
      (by rw [horder]; exact hEn)
      (by rw [horder]; exact
        (hNorm b).trans ((mul_le_mul' (mul_le_mul' hB₀ (pow_le_one₀ zero_le hδone)) le_rfl).trans_eq
          (by rw [one_mul, one_mul]))) (fun hb ↦ by
          rw [horder]
          have H1 := (mul_le_mul' (le_rfl : ENNReal.ofReal cap ≤ _) (hNorm b)).trans
            (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hB₀
              (pow_le_pow_of_le_one zero_le hδone hb)) le_rfl))
          rw [one_mul, ← mul_assoc, ← ENNReal.ofReal_pow hδ₀, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at H1
          exact H1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcapδ) le_rfl))
  -- Ordinary and exceptional branches have now been estimated at order `8p`.
  have hcard : (Fintype.card base : ℝ) ≤ K := by
    simp only [base, ι, Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, K]
    gcongr
    norm_num
  have hscale {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (hm : (m : ℝ) ≤ K) :
      (m : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal (K * x) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm hx)
  let ord := ↥((Finset.univ : Finset base).erase b₀)
  have hord : (Fintype.card ord : ℝ) ≤ K :=
    (Nat.cast_le.2 (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans hcard
  have hsumOrd : (∑ b : ord, eLpNorm (fun ω ↦ V b.1 ω * (I b.1 ω).profile CX ρ)
      (ENNReal.ofReal (8 * p)) μ) ≤ ENNReal.ofReal (K * (δ + ε)) * P := by
    refine (Finset.sum_le_sum fun b _ ↦ hnormal b.1 (Finset.mem_erase.1 b.2).1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul' (hscale (add_nonneg hδ₀ hε₁) hord) le_rfl
  have hW₀ : ∀ᵐ ω ∂μ, Y ω ≤ V b₀ ω + (∑ b : ord, S b.1 ω) +
      ∑ b : base, Z none ω * S b ω := by
    filter_upwards [hYle] with ω hw
    have he (ω) : err ((.plus, false), 0) ω =
        canonicalError M.nu M.gamma σ v w.scale .plus (1 / 32) rs ω := by
      change canonicalError M.nu M.gamma σ v w.scale .plus (1 / 32) (2 ^ (0 : ℕ) * rs) ω = _
      rw [pow_zero, one_mul]
    have hH : H ω ≤ Z none ω := by
      simp only [Z, Option.elim_none, funext he]
      exact splitCountExceptional_le_rare M.nu M.gamma σ v w.scale rs (cε * ε₀) CX aStar h i.rate ω
    refine hw.trans ?_
    rw [add_mul, one_mul, ← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul' hH le_rfl)
    rw [← hS0 ω, add_comm]
    have He : (∑ b : ord, S b.1 ω) = ∑ b ∈ Finset.univ.erase b₀, S b ω :=
      Finset.sum_coe_sort _ (fun b : base ↦ S b ω)
    rw [He, Finset.sum_erase_add _ _ (Finset.mem_univ b₀)]
  choose E₀ hE₀ hE₀n using fun b : base ↦ hR none (by simp) b
  obtain ⟨F₀, hF₀, hF₀n⟩ := exists_childDecomposition_add_pieces (hV b₀)
    (fun b : ord ↦ V b.1) (fun b ↦ I b.1) (fun b ↦ hV b.1) (fun b ↦ hI b.1)
    (fun b ω ↦ (hIdeg b.1 ω).le.trans ((Finset.card_le_univ _).trans
      (by simpa only [ι, L, Fintype.card_fin] using hi))) (fun b ↦ hIrate b.1)
    (fun b ω ↦ Z none ω * S b ω) E₀ hE₀ hW₀ CX ρ (ENNReal.ofReal (8 * p))
  have hF₀f : eLpNorm F₀.free (ENNReal.ofReal (8 * p)) μ ≤ P := by rw [hF₀]; exact hfree
  have hF₀cost : (∑ b, eLpNorm (fun ω ↦ F₀.mult b ω * F₀.selectedProfile CX ρ b ω)
      (ENNReal.ofReal (8 * p)) μ) ≤ ENNReal.ofReal ς * P := by
    rw [hF₀n]
    have H := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hE₀n b
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at H
    refine (add_le_add hsumOrd (H.trans (mul_le_mul' (hscale (by positivity) hcard) le_rfl))).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) le_rfl
    have hγ₁ : γ ≤ 1 := hg5.trans (hγs.2.trans (by norm_num))
    have hpw : γ ^ 10 ≤ ((h : ℝ) + 1) * γ ^ 9 := by
      rw [pow_succ γ 9, mul_comm (γ ^ 9)]
      gcongr
      linarith only [hγ₁, Nat.cast_nonneg (α := ℝ) h]
    dsimp only [ς]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hpw _) (by dsimp [K]; positivity)
  have hqle := ENNReal.ofReal_le_ofReal (show 4 * p ≤ 8 * p by linarith only [hp])
  intro a
  fin_cases a
  · have hdom0 : ∀ᵐ ω ∂μ, Y ω * Q 0 ω ≤
        F₀.free ω + ∑ b, F₀.mult b ω * (F₀.index b ω).eval cnt err ω := by
      filter_upwards [F₀.dominates] with ω hω
      change Y ω * 1 ≤ _
      rw [mul_one]
      exact hω
    let F : RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w cw z s₀ rs D aStar
        (fun ω ↦ Y ω * Q 0 ω) := { F₀ with dominates := hdom0 }
    refine ⟨F, fun h ↦ False.elim ((by decide : (0 : Fin 3) ≠ 2) h), ?_, ?_⟩
    · change eLpNorm F₀.free q μ ≤ 1 * P
      exact (eLpNorm_le_eLpNorm_of_exponent_le hqle).trans (hF₀f.trans_eq (one_mul _).symm)
    · change (∑ j, eLpNorm (fun ω ↦ F₀.mult j ω * F₀.selectedProfile CX ρ j ω)
          (ENNReal.ofReal (4 * p)) μ) ≤ ENNReal.ofReal ς * 1 * P
      rw [mul_one]
      refine le_trans (b := ∑ j, eLpNorm (fun ω ↦ F₀.mult j ω * F₀.selectedProfile CX ρ j ω)
        (ENNReal.ofReal (8 * p)) μ) ?_ hF₀cost
      exact Finset.sum_le_sum fun _ _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hqle
  · have hnb := (Window.countA_child_nbhd_subset (V₀ := w) (V₁ := v) rfl
        (by omega) hcentre (by rwa [hgap, zpow_natCast])).2.trans
        (w.nbhd_mono (show (1 : ℝ) ≤ rhoC d + 3 from
          (by norm_num : (1 : ℝ) ≤ 3).trans (le_add_of_nonneg_left (by unfold rhoC rho2; positivity))))
    have hQm := measurable_childBandWeight M M.gamma cb (thetaOne cT cstar γ h) h (cw := cw)
      (hvc'.le.trans hw.1) hnb
    have hQn := hband ⟨hγ, hg4.trans hγb.2⟩ hp M hM h hh hbandBudget v cb
    obtain ⟨G, hGn, hGcost⟩ := exists_childDecomposition_mul_outside F₀ hsel hout hQm CX ρ
      (q := 4 * p) (by positivity)
    have horder : 2 * (4 * p) = 8 * p := by ring
    rw [horder] at hGn hGcost
    refine ⟨G, fun h ↦ False.elim ((by decide : (1 : Fin 3) ≠ 2) h),
      hGn.trans ((mul_le_mul' hF₀f hQn).trans_eq (mul_comm _ _)), ?_⟩
    change _ ≤ ENNReal.ofReal ς * childWeightBound d γ h 1 * P
    exact hGcost.trans ((mul_le_mul' hF₀cost hQn).trans_eq (by ac_rfl))
  · let β := {j : ℤ // j ∈ Finset.Icc v.scale w.scale}
    let X (b : β × base) (ω : ℤ → ShellField d) := Z (some b.1.val) ω * S b.2 ω
    have hW₂ : ∀ᵐ ω ∂μ, Y ω * Q 2 ω ≤ ∑ b, X b ω := by
      filter_upwards [hYle] with ω hw
      have hhcap : (1 + H ω) * Q 2 ω ≤ ∑ j ∈ Finset.Icc v.scale w.scale, Z (some j) ω := by
        simpa only [hvc', Z, H, Q, Option.elim_some] using
          splitBadWeight_le_rare_sum hd M.nu M.gamma σ v rs (cε * ε₀) CX cb
            (thetaOne cT cstar γ h) h aStar i.rate hlarge hCX₀ hcb.1 ω
      refine (mul_le_mul' hw (le_rfl : Q 2 ω ≤ Q 2 ω)).trans ?_
      rw [mul_right_comm]
      refine (mul_le_mul' hhcap (le_rfl : (∑ b, S b ω) ≤ _)).trans_eq ?_
      rw [Finset.sum_mul]
      calc
        _ = ∑ j : β, Z (some j.val) ω * ∑ b : base, S b ω :=
          (Finset.sum_coe_sort _ (fun j : ℤ ↦ Z (some j) ω * ∑ b : base, S b ω)).symm
        _ = ∑ j : β, ∑ b : base, X (j, b) ω := by
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
        _ = ∑ b : β × base, X b ω := (Fintype.sum_prod_type (X · ω)).symm
    choose E₂ hE₂ hE₂n using fun b : β × base ↦ hR (some b.1.val)
      (fun j hj ↦ (Option.mem_some_iff.1 hj).symm ▸ b.1.property) b.2
    have hW₂' : ∀ᵐ ω ∂μ, Y ω * Q 2 ω ≤
        (fun _ ↦ (0 : ℝ≥0∞)) ω + (∑ b : Empty, b.elim * ((b.elim : (ℤ → ShellField d) → PureIndex RootAtom) ω).eval cnt err ω)
          + ∑ b : β × base, X b ω := by
      simpa only [Fintype.sum_empty, add_zero, zero_add] using hW₂
    obtain ⟨F₂, hF₂, hF₂n⟩ := exists_childDecomposition_add_pieces
      (U := fun _ ↦ 0) measurable_const (fun (b : Empty) ↦ b.elim) (fun b ↦ b.elim)
      (fun b ↦ b.elim) (fun b ↦ b.elim) (fun b ↦ b.elim) (fun b ↦ b.elim) X E₂ hE₂ hW₂'
      CX ρ (ENNReal.ofReal (8 * p))
    have hβ : Fintype.card β = h + 1 := by
      rw [Fintype.card_coe, Int.card_Icc, ← hvc']
      omega
    refine ⟨F₂, fun _ ↦ hF₂, ?_, ?_⟩
    · rw [hF₂]
      exact (eLpNorm_zero : eLpNorm (0 : (ℤ → ShellField d) → ℝ≥0∞) q μ = 0).le.trans zero_le
    · change (∑ j, eLpNorm (fun ω ↦ F₂.mult j ω * F₂.selectedProfile CX ρ j ω)
          (ENNReal.ofReal (4 * p)) μ) ≤ _
      refine le_trans (b := ∑ j, eLpNorm (fun ω ↦ F₂.mult j ω * F₂.selectedProfile CX ρ j ω)
        (ENNReal.ofReal (8 * p)) μ) (Finset.sum_le_sum fun _ _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hqle) ?_
      rw [hF₂n, Fintype.sum_empty, zero_add]
      refine (Finset.sum_le_sum fun b _ ↦ hE₂n b).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, hβ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hcap' : ((Fintype.card base : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal K := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
      change _ ≤ ENNReal.ofReal ς * ENNReal.ofReal γ * P
      rw [show ((h : ℝ≥0∞) + 1) * (Fintype.card base : ℝ≥0∞) * (ENNReal.ofReal (γ ^ 10) * P) =
        ((Fintype.card base : ℝ≥0∞) * (((h : ℝ≥0∞) + 1) * ENNReal.ofReal (γ ^ 10))) * P by ac_rfl]
      refine (mul_le_mul' (mul_le_mul' hcap' le_rfl) le_rfl).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _)
        zero_le_one]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) le_rfl
      dsimp only [ς]
      have hk : 0 ≤ K := by dsimp [K]; positivity
      have hle : K * (((h : ℝ) + 1) * γ ^ 9) ≤ K * (δ + ε + ((h : ℝ) + 1) * γ ^ 9) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hδ₀ hε₁)) hk
      calc
        _ = (K * (((h : ℝ) + 1) * γ ^ 9)) * γ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle hγ.le

/-- `exists_weighted_child_split_of_rarePower` in the pressure range (`β = 1 / 4`). -/
theorem exists_weighted_child_split_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {CX δcnt ε₀ : ℝ} (hCX : 1 ≤ CX)
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (Nstar aStar D N : ℕ) (hNstar : 1 ≤ Nstar) (hND : 2 * N ≤ D)
    {Estar : ℝ} (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ {Ct cT cb : ℝ}, Cfr ≤ Ct → cT ∈ Set.Ioc 0 1 → cb ∈ Set.Ioc 0 1 →
    ∃ C b cRange : ℝ, 0 < C ∧ 0 < b ∧ cRange ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C * γ ^ b ∧
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (T : Finset ℤ) (w : Window d) (cw : ℤ), IsRoot h Nstar w cw T →
      ∀ (n : ℤ), n + 2 ≤ w.scale - h →
      ∀ z ∈ cellIndex d 0 h, (childWindow h w z).scale ∈ T →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        let v := childWindow h w z
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := i.profile CX ρ
        let Y := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma σ w cw s₀ rs)
        let Yv := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale)
          (rootError M.nu M.gamma σ v w.scale s₀ rs)
        let Q := childWeight M.nu M.gamma σ cb (thetaOne cT cstar γ h) h v
        let Qbar := childWeightBound d γ h
        let q := ENNReal.ofReal (4 * p)
        eLpNorm Y q (completedLaw M) ≤ P ∧ eLpNorm Yv q (completedLaw M) ≤ P ∧
        ∀ a : Fin 3,
          ∃ E : RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w cw z s₀ rs D aStar
              (fun ω ↦ Y ω * Q a ω),
            (a = 2 → E.free = (fun _ ↦ 0)) ∧
            eLpNorm E.free q (completedLaw M) ≤ Qbar a * P ∧
            (∑ j, eLpNorm (fun ω ↦ E.mult j ω * E.selectedProfile CX ρ j ω) q
              (completedLaw M)) ≤ ENNReal.ofReal ς * Qbar a * P := by
  obtain ⟨hNβ, hNcap⟩ := max_lt_iff.1 hN4
  obtain ⟨Cfr, hCfr, H⟩ := exists_weighted_child_split_of_rarePower d hd hcstar hκ hs₀ hCX hδcnt hε₀
    Nstar aStar D N hNstar hND (β := 1 / 4) ⟨by norm_num, le_rfl⟩ hcap hNs
    (by simpa only [one_div_mul_eq_div] using hNβ) hNcap
  refine ⟨Cfr, hCfr, fun hCt hcT hcb ↦ ?_⟩
  obtain ⟨C, b, hC, hb, γ₀, hg, H⟩ := H hCt hcT hcb
  refine ⟨C, b, 1, hC, hb, ⟨one_pos, le_rfl⟩, fun c hc ↦ ⟨γ₀, hg, fun hr ↦ ?_⟩⟩
  obtain ⟨hγ, hp, hpow⟩ := rarePower_of_pressureRange hκ.1 hc.2 hg.2 hr
  exact H hγ hp hpow

/-- The order-two specialization. -/
theorem exists_weighted_child_split (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {CX δcnt ε₀ : ℝ} (hCX : 1 ≤ CX)
    (hδcnt : δcnt ∈ Set.Ioc 0 1) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4))
    (Nstar aStar D N : ℕ) (hNstar : 1 ≤ Nstar) (hND : 2 * N ≤ D)
    {Estar : ℝ} (hcap : splitRareExponent d CX aStar ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ {Ct cT cb : ℝ}, Cfr ≤ Ct → cT ∈ Set.Ioc 0 1 → cb ∈ Set.Ioc 0 1 →
    ∃ C b cRange : ℝ, 0 < C ∧ 0 < b ∧ cRange ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc 0 cRange, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (h : ℕ), (h : ℤ) = blockLength κ γ →
      ∃ ς : ℝ, 0 ≤ ς ∧ ς ≤ C * γ ^ b ∧
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (T : Finset ℤ) (w : Window d) (cw : ℤ), IsRoot h Nstar w cw T →
      ∀ (n : ℤ), n + 2 ≤ w.scale - h →
      ∀ z ∈ cellIndex d 0 h, (childWindow h w z).scale ∈ T →
      ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
        let v := childWindow h w z
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := i.profile CX ρ
        let Y := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T w cw)
          (rootError M.nu M.gamma σ w cw s₀ rs)
        let Yv := i.eval (rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale)
          (rootError M.nu M.gamma σ v w.scale s₀ rs)
        let Q := childWeight M.nu M.gamma σ cb (thetaOne cT cstar γ h) h v
        let Qbar := childWeightBound d γ h
        let q := ENNReal.ofReal (4 * p)
        eLpNorm Y q (completedLaw M) ≤ P ∧ eLpNorm Yv q (completedLaw M) ≤ P ∧
        ∀ a : Fin 3,
          ∃ E : RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T w cw z s₀ rs D aStar
              (fun ω ↦ Y ω * Q a ω),
            (a = 2 → E.free = (fun _ ↦ 0)) ∧
            eLpNorm E.free q (completedLaw M) ≤ Qbar a * P ∧
            (∑ j, eLpNorm (fun ω ↦ E.mult j ω * E.selectedProfile CX ρ j ω) q
              (completedLaw M)) ≤ ENNReal.ofReal ς * Qbar a * P := by
  obtain ⟨Cfr, hCfr, H⟩ :=
    exists_weighted_child_split_of_one_le d hd hcstar hκ hs₀ hCX hδcnt hε₀ Nstar aStar D N hNstar hND hcap hNs hN4
  refine ⟨Cfr, hCfr, fun hCt hcT hcb ↦ ?_⟩
  obtain ⟨C, b, cRange, hC, hb, hcRange, H⟩ := H hCt hcT hcb
  refine ⟨C, b, cRange, hC, hb, hcRange, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hg, H⟩ := H c hc
  exact ⟨γ₀, hg, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
