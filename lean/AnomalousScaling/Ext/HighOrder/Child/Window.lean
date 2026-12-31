module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Interfaces.WeightedMoments
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Tree.ChildBound
import AnomalousScaling.Ext.Tree.StructureFloor
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Moments.Robust
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.Sizes.HeightRange

/-!
# Windows with a general top at high orders

The statements for *Quenched intermittency*, `sections/12-order.tex:41-66`, which accompany the
pointwise tree estimate `exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower`: the
bound `𝖬_{b-1} ≤ C_M^p S_{b-1}` by the running maximum of the structure functions, the mean of the
maximal observable with a general top, and the data of a child of a root regarded as a root.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ} [NeZero d]

/-- The robust maximum `𝖬_{b-1}` is at most `C_M^p` times the running maximum of the structure
functions, at the orders with `√(pγ) ≤ γ ^ β`. Here `C_M = 8 / 3 + 2 C_χ C_sl` depends on `d` and
`cstar` only. -/
theorem robustMax_le_structureMax_of_rarePower
    (hd : 2 ≤ d) {cstar : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ CM ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {κ β : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
    β ∈ Set.Ioc 0 (1 / 4) → ∀ cT ∈ Set.Ioc 0 cb,
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 → ∀ b : ℕ,
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) ≤
        ENNReal.ofReal (CM ^ p) * max (structureFunction M n e e' p (n + 2))
          ((Finset.range b).sup fun a ↦ structureFunction M n e e' p (residueScale n h r a)) := by
  obtain ⟨Csl, hCsl, cb, hcb, H⟩ := robustMax_root_le_of_rarePower hd hcstar
  obtain ⟨γi, hγi, hfloor⟩ := Fresh.exists_structureFunction_floor_of_one_le d hd hcstar
  have hA : 0 ≤ chiConstant d * Csl :=
    mul_nonneg (by unfold chiConstant; positivity) (zero_le_one.trans hCsl)
  refine ⟨8 / 3 + 2 * (chiConstant d * Csl), by linarith only [hA], cb, hcb, ?_⟩
  intro κ β hκ hβ cT hcT
  obtain ⟨γl, hγl, H⟩ := H hκ hβ cT hcT
  refine ⟨min γl γi, ⟨lt_min hγl.1 hγi.1, (min_le_left ..).trans hγl.2⟩, ?_⟩
  intro γ p hr hp hpow M hM hR h hh n r hrh e e' he he' b
  exact robustMax_le_structure_max (zero_lt_one.trans_le hp) hA
    ((hfloor hr.1 (hr.2.trans (min_le_right ..)) M hM hR le_rfl he he' hp).trans (le_max_left ..))
    (H ⟨hr.1, hr.2.trans (min_le_left ..)⟩ hp hpow M hM hR h hh n r hrh e e' he he' b _ (by omega))

/-- The mean of the maximal observable `S^♭_V` with a general top, against the running maximum of
the structure functions, at the orders with `√(pγ) ≤ γ ^ β`. The constant `C` depends on `d` and
`cstar` only. -/
theorem lintegral_flatObservable_le_structureMax_of_rarePower
    (hd : 2 ≤ d) {cstar : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ C ≥ (1 : ℝ), ∃ Cδ₀ ≥ (1 : ℝ), ∀ {κ β : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 →
    β ∈ Set.Ioc 0 (1 / 4) → ∀ Cδ : ℝ, Cδ₀ ≤ Cδ →
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (b : ℕ) (V : Window d), V.scale = residueScale n h r b → ∀ top : ℤ, V.scale ≤ top →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e' p top V ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * max (structureFunction M n e e' p (n + 2))
          ((Finset.range b).sup fun a ↦ structureFunction M n e e' p (residueScale n h r a)) := by
  obtain ⟨CM, hCM, cbM, hcbM, HM⟩ := robustMax_le_structureMax_of_rarePower hd hcstar
  obtain ⟨Ctr, hCtr, cb, hcb, Cδ₀, hCδ₀, H⟩ :=
    exists_wtChildren_child_bound_of_if_top_of_rarePower d hd hcstar
  refine ⟨9 * Ctr * CM, one_le_mul_of_one_le_of_one_le (by linarith only [hCtr]) hCM,
    Cδ₀, hCδ₀, ?_⟩
  intro κ β hκ hβ Cδ hCδ
  obtain ⟨N, hN, hNβ, hNcap⟩ := leaf_choose_threshold_rarePower (κ := κ) (s₀ := 1 / 32)
    (E := splitRareExponent d 1 1) (by norm_num) hβ.1
  obtain ⟨Cfr, -, H⟩ := H hκ (s₀ := 1 / 32) (by norm_num [Set.mem_Ioc]) (CX := 1) le_rfl
    (δcnt := 1) (by norm_num) (ε₀ := 1 / 4) (by norm_num) 1 1 (2 * N) N le_rfl le_rfl le_rfl
    hN hβ hNβ hNcap
  have hcT : min cbM cb ∈ Set.Ioc (0 : ℝ) cb := ⟨lt_min hcbM.1 hcb.1, min_le_right ..⟩
  obtain ⟨γ₁, hγ₁, H⟩ := H hCδ hcT (le_refl Cfr)
  obtain ⟨γ₂, hγ₂, HM⟩ := HM hκ hβ _ ⟨hcT.1, min_le_left ..⟩
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ p hr hp hpow M hM hR h hh n r hrh e e' he he' b V hV top htop
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hrob := HM ⟨hr.1, hr.2.trans (min_le_right ..)⟩ hp hpow M hM hR h hh n r hrh e e' he he' b
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) hV
  have hn : n + 2 ≤ V.scale := by
    have : (0 : ℤ) ≤ (b : ℤ) * h := by positivity
    rw [hV, residueScale]
    omega
  -- the expansion of the constant one
  have hm : Measurable[outsideSigma M V] (fun _ : ℤ → ShellField d ↦ (1 : ℝ≥0∞)) :=
    measurable_const
  have key := H ⟨hr.1, hr.2.trans (min_le_left ..)⟩ hp hpow M hM hR h hh n r hrh e' he' b V hV
    V.scale T hroot hT top htop _ Unit (Expansion.ofOutside hm) (by simp [Expansion.ofOutside])
  rw [Expansion.norm_ofOutside, eLpNorm_const (μ := completedLaw M) _
    (ENNReal.ofReal_pos.2 (by positivity)).ne' (NeZero.ne (completedLaw M))] at key
  simp only [ENNReal.one_rpow, one_mul, enorm_eq_self, measure_univ, mul_one] at key
  rw [wtChildren_lintegral_completedLaw M
    (wtChildren_measurable_flatObservable M Cδ e' top hn hp₀.le)] at key
  have hCtr₀ : 0 ≤ 9 * Ctr := by linarith only [hCtr]
  have hscale (R : ℝ≥0∞) : (9 * (ENNReal.ofReal Ctr * R ^ (1 / p))) ^ p =
      ENNReal.ofReal ((9 * Ctr) ^ p) * R := by
    rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by simp, ← mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne',
      ENNReal.rpow_one, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hCtr₀ hp₀.le]
  refine key.trans ((hscale _).trans_le ((mul_le_mul' le_rfl hrob).trans_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hCtr₀ _),
    ← Real.mul_rpow hCtr₀ (zero_le_one.trans hCM)]

/-- A child `w` of a window `V` of scale `m_{b+1}`, regarded as the root of its own tree with the
cutoff `V.scale`: marked scales for it exist, `𝒰_V ⊆ 𝒰_w`, and `ℒ_w` is independent of `𝒰_V`. So
the clause on σ-algebras `G` of `exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower`
applies at `w` with `G = 𝒰_V`. -/
theorem exists_child_root_threshold (d : ℕ) {κ : ℝ} (hκ : 2 / 3 < κ) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ {γ cstar : ℝ}, γ ∈ Set.Ioc 0 γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r b Nstar : ℕ), 1 ≤ Nstar →
    ∀ V : Window d, V.scale = residueScale n h r ((b + 1 : ℕ) : ℤ) →
    ∀ z ∈ cellIndex d 0 h,
      let w := childWindow h V z
      w.scale = residueScale n h r b ∧
      (∃ T : Finset ℤ, IsAdapted n h r (b + 1) T ∧ IsAdapted n h r b T ∧
        IsRoot h Nstar V V.scale T ∧ IsRoot h Nstar w V.scale T) ∧
      outsideSigma M V ≤ outsideSigma M w ∧
      @Indep _ (localSigma M w V.scale) (outsideSigma M V) (completedSigma M) (completedLaw M) := by
  obtain ⟨γ₀, hγ₀, hγ₀', hheight⟩ := exists_rhoC_add_three_le_three_pow d hκ
  refine ⟨γ₀, ⟨hγ₀, hγ₀'⟩, ?_⟩
  intro γ cstar hγ M hM h hh n r b Nstar hN V hV z hz w
  have hw : w.scale = residueScale n h r b := by
    change V.scale - (h : ℤ) = _
    rw [hV, residueScale, residueScale]
    push_cast
    ring
  obtain ⟨hcut, hUU, -, -, -, -, hind⟩ := treeWindow_child_sigma M hM.2.2 (n := 0) (r := 0)
    (V := V) (cV := V.scale) le_rfl .root (hheight γ hγ.1 hγ.2 h hh) hz
  rw [hcut] at hind
  refine ⟨hw, ?_, hUU, (Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind)⟩
  -- the marked scales `m_0, …, m_{b+1}`
  let T := (Finset.range (b + 2)).image fun a : ℕ ↦ residueScale n h r a
  have hT (a : ℕ) (ha : a ≤ b + 1) : residueScale n h r a ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
  have hmarked : IsMarkedScales h T := by
    intro s hs t ht hst
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
    have hij : (i : ℤ) - j ≠ 0 := fun e ↦ hst (by rw [sub_eq_zero.1 e])
    rw [show residueScale n h r i - residueScale n h r j = ((i : ℤ) - j) * h by
      unfold residueScale; ring, abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
    exact le_mul_of_one_le_left (Int.natCast_nonneg h) (Int.one_le_abs hij)
  have hcutoff : V.scale ≤ w.scale + Nstar * h := by
    have : (h : ℤ) ≤ Nstar * h :=
      le_mul_of_one_le_left (Int.natCast_nonneg h) (by exact_mod_cast hN)
    change V.scale ≤ V.scale - h + Nstar * h
    omega
  exact ⟨T, ⟨fun a _ ha ↦ hT a ha, fun _ ↦ hT 0 (Nat.zero_le _)⟩,
    ⟨fun a _ ha ↦ hT a (by omega), fun _ ↦ hT 0 (Nat.zero_le _)⟩,
    ⟨le_rfl, le_add_of_nonneg_right (by positivity), hV ▸ hT _ le_rfl, hmarked⟩,
    ⟨sub_le_self _ (Int.natCast_nonneg h), hcutoff, hw ▸ hT b (by omega), hmarked⟩⟩

end AnomalousScaling.Weighted
