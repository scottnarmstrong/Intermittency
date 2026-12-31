module

public import AnomalousScaling.Interfaces.WeightedChain
public import AnomalousScaling.Interfaces.WeightedMoments
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.HighOrder.Child.Window
import AnomalousScaling.Ext.Tree.ChildBound
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import IntermittentField.Block.Objects.Scales

/-!
# The maximal observable of a window at the orders `p ≤ γ ^ (-1 + δ)`

`sections/12-order.tex:41-66, 88`: the mean and the conditional mean of the maximal observable
`S^♭_w`, against the running maximum `max_{n + 2 ≤ l' ≤ l} 𝒮_p(l'; n)` of the structure functions.

* `orderWindowMoments_of_rarePower`: the general form, at the orders with `√(pγ) ≤ γ ^ β`, with the
  coefficient `csg` of the shell weight and the order `m` of its moment as parameters.
* `orderStep3_windowMoments`: the orders `2 ≤ p ≤ γ ^ (-1 + δ)`.
* `orderStep3_windowMoments_fixedOrder`: the form at a fixed `R` (`12-order.tex:65`), with
  `p ≤ B γ ^ (-1/2)`, the coefficient `csg / (16 R)` and the weight in `L^{2R}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency

/-- The mean of the maximal observable of `w` and its conditional mean given the outside
σ-algebra, at the orders with `√(pγ) ≤ γ ^ β`. The constants `C`, `Cδ`, `Csl`, `csg₀` and `cT` are
chosen before `κ`, `β`, `csg` and `m`. The shell weight has a moment of order `m` when
`m csg / 128 ≤ csg₀`, and the size `Ξ` has a second moment at most `8` given the outside σ-algebra
of a parent `V` of `w`. -/
theorem orderWindowMoments_of_rarePower (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ (C Cδ Csl csg₀ cT : ℝ), 1 ≤ C ∧ 1 ≤ Cδ ∧ 1 ≤ Csl ∧ 0 < csg₀ ∧ 0 < cT ∧
    ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1, ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ csg ∈ Set.Ioc 0 csg₀,
    ∀ m : ℝ, 2 ≤ m → m * (csg / 128) ≤ csg₀ → ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p : ℝ, 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ (w : Window d), n + 2 ≤ w.scale →
    ∀ top : ℤ, w.scale ≤ top →
      let S := (Finset.Icc (n + 2) w.scale).sup (structureFunction M n e' e' p)
      let F := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let Φ := fun ω ↦ ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
        (phiCoefficient Csl (chiConstant d) (badConstant d h)) p (windowShellSum γ top w ω))
      (∫⁻ ω, F ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * S ∧
      Measurable[outsideSigma M w] Φ ∧ eLpNorm Φ (ENNReal.ofReal m) (completedLaw M) ≤ 3 ∧
      ∀ V : Window d, (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
        outsideSigma M V ≤ outsideSigma M w ∧
        ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
          (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) F ω ≤
            ENNReal.ofReal (C ^ p) * S * Ξ ω * Φ ω) ∧
          ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M V) (completedLaw M)
            (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨C₁, hC₁, Cδ₁, hCδ₁, Hmean⟩ :=
    lintegral_flatObservable_le_structureMax_of_rarePower hd hcstar
  obtain ⟨CM, hCM, cb, hcb, Hrob⟩ := robustMax_le_structureMax_of_rarePower hd hcstar
  obtain ⟨Ctr, hCtr, Csl, hCsl, csg₀, hcsg₀, cbT, hcbT, Cδ₂, -, Htree⟩ :=
    exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower d hd hcstar
  have hCtr₀ : 0 ≤ Ctr := zero_le_one.trans hCtr
  have hCM₀ : 0 ≤ CM := zero_le_one.trans hCM
  refine ⟨max C₁ (Ctr * CM), max Cδ₁ Cδ₂, Csl, csg₀, min cb cbT, hC₁.trans (le_max_left ..),
    hCδ₁.trans (le_max_left ..), hCsl, hcsg₀, lt_min hcb.1 hcbT.1, ?_⟩
  intro κ hκ β hβ csg hcsg m hm hcoef
  obtain ⟨γ₁, hγ₁, Hmean⟩ := Hmean hκ hβ _ (le_max_left Cδ₁ Cδ₂)
  obtain ⟨γ₂, hγ₂, Hrob⟩ := Hrob hκ hβ (min cb cbT) ⟨lt_min hcb.1 hcbT.1, min_le_left ..⟩
  obtain ⟨N, hN, hNβ, hNcap⟩ := leaf_choose_threshold_rarePower (κ := κ) (s₀ := 1 / 32)
    (E := splitRareExponent d 1 1) (by norm_num) hβ.1
  obtain ⟨Cfr, -, Htree⟩ := Htree hκ (s₀ := 1 / 32) (by norm_num [Set.mem_Ioc]) (CX := 1) le_rfl
    (δcnt := 1) (by norm_num) (ε₀ := 1 / 4) (by norm_num) 1 1 (2 * N) N le_rfl le_rfl le_rfl
    hN hβ hNβ hNcap
  obtain ⟨γ₃, hγ₃, Htree⟩ := Htree (le_max_right Cδ₁ Cδ₂)
    (cT := min cb cbT) ⟨lt_min hcb.1 hcbT.1, min_le_right ..⟩ (le_refl Cfr) hcsg hm hcoef
  obtain ⟨γ₄, hγ₄, Hroot⟩ := exists_child_root_threshold d hκ.1
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), ⟨lt_min (lt_min hγ₁.1 hγ₂.1) (lt_min hγ₃.1 hγ₄.1),
    (min_le_left ..).trans ((min_le_left ..).trans hγ₁.2)⟩, ?_⟩
  intro γ hγ p hp hpow M hM hR h hh n e' he' w hn top htop S F Φ
  have hle₁ : γ ≤ γ₁ := hγ.2.trans ((min_le_left ..).trans (min_le_left ..))
  have hle₂ : γ ≤ γ₂ := hγ.2.trans ((min_le_left ..).trans (min_le_right ..))
  have hle₃ : γ ≤ γ₃ := hγ.2.trans ((min_le_right ..).trans (min_le_left ..))
  have hle₄ : γ ≤ γ₄ := hγ.2.trans ((min_le_right ..).trans (min_le_right ..))
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hh₀ : 0 < (h : ℤ) := by
    have := AnomalousScaling.Range.four_le_block_length hγ.1 (hle₁.trans hγ₁.2) hκ.1 hh
    omega
  obtain ⟨r, b, -, hw, -, -⟩ := IntermittentField.bkobj_residue (j₀ := 0) (j₁ := 0) hh₀
    (n := n) (m := w.scale) (by simpa using hn)
  have hrh : (r : ℕ) < h := r.isLt
  -- the scales of the residue lie between `n + 2` and `w.scale`
  have hmax : max (structureFunction M n e' e' p (n + 2))
      ((Finset.range b).sup fun a ↦ structureFunction M n e' e' p (residueScale n h r a)) ≤ S := by
    refine max_le (Finset.le_sup (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)) (Finset.sup_le fun a ha ↦ ?_)
    refine Finset.le_sup (f := structureFunction M n e' e' p) (Finset.mem_Icc.2 ⟨?_, ?_⟩)
    · have : (0 : ℤ) ≤ (a : ℤ) * h := by positivity
      rw [residueScale]
      omega
    · have : (a : ℤ) * h ≤ (b : ℤ) * h := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.1 ha).le) hh₀.le
      rw [hw, residueScale, residueScale]
      omega
  have hC (x : ℝ) (hx : 0 ≤ x) (hxC : x ≤ max C₁ (Ctr * CM)) :
      ENNReal.ofReal (x ^ p) ≤ ENNReal.ofReal (max C₁ (Ctr * CM) ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx hxC hp₀.le)
  refine ⟨(Hmean ⟨hγ.1, hle₁⟩ hp hpow M hM hR h hh n r hrh e' e' he' he' b w hw top htop).trans
    (mul_le_mul' (hC C₁ (zero_le_one.trans hC₁) (le_max_left ..)) hmax), ?_⟩
  have htree (cv : ℤ) (T : Finset ℤ) (hroot : IsRoot h 1 w cv T) (hT : IsAdapted n h r b T) :=
    Htree ⟨hγ.1, hle₃⟩ hp hpow M hM hR h hh n r hrh e' he' b w hw cv T hroot hT top htop
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) hw
    exact (htree _ T hroot hT).1
  · obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) hw
    exact (htree _ T hroot hT).2.1
  rintro V ⟨z, hz, rfl⟩
  have hV : V.scale = residueScale n h r ((b + 1 : ℕ) : ℤ) := by
    have h₁ : V.scale - (h : ℤ) = residueScale n h r b := hw
    rw [residueScale] at h₁ ⊢
    push_cast
    linear_combination h₁
  obtain ⟨-, ⟨T, -, hT, -, hroot⟩, hsub, hind⟩ :=
    Hroot ⟨hγ.1, hle₄⟩ M hM h hh n r b 1 le_rfl V hV z hz
  refine ⟨hsub, ?_⟩
  obtain ⟨-, -, -, -, ς, G, H⟩ := htree V.scale T hroot hT
  obtain ⟨-, -, hΞm, -, hΞ, hcond⟩ := H ⟨0, []⟩ (Nat.zero_le _) (Nat.zero_le _)
  have hcut : treeCutoff h (childWindow h V z) V.scale (childWindow h V z) = V.scale := by
    simp [treeCutoff]
  rw [← hcut] at hind
  refine ⟨_, hΞm, ?_, hΞ _ hsub hind⟩
  filter_upwards [hcond] with ω hω
  have hZ : (fun η ↦ PureIndex.eval (⟨0, []⟩ : PureIndex RootAtom)
      (rootCountExp M.nu (sigmaBar M) 1 1 (1 / 4) h T (childWindow h V z)
        (treeCutoff h (childWindow h V z) V.scale (childWindow h V z)))
      (rootError M.nu M.gamma (sigmaBar M) (childWindow h V z)
        (treeCutoff h (childWindow h V z) V.scale (childWindow h V z)) (1 / 32)
        (rStar (min cb cbT) cstar γ h)) η ^ p *
      flatObservable (sigmaBar M) (max Cδ₁ Cδ₂) M.nu n e' p top (childWindow h V z) η) = F := by
    funext η
    simp [PureIndex.eval, F]
  have hP : PureIndex.profile (⟨0, []⟩ : PureIndex RootAtom) 1
      (radiusProfile Cfr p γ (rStar (min cb cbT) cstar γ h)) = 1 := by
    simp [PureIndex.profile]
  rw [hZ] at hω
  refine hω.trans (mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl)
  rw [hP, mul_one, ENNReal.ofReal_rpow_of_nonneg hCtr₀ hp₀.le]
  refine (mul_le_mul' le_rfl ((Hrob ⟨hγ.1, hle₂⟩ hp hpow M hM hR h hh n r hrh e' e' he' he' b).trans
    (mul_le_mul' le_rfl hmax))).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hCtr₀ _), ← Real.mul_rpow hCtr₀ hCM₀]
  exact mul_le_mul' (hC _ (mul_nonneg hCtr₀ hCM₀) (le_max_right ..)) le_rfl

/-- At the orders `p ≤ γ ^ (-1 + δ)` one has `√(pγ) ≤ γ ^ β` for `β ≤ δ / 2`. -/
theorem order_sqrt_mul_le_rpow {γ p δ β : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hp : p ≤ γ ^ (-1 + δ)) (hβ : β ≤ δ / 2) : Real.sqrt (p * γ) ≤ γ ^ β := by
  have h₁ : p * γ ≤ γ ^ δ := by
    refine (mul_le_mul_of_nonneg_right hp hγ.le).trans_eq ?_
    rw [← Real.rpow_add_one hγ.ne']
    congr 1
    ring
  refine (Real.sqrt_le_sqrt h₁).trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hγ.le]
  exact Real.rpow_le_rpow_of_exponent_ge hγ hγ₁ (by linarith only [hβ])

/-- The window moments at the orders `2 ≤ p ≤ γ ^ (-1 + δ)` (`12-order.tex:41-66, 88`). The mean of
the maximal observable of a window `w` of scale `l` is at most `C ^ p` times the running maximum of
`𝒮_p(l'; n)` over `n + 2 ≤ l' ≤ l`; for a child `w` of `V` the conditional mean given the outside
σ-algebra of `w` has the same bound with the factor `Ξ Φ`, where `Φ` is the shell weight and `Ξ` has
a conditional second moment at most `8` given the outside σ-algebra of `V`. The constants are chosen
before `κ` and `δ`. -/
theorem orderStep3_windowMoments :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
    ∃ (C Cδ Csl csg cT : ℝ), 1 ≤ C ∧ 1 ≤ Cδ ∧ 1 ≤ Csl ∧ 0 < csg ∧ 0 < cT ∧
    ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (2 : ℝ) (γ ^ (-1 + δ)),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ (w : Window d), w.rot = 1 → n + 2 ≤ w.scale →
    ∀ top : ℤ, w.scale ≤ top →
      let h := (blockLength κ γ).toNat
      let S := (Finset.Icc (n + 2) w.scale).sup (structureFunction M n e' e' p)
      let F := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let Φ := fun ω ↦ ENNReal.ofReal (phiWeight csg (thetaOne cT cstar γ h)
        (phiCoefficient Csl (chiConstant d) (badConstant d h)) p (windowShellSum γ top w ω))
      (∫⁻ ω, F ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * S ∧
      (n + 2 + (h : ℤ) ≤ w.scale → w.scale + h ≤ top → ∀ (V : Window d), V.scale = w.scale + h →
        (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) → outsideSigma M V ≤ outsideSigma M w ∧
        ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
          (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) F ω ≤
            ENNReal.ofReal (C ^ p) * S * Ξ ω * Φ ω) ∧
          ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M V) (completedLaw M)
            (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) := by
  intro d _ hd cstar hcstar
  obtain ⟨C, Cδ, Csl, csg, cT, hC, hCδ, hCsl, hcsg, hcT, H⟩ :=
    orderWindowMoments_of_rarePower d hd hcstar
  refine ⟨C, Cδ, Csl, csg, cT, hC, hCδ, hCsl, hcsg, hcT, fun κ hκ δ hδ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H κ hκ (min (δ / 2) (1 / 4))
    ⟨lt_min (half_pos hδ.1) (by norm_num), min_le_right ..⟩ csg ⟨hcsg, le_rfl⟩ 8 (by norm_num)
    (by linarith only [hcsg])
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ p hp M hM hR n e' he' w _ hn top htop h
  have hh : (h : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  obtain ⟨h₁, -, -, h₂⟩ := H γ hγ p (one_le_two.trans hp.1)
    (order_sqrt_mul_le_rpow hγ.1 (hγ.2.trans (hγ₀.2.trans (by norm_num))) hp.2 (min_le_left ..))
    M hM hR h hh n e' he' w hn top htop
  exact ⟨h₁, fun _ _ V _ ↦ h₂ V⟩

/-- The window moments at a fixed `R` (`12-order.tex:65`): the orders `1 ≤ p ≤ B γ ^ (-1/2)` and the
shell weight with the coefficient `csg / (16 R)`, whose moment of order `2 R` is bounded. The
constants are chosen before `κ`, `R` and `B`. -/
theorem orderStep3_windowMoments_fixedOrder (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ (C Cδ Csl csg cT : ℝ), 1 ≤ C ∧ 1 ≤ Cδ ∧ 1 ≤ Csl ∧ 0 < csg ∧ 0 < cT ∧
    ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1, ∀ R : ℝ, 1 ≤ R → ∀ B : ℝ, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p ∈ Set.Icc (1 : ℝ) (B * γ ^ (-(1 / 2) : ℝ)),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ (w : Window d), n + 2 ≤ w.scale →
    ∀ top : ℤ, w.scale ≤ top →
      let S := (Finset.Icc (n + 2) w.scale).sup (structureFunction M n e' e' p)
      let F := flatObservable (sigmaBar M) Cδ M.nu n e' p top w
      let Φ := fun ω ↦ ENNReal.ofReal (phiWeight (csg / (16 * R)) (thetaOne cT cstar γ h)
        (phiCoefficient Csl (chiConstant d) (badConstant d h)) p (windowShellSum γ top w ω))
      (∫⁻ ω, F ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p) * S ∧
      Measurable[outsideSigma M w] Φ ∧ eLpNorm Φ (ENNReal.ofReal (2 * R)) (completedLaw M) ≤ 3 ∧
      ∀ V : Window d, (∃ z ∈ cellIndex d 0 h, w = childWindow h V z) →
        outsideSigma M V ≤ outsideSigma M w ∧
        ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
          (∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M) F ω ≤
            ENNReal.ofReal (C ^ p) * S * Ξ ω * Φ ω) ∧
          ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M V) (completedLaw M)
            (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8 := by
  obtain ⟨C, Cδ, Csl, csg, cT, hC, hCδ, hCsl, hcsg, hcT, H⟩ :=
    orderWindowMoments_of_rarePower d hd hcstar
  refine ⟨C, Cδ, Csl, csg, cT, hC, hCδ, hCsl, hcsg, hcT, fun κ hκ R hR₁ B ↦ ?_⟩
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hc : csg / (16 * R) ≤ csg :=
    div_le_self hcsg.le (by linarith only [hR₁])
  obtain ⟨γ₀, hγ₀, H⟩ := H κ hκ (1 / 8) (by norm_num [Set.mem_Ioc]) (csg / (16 * R))
    ⟨by positivity, hc⟩ (2 * R) (by linarith only [hR₁]) (by
      rw [show 2 * R * (csg / (16 * R) / 128) = csg / 1024 by field_simp; norm_num]
      linarith only [hcsg])
  have hB : 0 < max B 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨min γ₀ ((max B 1)⁻¹ ^ (4 : ℕ)), ⟨lt_min hγ₀.1 (by positivity),
    (min_le_left ..).trans hγ₀.2⟩, ?_⟩
  intro γ hγ p hp M hM hrot h hh
  have hγ₁ : γ ≤ 1 := hγ.2.trans ((min_le_left ..).trans (hγ₀.2.trans (by norm_num)))
  have hBγ : max B 1 ≤ γ ^ (-(1 / 4) : ℝ) := by
    have h₁ : γ ^ (1 / 4 : ℝ) ≤ (max B 1)⁻¹ := by
      refine (Real.rpow_le_rpow hγ.1.le (hγ.2.trans (min_le_right ..)) (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [Real.rpow_neg hγ.1.le]
    exact (le_inv_comm₀ (Real.rpow_pos_of_pos hγ.1 _) hB).1 h₁
  have hp' : p ≤ γ ^ (-1 + 1 / 4 : ℝ) := by
    refine hp.2.trans ((mul_le_mul_of_nonneg_right ((le_max_left ..).trans hBγ)
      (Real.rpow_nonneg hγ.1.le _)).trans_eq ?_)
    rw [← Real.rpow_add hγ.1]
    norm_num
  exact H γ ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩ p hp.1
    (order_sqrt_mul_le_rpow hγ.1 hγ₁ hp' (by norm_num)) M hM hrot h hh

end QuenchedIntermittency
