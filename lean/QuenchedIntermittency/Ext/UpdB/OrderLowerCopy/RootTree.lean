module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Weights.Bounds
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.TiltedCopy
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.HighOrder.Child.Window
import AnomalousScaling.Ext.Tree.ChildBound
import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Moments.Bounds
import IntermittentField.Block.Objects.Scales
import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.Consumption

/-! # The three root variables

Section 11, Steps 6g and 6h(5) (`12-order.tex:382, 400`). For the root window `w = (I, 0, l)` at the cutoff
`l`, the root variables are the sizes `Ξ_w(ι)` of (e.mom.tree) for the indices `ι₁` (the canonical error
`𝔈^{+,s₀}_w(𝔯_*)`), `ι₂` (the count exponential `e^{C_X 𝒳_w}`) and `∅`.

The bound (e.mom.tree) is used for the `d` directions `e_a`. The Lean form of the bound gives a variable
`Ψ i a` for each of them, and the root variable `Ξ i` is their mean over `a`. It has the same conditional
second moment, and `∑_a Ψ i a = d Ξ i`, so that the sum over `a` of the bounds is at most `100 d` times the
common factor on the event `{Σ ≤ 100}`, as in the source.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerCopy

/-- The indices `ι₁`, `ι₂` and `∅`: the canonical error at `(+, s₀)` and the radius `𝔯_*`, the count
exponential, and the constant. -/
@[expose] def rootIndex : Fin 3 → PureIndex RootAtom :=
  ![⟨0, [((.plus, true), 0)]⟩, ⟨1, []⟩, ⟨0, []⟩]

section Eval

variable {Ω : Type*} (X : Ω → ℝ≥0∞) (E : RootAtom × ℕ → Ω → ℝ≥0∞) (CX : ℝ) (ρ : ℕ → ℝ≥0∞) (ω : Ω)

theorem rootIndex_eval_zero : (rootIndex 0).eval X E ω = E ((.plus, true), 0) ω := by
  simp [rootIndex, PureIndex.eval]

theorem rootIndex_eval_one : (rootIndex 1).eval X E ω = X ω := by
  simp [rootIndex, PureIndex.eval]

theorem rootIndex_eval_two : (rootIndex 2).eval X E ω = 1 := by
  simp [rootIndex, PureIndex.eval]

theorem rootIndex_profile_zero : (rootIndex 0).profile CX ρ = ρ 0 := by
  simp [rootIndex, PureIndex.profile]

theorem rootIndex_profile_one :
    (rootIndex 1).profile CX ρ = 4 * ENNReal.ofReal (Real.exp CX) := by
  simp [rootIndex, PureIndex.profile]

theorem rootIndex_profile_two : (rootIndex 2).profile CX ρ = 1 := by
  simp [rootIndex, PureIndex.profile]

end Eval

private theorem rootIndex_length_le (i : Fin 3) : (rootIndex i).factors.length ≤ 1 := by
  fin_cases i <;> simp [rootIndex]

private theorem rootIndex_rate_le (i : Fin 3) : (rootIndex i).rate ≤ 1 := by
  fin_cases i <;> simp [rootIndex]

/-- The mean of finitely many variables has the same bound of the conditional second moment. -/
private theorem condLExp_mean_sq_le {Ω ι : Type*} [Fintype ι] [Nonempty ι] {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {Ψ : ι → Ω → ℝ≥0∞} (hΨ : ∀ a, Measurable (Ψ a))
    {c : ℝ≥0∞} (h : ∀ a, ∀ᵐ ω ∂μ, condLExp m μ (fun η ↦ Ψ a η ^ (2 : ℝ)) ω ≤ c) :
    ∀ᵐ ω ∂μ, condLExp m μ
      (fun η ↦ ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ a, Ψ a η) ^ (2 : ℝ)) ω ≤ c := by
  have hn : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn' : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h1 : (fun η ↦ ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ a, Ψ a η) ^ (2 : ℝ)) ≤
      (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ a, fun η ↦ Ψ a η ^ (2 : ℝ) := fun η ↦ by
    have := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : ι ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) (fun a ↦ Ψ a η)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hn hn'])
      (p := 2) one_le_two
    simpa only [← Finset.mul_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using this
  have hm (a : ι) : AEMeasurable (fun η ↦ Ψ a η ^ (2 : ℝ)) μ := ((hΨ a).pow_const _).aemeasurable
  filter_upwards [condLExp_mono (mΩ := m) (ae_of_all μ h1),
    condLExp_smul (mΩ := m) (P := μ) (∑ a, fun η ↦ Ψ a η ^ (2 : ℝ))
      (Finset.aemeasurable_sum _ fun a _ ↦ hm a) (Fintype.card ι : ℝ≥0∞)⁻¹,
    condLExp_finsetSum (mΩ := m) (P := μ) Finset.univ hm, ae_all_iff.2 h] with ω h2 h3 h4 h5
  refine h2.trans (h3.le.trans ?_)
  rw [Pi.smul_apply, h4, Finset.sum_apply, smul_eq_mul]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ h5 a)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hn hn',
    one_mul]

private theorem vecNorm_basisVec_eq {d : ℕ} (a : Fin d) : vecNorm (basisVec a) = 1 := by
  simp [vecNorm, EuclideanSpace.norm_eq, basisVec_apply]

/-- At the top scale of the window the shell sum is empty and the weight `Φ` is one. -/
private theorem phiWeight_top {d : ℕ} [NeZero d] {csg θ : ℝ} (hθ : 0 ≤ θ) (C p γ : ℝ) (w : Window d)
    (ω : ℤ → ShellField d) : phiWeight csg θ C p (windowShellSum γ w.scale w ω) = 1 := by
  have h : windowShellSum γ w.scale w ω = 0 := by simp [windowShellSum]
  have h' : (0 : ℝ) ^ 2 - θ ^ 2 ≤ 0 := by linarith only [sq_nonneg θ]
  rw [h, phiWeight, psiWeight, max_eq_right h', mul_zero, Real.exp_zero, ite_eq_right hθ.not_gt, add_zero]

/-- The structure functions at the scales of a residue below `l` are among those at `n + 2, …, l`. -/
private theorem residue_max_le {n l : ℤ} {h r b : ℕ} (hr : r < h) (hl : l = residueScale n h r b)
    (hn : n + 2 ≤ l) (F : ℤ → ℝ≥0∞) :
    max (F (n + 2)) ((Finset.range b).sup fun a ↦ F (residueScale n h r a)) ≤
      (Finset.Icc (n + 2) l).sup F := by
  have hmem {k : ℤ} (h1 : n + 2 ≤ k) (h2 : k ≤ l) : F k ≤ (Finset.Icc (n + 2) l).sup F :=
    Finset.le_sup (Finset.mem_Icc.2 ⟨h1, h2⟩)
  refine max_le (hmem le_rfl hn) (Finset.sup_le fun a ha ↦ ?_)
  have hab := Finset.mem_range.1 ha
  obtain ⟨h1, h2, h3⟩ := residueScale_step (n := n) (h := h) ⟨r, hr⟩ (j := b - 1 - a) (b := b) (by lia)
  rw [show (b : ℤ) - 1 - ((b - 1 - a : ℕ) : ℤ) = a by lia] at h1 h2
  exact hmem h1 (h2.trans (h3.trans_eq hl.symm))

/-- At the top scale of the window the maximal observable has one term. -/
private theorem flatObservable_top {d : ℕ} (σ : ℤ → ℝ) (Cδ ν : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ)
    (w : Window d) (ω : ℤ → ShellField d) : flatObservable σ Cδ ν n e' p w.scale w ω =
      maximalObservable σ Cδ n e' p w (coeffField ν w.scale ω) := by
  simp [flatObservable]

/-- The change of the maximum over the tree into the maximum of the structure functions. -/
private theorem robust_factor_le {p Ctr CM : ℝ} (hp : 0 < p) (hCtr : 0 ≤ Ctr) (hCM : 0 ≤ CM)
    {P R S X x : ℝ≥0∞} (hx : x ≤ (ENNReal.ofReal Ctr * P) ^ p * R * X)
    (hR : R ≤ ENNReal.ofReal (CM ^ p) * S) :
    x ≤ (ENNReal.ofReal (Ctr * CM) * P) ^ p * S * X := by
  refine hx.trans (mul_le_mul' ((mul_le_mul' le_rfl hR).trans_eq ?_) le_rfl)
  rw [← mul_assoc, ENNReal.ofReal_mul hCtr, ← ENNReal.ofReal_rpow_of_nonneg hCM hp.le,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  congr 2
  ring

/-- (e.mom.tree) at the root window for the three indices and one unit vector `e'`, with the maximum
over the scales of the tree. -/
private theorem exists_root_sizes (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ C Cδ₀ cT₀ : ℝ, 1 ≤ C ∧ 1 ≤ Cδ₀ ∧ 0 < cT₀ ∧
    ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1, ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32),
    ∀ CX : ℝ, 1 ≤ CX → ∀ δcnt ∈ Set.Ioc (0 : ℝ) 1, ∀ ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4),
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc 0 cT₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p : ℝ, 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h → ∀ e' : Vec d, vecNorm e' = 1 →
    ∀ (b : ℕ) (w : Window d), w.scale = residueScale n h r b →
    ∀ T : Finset ℤ, IsRoot h 1 w w.scale T → IsAdapted n h r b T → ∀ i : Fin 3,
    ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
      (∀ G ≤ outsideSigma M w,
        @Indep _ (localSigma M w w.scale) G (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
      ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M)
        (fun η ↦ (rootIndex i).eval
            (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w w.scale)
            (rootError M.nu M.gamma (sigmaBar M) w w.scale s₀ (rStar cT cstar γ h)) η ^ p *
          maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu w.scale η)) ω ≤
        (ENNReal.ofReal C * (rootIndex i).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h))) ^ p *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) * Ξ ω := by
  obtain ⟨Ctr, hCtr, Csl, -, csg₀, hcsg₀, cbT, hcbT, Cδ₀, hCδ₀, Htree⟩ :=
    exists_wtChildren_child_pointwise_gaussian_of_if_top_of_rarePower d hd hcstar
  refine ⟨Ctr, Cδ₀, cbT, hCtr, hCδ₀, hcbT.1, ?_⟩
  intro κ hκ β hβ s₀ hs₀ CX hCX δcnt hδcnt ε₀ hε₀
  obtain ⟨N, hN, hNβ, hNcap⟩ := leaf_choose_threshold_rarePower (κ := κ)
    (E := splitRareExponent d CX 1) hs₀.1 hβ.1
  obtain ⟨Ct, hCt, Htree⟩ := Htree hκ hs₀ hCX hδcnt hε₀ 1 1 (2 * N + 1) N le_rfl
    (Nat.le_succ _) le_rfl hN hβ hNβ hNcap
  refine ⟨Ct, hCt, fun Cδ hCδ cT hcT ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, Htree⟩ := Htree hCδ (cT := cT) hcT (le_refl Ct)
    (csg := csg₀) ⟨hcsg₀, le_rfl⟩ (m := 2) le_rfl (by linarith only [hcsg₀])
  refine ⟨γ₁, hγ₁, ?_⟩
  intro γ hγ p hp hpow M hM hR h hh n r hrh e' he' b w hw T hroot hT i
  obtain ⟨-, -, -, -, ς, F, H⟩ := Htree hγ hp hpow M hM hR h hh n r hrh e' he' b w hw w.scale T
    hroot hT w.scale le_rfl
  obtain ⟨-, -, hΞm, -, hΞ, hcond⟩ := H (rootIndex i)
    ((rootIndex_length_le i).trans (Nat.le_add_left 1 _)) (rootIndex_rate_le i)
  have hθ : 0 ≤ thetaOne cT cstar γ h := mul_nonneg (mul_nonneg (mul_nonneg hcT.1.le
    (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hcut : treeCutoff h w w.scale w = w.scale := ite_eq_left rfl
  simp only [phiWeight_top hθ, ENNReal.ofReal_one, mul_one, flatObservable_top] at hcond
  have key : ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M w] Ξ ∧
      (∀ G ≤ outsideSigma M w,
        @Indep _ (localSigma M w (treeCutoff h w w.scale w)) G (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
      ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M w) (completedLaw M)
        (fun η ↦ (rootIndex i).eval
            (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T w (treeCutoff h w w.scale w))
            (rootError M.nu M.gamma (sigmaBar M) w (treeCutoff h w w.scale w) s₀
              (rStar cT cstar γ h)) η ^ p *
          maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu w.scale η)) ω ≤
        (ENNReal.ofReal Ctr *
            (rootIndex i).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h))) ^ p *
          robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p ((b : ℤ) - 1) * Ξ ω :=
    ⟨_, hΞm, hΞ, hcond⟩
  rwa [hcut] at key

/-- The root variables from the variables of the `d` directions, for abstract factors `Z i` and
observables `F a`. -/
private theorem exists_mean_sizes {d : ℕ} [NeZero d] {cstar γ : ℝ} {M : ABKModel d}
    (hM : IsShellModel M γ cstar) {l : ℤ} {p Ctr CM : ℝ} (hp : 0 < p) (hCtr : 0 ≤ Ctr) (hCM : 0 ≤ CM)
    {Z : Fin 3 → (ℤ → ShellField d) → ℝ≥0∞} {F : Fin d → (ℤ → ShellField d) → ℝ≥0∞} {P : Fin 3 → ℝ≥0∞}
    {R S : Fin d → ℝ≥0∞} (hR : ∀ a, R a ≤ ENNReal.ofReal (CM ^ p) * S a)
    (H : ∀ i a, ∃ Ξ : (ℤ → ShellField d) → ℝ≥0∞, Measurable[outsideSigma M (baseWindow d l)] Ξ ∧
      (∀ G ≤ outsideSigma M (baseWindow d l),
        @Indep _ (localSigma M (baseWindow d l) l) G (completedSigma M) (completedLaw M) →
        ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
      ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M (baseWindow d l)) (completedLaw M)
        (fun η ↦ Z i η ^ p * F a η) ω ≤ (ENNReal.ofReal Ctr * P i) ^ p * R a * Ξ ω) :
    ∃ Ψ : Fin 3 → Fin d → (ℤ → ShellField d) → ℝ≥0∞,
      let Ξ := fun i ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω
      (∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) ∧
      (∀ jd : ℕ, 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 → ∀ i, ∀ᵐ ω ∂completedLaw M,
        condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
          (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8) ∧
      ∀ i a, ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M (baseWindow d l)) (completedLaw M)
        (fun η ↦ Z i η ^ p * F a η) ω ≤ (ENNReal.ofReal (Ctr * CM) * P i) ^ p * S a * Ψ i a ω := by
  choose Ψ hΨ h8 hb using H
  refine ⟨Ψ, fun i ↦ ?_, fun jd hjd i ↦ ?_, fun i a ↦ ?_⟩
  · exact (Finset.measurable_fun_sum _ fun a _ ↦ hΨ i a).const_mul _
  · have := condLExp_mean_sq_le (mΩ := completedSigma M)
      (fun a ↦ (hΨ i a).mono (outsideSigma_le_completedSigma M _) le_rfl)
      fun a ↦ h8 i a _ (copySigma_le_outsideSigma M hjd l) (indep_localSigma_copySigma M hM hjd l)
    simpa only [Fintype.card_fin] using this
  · filter_upwards [hb i a] with ω hω
    exact robust_factor_le hp hCtr hCM hω (hR a)

/-- **The three root variables** (`12-order.tex:382, 400`). Let `w = (I, 0, l)`, `n + 2 ≤ l`, at the orders
with `√(pγ) ≤ γ ^ β`. There are variables `Ψ i a`, for the indices `ι₁, ι₂, ∅` and the directions `e_a`,
which bound the conditional means of the pure factors times the maximal observable of the field `a_l`, as
in (e.mom.tree), where `Φ(0) = 1` at the top `l`. The root variables are `Ξ i = d⁻¹ ∑_a Ψ i a`. They are
measurable for `𝒰_w` and have conditional second moments at most `8` given `𝒢`, so that they are
admissible in `exists_tiltCopyLaw_good_prob`. The explicit forms of the pure factors and of their profiles
are the lemmas `rootIndex_eval_zero, …, rootIndex_profile_two`. -/
theorem exists_rootVariables (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ C Cδ₀ cT₀ : ℝ, 1 ≤ C ∧ 1 ≤ Cδ₀ ∧ 0 < cT₀ ∧
    ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1, ∀ β ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ s₀ ∈ Set.Ioc (0 : ℝ) (1 / 32),
    ∀ CX : ℝ, 1 ≤ CX → ∀ δcnt ∈ Set.Ioc (0 : ℝ) 1, ∀ ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4),
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc 0 cT₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀, ∀ p : ℝ, 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ n l : ℤ, n + 2 ≤ l →
    ∃ T : Finset ℤ, IsRoot h 1 (baseWindow d l) l T ∧
    ∃ Ψ : Fin 3 → Fin d → (ℤ → ShellField d) → ℝ≥0∞,
      let Ξ := fun i ω ↦ (d : ℝ≥0∞)⁻¹ * ∑ a, Ψ i a ω
      (∀ i, Measurable[outsideSigma M (baseWindow d l)] (Ξ i)) ∧
      (∀ jd : ℕ, 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2 → ∀ i, ∀ᵐ ω ∂completedLaw M,
        condLExp (sigmaGT M l ⊔ sigmaLE M l (cube 0 (l + jd))ᶜ) (completedLaw M)
          (fun η ↦ Ξ i η ^ (2 : ℝ)) ω ≤ 8) ∧
      ∀ i a, ∀ᵐ ω ∂completedLaw M, condLExp (outsideSigma M (baseWindow d l)) (completedLaw M)
        (fun η ↦ (rootIndex i).eval
            (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T (baseWindow d l) l)
            (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s₀ (rStar cT cstar γ h)) η ^ p *
          maximalObservable (sigmaBar M) Cδ n (basisVec a) p (baseWindow d l) (coeffField M.nu l η)) ω ≤
        (ENNReal.ofReal C * (rootIndex i).profile CX (radiusProfile Ct p γ (rStar cT cstar γ h))) ^ p *
          (Finset.Icc (n + 2) l).sup (structureFunction M n (basisVec a) (basisVec a) p) * Ψ i a ω := by
  obtain ⟨CM, hCM, cb, hcb, Hrob⟩ := robustMax_le_structureMax_of_rarePower hd hcstar
  obtain ⟨Ctr, Cδ₀, cbT, hCtr, hCδ₀, hcbT, Htree⟩ := exists_root_sizes d hd hcstar
  refine ⟨Ctr * CM, Cδ₀, min cb cbT, one_le_mul_of_one_le_of_one_le hCtr hCM, hCδ₀,
    lt_min hcb.1 hcbT, ?_⟩
  intro κ hκ β hβ s₀ hs₀ CX hCX δcnt hδcnt ε₀ hε₀
  obtain ⟨Ct, hCt, Htree⟩ := Htree κ hκ β hβ s₀ hs₀ CX hCX δcnt hδcnt ε₀ hε₀
  refine ⟨Ct, hCt, fun Cδ hCδ cT hcT ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, Htree⟩ := Htree Cδ hCδ cT ⟨hcT.1, hcT.2.trans (min_le_right ..)⟩
  obtain ⟨γ₂, hγ₂, Hrob⟩ := Hrob hκ hβ cT ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ hγ p hp hpow M hM hR h hh n l hn
  have hγ' : γ ∈ Set.Ioc 0 γ₁ := ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩
  have hh₀ : 0 < (h : ℤ) := by
    have := AnomalousScaling.Range.four_le_block_length hγ.1 (hγ'.2.trans hγ₁.2) hκ.1 hh
    lia
  obtain ⟨r, b, -, hw, -, -⟩ := IntermittentField.bkobj_residue (j₀ := 0) (j₁ := 0) hh₀
    (n := n) (m := l) (by simpa using hn)
  obtain ⟨T, hT, hroot⟩ := marked_residue_root (Nstar := 1) (V := baseWindow d l) hw
  refine ⟨T, hroot, ?_⟩
  exact exists_mean_sizes hM (zero_lt_one.trans_le hp) (zero_le_one.trans hCtr) (zero_le_one.trans hCM)
    (fun a ↦ (Hrob ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ hp hpow M hM hR h hh n r r.isLt _ _
      (vecNorm_basisVec_eq a) (vecNorm_basisVec_eq a) b).trans
      (mul_le_mul' le_rfl (residue_max_le r.isLt hw hn _)))
    fun i a ↦ Htree γ hγ' p hp hpow M hM hR h hh n r r.isLt (basisVec a) (vecNorm_basisVec_eq a) b
      (baseWindow d l) hw T hroot hT i

end QuenchedIntermittency.OrderLowerCopy
