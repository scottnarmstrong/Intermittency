module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Root.Defs.Expansion

/-!
# Observables of windows

AZ Definition 14.1(c) (`d.inc.objects`, `sections/14-increments.tex:16`): a functional of the
solutions in a window, and the observables formed from it as `S*`, `S°`, `S^♭`, `S^{°♭}`, `S^rob`,
`S̄^rob` and `𝖬` are formed from the cell moment of the gradient.
-/

/-
The statements proved in this folder (`ObservableBase` is defined in `Defs.lean`).

theorem observable_root (`Root.lean`; `l.inc.tree`: Corollary `c.wt.root` for observables)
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
        obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p ((b : ℤ) - 1)

theorem observable_children (`Children.lean`; the last assertion of `l.inc.tree`): the quantifiers
  of `p_wt_children_of_one_le`, for `b ≥ 1`, the hypotheses on `O` as above and
    ∫⁻ ω, Y ω ^ p * obsMaximal O (sigmaBar M) Cδ V (coeffField M.nu V.scale ω) ∂completedLaw M ≤
      ENNReal.ofReal (C * Mb) ^ p *
        obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p ((b : ℤ) - 2)

theorem observable_leaf (`Leaf.lean`; `l.inc.leaf`)
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {Cb : ℝ}, 1 ≤ Cb →
  ∀ {κ : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → ∀ cT ∈ Set.Ioc 0 cb,
  ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n : ℤ) (r : ℕ), r < h →
  ∀ O : Window d → (Vec d → ℝ) → ℝ≥0∞, IsWindowObservable n h p O →
  ObservableBase M O n h p (thetaOne cT cstar γ h) Cb →
  ∀ 𝒟 : ℤ → ℝ≥0∞, (∀ l, n + 2 ≤ l →
    ∫⁻ ω, obsAffine O (baseWindow d l) (coeffField M.nu l ω) ∂M.P.toMeasure ≤ 𝒟 l) →
  ∀ a : ℤ, 1 ≤ a →
    obsRobustMean M O γ (thetaOne cT cstar γ h) (residueScale n h r a) ^ (1 / p) ≤
      ENNReal.ofReal (chiConstant d * Csl) * 𝒟 (residueScale n h r (a - 1)) ^ (1 / p) +
        2⁻¹ * obsRobustMax M O γ (thetaOne cT cstar γ h) (3 ^ Cb * Cb) n h r p (a - 2) ^ (1 / p)
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- The class of the observables of AZ Definition 14.1(c), at the order `p`, the cell scale `n` and
the block length `h`: the functionals of the functions of `L²(W_V)`, for the windows `V` of scale at
least `n + 2`, whose `1/p`-th power is a seminorm vanishing on the constants, which are the average
over the children of the step `h` (Definition `d.wt.tree`), obey the pullback identity, and depend
lower semicontinuously on the field along the affine solutions. The additivity is asked, as in the
source, for the one step `h` of the tree and for no other step. Of the continuity in the source only
this weak form is asked, as it is all that is used. -/
structure IsWindowObservable [NeZero d] (n : ℤ) (h : ℕ) (p : ℝ)
    (O : Window d → (Vec d → ℝ) → ℝ≥0∞) : Prop where
  /-- Functions which differ by a constant, almost everywhere in the window. -/
  congr_add_const {V : Window d} (hV : n + 2 ≤ V.scale) {u v : Vec d → ℝ}
    (hv : MemLp v 2 (volume.restrict V.carrier)) (k : ℝ)
    (h : u =ᵐ[volume.restrict V.carrier] fun x ↦ v x + k) : O V u = O V v
  /-- Homogeneity of degree `p`. -/
  smul {V : Window d} (hV : n + 2 ≤ V.scale) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict V.carrier)) {c : ℝ} (hc : 0 ≤ c) :
    O V (fun x ↦ c * u x) = ENNReal.ofReal c ^ p * O V u
  /-- The triangle inequality. -/
  add_le {V : Window d} (hV : n + 2 ≤ V.scale) {u v : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict V.carrier)) (hv : MemLp v 2 (volume.restrict V.carrier)) :
    O V (fun x ↦ u x + v x) ^ (1 / p) ≤ O V u ^ (1 / p) + O V v ^ (1 / p)
  /-- The tiling by the children, of the step `h`. -/
  tiling {w : Window d} (hw : n + 2 ≤ w.scale - h) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict w.carrier)) :
    O w u = (∑ᶠ z ∈ cellIndex d 0 h, O (childWindow h w z) u) / (cellIndex d 0 h).ncard
  /-- The pullback identity. -/
  pullback {V : Window d} (hV : n + 2 ≤ V.scale) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict V.carrier)) :
    O V u = O (baseWindow d V.scale) fun z ↦ u (matVecMul (V.rot : Mat d) (z + V.centre))
  /-- Lower semicontinuity in the field, for continuous fields with symmetric part `ν Id`. -/
  lsc {V : Window d} (hV : n + 2 ≤ V.scale) {ν : ℝ} (hν : 0 < ν) {a : ℕ → CoeffField d}
    {b : CoeffField d} (ha : ∀ k, IsUniformlyElliptic V.carrier (a k))
    (hb : IsUniformlyElliptic V.carrier b)
    (hac : ∀ k, ContinuousOn (a k) (closure V.carrier)) (hbc : ContinuousOn b (closure V.carrier))
    (has : ∀ k, ∀ x ∈ closure V.carrier, symmPart (a k x) = ν • (1 : Mat d))
    (hbs : ∀ x ∈ closure V.carrier, symmPart (b x) = ν • (1 : Mat d))
    (hab : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x ∈ closure V.carrier, ∀ i j, |a k x i j - b x i j| ≤ ε)
    (ξ : Vec d) {c : ℝ≥0∞}
    (hc : c < O V (TwoLevel.solutionFun V.carrier (rotCube_isDomain V.rot.2 V.centre V.scale)
      b hb ξ 0)) :
    ∀ᶠ k in atTop, c < O V (TwoLevel.solutionFun V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) (a k) (ha k) ξ 0)

/-- `S'*_V(a)`, over the admissible pairs of size at most one. -/
@[expose] noncomputable def obsMaximal (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (σbar : ℤ → ℝ) (Cδ : ℝ)
    (V : Window d) (a : CoeffField d) : ℝ≥0∞ :=
  ⨆ (u : H1Function V.carrier) (g : Vec d → Vec d) (_ : IsAdmissiblePair V a u g)
    (_ : normalizedSize σbar Cδ V.scale V.carrier u.toFun g ≤ 1), O V u.toFun

/-- `S'°_V(a)`, over the affine solutions of unit slope. -/
@[expose] noncomputable def obsAffine [NeZero d] (O : Window d → (Vec d → ℝ) → ℝ≥0∞)
    (V : Window d) (a : CoeffField d) : ℝ≥0∞ :=
  ⨆ (ha : IsUniformlyElliptic V.carrier a) (ξ : Vec d) (_ : vecNorm ξ = 1),
    O V (TwoLevel.solutionFun V.carrier (rotCube_isDomain V.rot.2 V.centre V.scale) a ha ξ 0)

/-- `S'^♭_w`, the maximum of `S'*_w` over the cutoffs up to the top. -/
@[expose] noncomputable def obsFlat (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (σbar : ℤ → ℝ) (Cδ ν : ℝ)
    (top : ℤ) (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (Finset.Icc w.scale top).sup fun l ↦ obsMaximal O σbar Cδ w (coeffField ν l ω)

/-- `S'^{°♭}_w`, the maximum of `S'°_w` over the cutoffs up to the top. -/
@[expose] noncomputable def obsFlatAffine [NeZero d] (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (ν : ℝ)
    (top : ℤ) (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (Finset.Icc w.scale top).sup fun l ↦ obsAffine O w (coeffField ν l ω)

/-- `S'^rob_w`, the supremum of `S'°_w(a_l + K)` over the perturbations `K ∈ 𝒦_w(2θ₁)`. -/
@[expose] noncomputable def obsRobust [NeZero d] (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (ν γ θ₁ : ℝ)
    (w : Window d) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ K ∈ w.perturbations γ (2 * θ₁), obsAffine O w fun y ↦ coeffField ν w.scale ω y + K y

/-- `S̄'^rob_l`, the mean of `S'^rob` at the window `(I, 0, l)`. -/
@[expose] noncomputable def obsRobustMean [NeZero d] (M : ABKModel d)
    (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (γ θ₁ : ℝ) (l : ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, obsRobust O M.nu γ θ₁ (baseWindow d l) ω ∂M.P.toMeasure

/-- `𝖬'_a = max {K^p, S̄'^rob_{m_1}, …, S̄'^rob_{m_a}}`. -/
@[expose] noncomputable def obsRobustMax [NeZero d] (M : ABKModel d)
    (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (γ θ₁ K : ℝ) (n : ℤ) (h r : ℕ) (p : ℝ) (a : ℤ) : ℝ≥0∞ :=
  max (ENNReal.ofReal K ^ p)
    ((Finset.Icc 1 a).sup fun a' ↦ obsRobustMean M O γ θ₁ (residueScale n h r a'))

/-- The base moment property of an observable (the hypothesis of `l.inc.tree`, in the form in which
`l.inc.base` gives it): at every window of scale at most `n + 2h + 1`, `S'^♭_w` (with `C_δ = 1`)
has a measurable majorant whose conditional second moment is a polynomial of the shell sum. -/
@[expose] def ObservableBase (M : ABKModel d) (O : Window d → (Vec d → ℝ) → ℝ≥0∞) (n : ℤ) (h : ℕ)
    (p θ₁ Cb : ℝ) : Prop :=
  ∀ (top : ℤ) (w : Window d), n + 2 ≤ w.scale → w.scale ≤ top → w.scale - n ≤ 2 * (h : ℤ) + 1 →
    ∃ F : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] F ∧
      (∀ᵐ ω ∂completedLaw M, obsFlat O (sigmaBar M) 1 M.nu top w ω ≤ F ω) ∧
      ∀ᵐ ω ∂completedLaw M,
        condLExp (outsideSigma M w) (completedLaw M) (fun η ↦ F η ^ (2 : ℝ)) ω ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Cb ^ p * (1 + windowShellSum M.gamma top w ω / θ₁) ^ (Cb * p))

end AnomalousScaling.Weighted
