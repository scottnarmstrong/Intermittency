module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.One.Diff.Moments.Independent
public import ScalarMultifractal.One.Diff.Moments.Shells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Weighted.Children.TreeChild
import AnomalousScaling.Weighted.Moments.Robust
import AnomalousScaling.Weighted.Shells.Tails
import AnomalousScaling.Weighted.Sigma.Independence
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.Tree.ShellWeight
import AnomalousScaling.Weighted.TreeBottom.CondHolder
import IntermittentField.Exponents.Maximal.CondAbstract
import IntermittentField.Exponents.Maximal.Condition
import IntermittentField.Exponents.Maximal.Geometry
import IntermittentField.Exponents.Maximal.Moment
import IntermittentField.Exponents.Maximal.Sigma
import IntermittentField.Ext.Max.Moments

/-! # The conditional mean of the maximal observable (Section 14.2, Step 2e)

Source: `sections/14b-one.tex:320-326`. For a window `w` without rotation, of scale `l - g`, whose centre
is within `3^l/2` of `z`, and `Q = z + □_i`, `i ≥ l + j_d`, almost surely
`E[S^♭_w | 𝒢] ≤ C e^{c H̃²} 𝒮_p(l - g; n)`, with `𝒢 = 𝓕_{>l} ∨ 𝓕_{≤l}(ℝ^d ∖ Q)` and
`H̃ = ∑_{l<k≤0} 3^{-(1-γ)(k-l)} ζ_k(U)`. The source takes `g = 0` and the constant `c` of the shell weight.
Here the window is lowered by a number `g` of scales which exceeds the block length, so that `𝒢` is
contained in the exterior σ-algebra of a parent of `w`; then `c > 0` is arbitrary. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Moments

variable {d : ℕ} [NeZero d]

/-- The conditional Cauchy–Schwarz step with the weight `A exp(s/128 (x' + x'')²)`, where `x'` is
independent of `𝒢` and `x''` is measurable for `𝒢`. -/
private theorem condLExp_le_exp_far {Ω : Type*} {𝒢 𝒰V 𝒰w m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsProbabilityMeasure μ] (h1 : 𝒢 ≤ 𝒰V) (h2 : 𝒰V ≤ 𝒰w) (h3 : 𝒰w ≤ m₀)
    {x' x'' : Ω → ℝ} {s A : ℝ} (hx' : Measurable[m₀] x') (hx'' : Measurable[𝒢] x'')
    (hind : Indep 𝒢 (MeasurableSpace.comap x' inferInstance) μ) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hgauss : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * x' ω ^ 2)) ∂μ ≤ 2)
    {F Ξ Φ : Ω → ℝ≥0∞} {K : ℝ≥0∞} (hF : AEMeasurable F μ) (hΞ : Measurable[𝒰w] Ξ)
    (hΦ : Measurable[𝒰w] Φ) (hcond : ∀ᵐ ω ∂μ, μ⁻[F | 𝒰w] ω ≤ K * Ξ ω * Φ ω)
    (hsize : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ Ξ η ^ (2 : ℝ) | 𝒰V] ω ≤ 8)
    (hΦA : ∀ ω, Φ ω ≤ ENNReal.ofReal (A * Real.exp (s / 128 * (x' ω + x'' ω) ^ 2))) :
    ∀ᵐ ω ∂μ, μ⁻[F | 𝒢] ω ≤
      ENNReal.ofReal (Real.exp (s / 64 * x'' ω ^ 2)) * (K * ENNReal.ofReal (4 * A)) := by
  have hg := h1.trans (h2.trans h3)
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (s / 64 * x'' ω ^ 2))
  let I : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (-(s / 64 * x'' ω ^ 2)))
  have hGm : Measurable[𝒢] G := ((hx''.pow_const 2).const_mul _).exp.ennreal_ofReal
  have hIm : Measurable[𝒢] I := (((hx''.pow_const 2).const_mul _).neg).exp.ennreal_ofReal
  have hGI (ω) : G ω * I ω = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  have hIw : Measurable[𝒰w] I := hIm.mono (h1.trans h2) le_rfl
  -- the weight without the factor `G`
  have hw : ∀ᵐ ω ∂μ, ω ∈ Set.univ → μ⁻[fun η ↦ (I η * Φ η) ^ (2 : ℝ) | 𝒢] ω ≤
      ENNReal.ofReal (A ^ 2) * 2 := by
    let V : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (s * x' ω ^ 2))
    have hVx : Measurable[MeasurableSpace.comap x' inferInstance] V :=
      (((comap_measurable x').pow_const 2).const_mul s).exp.ennreal_ofReal
    have h := condLExp_le_mul_of_indep (μ := μ) hg (G := fun _ ↦ ENNReal.ofReal (A ^ 2)) (V := V)
      (F := fun η ↦ (I η * Φ η) ^ (2 : ℝ)) measurable_const (hVx.mono hx'.comap_le le_rfl)
      (indep_of_indep_of_le_right hind hVx.comap_le) (.of_forall fun ω ↦ by
        have h4 : I ω * Φ ω ≤ ENNReal.ofReal (A * Real.exp (s / 64 * x' ω ^ 2)) := by
          refine (mul_le_mul' le_rfl (hΦA ω)).trans ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
          nlinarith [mul_nonneg hs (sq_nonneg (x' ω - x'' ω))]
        refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans ?_
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        push_cast
        nlinarith [mul_nonneg hs (sq_nonneg (x' ω))])
    exact h.mono fun ω h _ ↦ h.trans (mul_le_mul' le_rfl hgauss)
  have hc : ∀ᵐ ω ∂μ, μ⁻[fun η ↦ I η * F η | 𝒰w] ω ≤ K * Ξ ω * (I ω * Φ ω) := by
    filter_upwards [hcond, wtCondLExp_mul_of_measurable h3 hIw hF] with ω h h'
    rw [h', mul_left_comm]
    exact mul_le_mul' le_rfl h
  have hB : (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (A ^ 2) * 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (4 * A) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (8 : ℝ≥0∞) * (ENNReal.ofReal (A ^ 2) * 2) = ENNReal.ofReal ((4 * A) ^ (2 : ℝ)) by
        rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (by norm_num), Real.rpow_two]
        congr 1
        ring,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (by positivity)]
    norm_num
  filter_upwards [exmax_condLExp_cauchy h1 h2 h3 hΞ (hIw.mul hΦ) hc hsize hw,
    wtCondLExp_mul_of_measurable hg hGm (((hIm.mono hg le_rfl).aemeasurable).mul hF)] with ω h4 h5
  have e : (fun η ↦ G η * (I η * F η)) = F := funext fun η ↦ by rw [← mul_assoc, hGI, one_mul]
  have h6 := h4 (Set.mem_univ ω)
  rw [hB] at h6
  change μ⁻[fun η ↦ G η * (I η * F η) | 𝒢] ω = G ω * μ⁻[fun η ↦ I η * F η | 𝒢] ω at h5
  rw [e] at h5
  rw [h5]
  exact mul_le_mul' le_rfl h6

/-- A window `w` without rotation whose centre is within `3^l/2` of `z` and whose scale is at most `l - 4`:
its neighbourhood lies in `z + □_i`, `i ≥ l + j_d`, at the distance at least `√d 3^l` from the complement. -/
theorem window_geometry {jd : ℕ} (hjd : 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd)
    {w : Window d} (hw : w.rot = 1) {l i : ℤ} (hwl : w.scale + 4 ≤ l) {z : Vec d}
    (hcz : ‖w.centre - z‖ ≤ (3 : ℝ) ^ l / 2) (hi : l + jd ≤ i) :
    w.nbhd (rhoC d + 3) ⊆ cube z i ∧ ∀ x ∈ w.nbhd (rhoC d + 3), ∀ x' ∈ (cube z i)ᶜ,
      Real.sqrt d * (3 : ℝ) ^ l ≤ vecNorm (x - x') := by
  obtain ⟨V, hVs, hVz⟩ := exmax_exists_parent 0 w
  obtain ⟨-, -, hdist⟩ := exmax_geom_child hjd hw hVs hVz (ls := l) (by omega) hcz
  have hQi : cube z (l + jd) ⊆ cube z i := TwoLevel.chainA_cube_subset z hi
  have hdist' : ∀ x ∈ w.nbhd (rhoC d + 3), ∀ x' ∈ (cube z i)ᶜ,
      Real.sqrt d * (3 : ℝ) ^ l ≤ vecNorm (x - x') := fun x hx x' hx' ↦
    hdist x hx x' fun h ↦ hx' (hQi h)
  refine ⟨fun x hx ↦ by_contra fun hx' ↦ ?_, hdist'⟩
  have h := hdist' x hx x hx'
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
  have h0 : vecNorm (x - x) = 0 := by simp [vecNorm]
  rw [h0] at h
  exact absurd h (not_le.2 (by positivity))

/-- **The conditional mean of the maximal observable** given the shells outside `Q = z + □_i` and those
of scale above `l`, for a window which is lowered by `g` scales. -/
theorem exists_condLExp_flat_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Cδ : ℝ, ∀ p : ℝ, 1 ≤ p → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ c : ℝ, 0 < c → ∃ (g : ℕ) (C : ℝ), 4 ≤ g ∧ 0 < C ∧
    ∀ jd : ℕ, 8 * (rhoC d + 3) * (Real.sqrt d + 1) ≤ (3 : ℝ) ^ jd → ∀ M : ABKModel d,
    IsShellModel M γ cstar → IsRotationInvariant M → ∀ (n l i : ℤ) (hn : n + 2 + (blockLength κ γ).toNat + g ≤ l), l ≤ 0 →
    l + jd ≤ i → molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ w : Window d, w.rot = 1 → ∀ (hws : w.scale = l - g),
    ∀ (z : Vec d) (U : Set (Vec d)), ‖w.centre - z‖ ≤ (3 : ℝ) ^ l / 2 →
    cube z i ⊆ U → Bornology.IsBounded U →
    ∀ᵐ ω ∂completedLaw M, condLExp (sigmaGT M l ⊔ sigmaLE M l (cube z i)ᶜ) (completedLaw M)
        (flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w) ω ≤
      ENNReal.ofReal (C * Real.exp (c * exprojShellPsi γ U l 0 ω ^ 2)) *
        structureFn M e' p w.scale n (by omega) := by
  obtain ⟨cG, hcG, hcG1, Hg⟩ := windowShellSum_gaussian d
  obtain ⟨csg₀, hcsg₀, C, hC, Csl, hCsl, cT, hcT, Cδ, hCδ, H⟩ := exmax_moments_of_one_le d hd hcstar hκ
  set csg := min csg₀ cG with hcsg
  have hcsg0 : 0 < csg := lt_min hcsg₀ hcG
  refine ⟨Cδ, fun p hp ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H csg ⟨hcsg0, min_le_left _ _⟩ Cδ le_rfl p
  refine ⟨γ₀, hγ₀.1, fun γ hγ hγle c hc ↦ ?_⟩
  set h := (blockLength κ γ).toNat with hh
  have hγ4 : γ ≤ 1 / 4 := hγle.trans (hγ₀.2.trans (by norm_num))
  obtain ⟨g₁, hg₁⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 3 : ℝ) < 1)
  set CΦ : ℝ := 4 * (1 + Csl * chiConstant d + 5 * badConstant d h) with hCΦ
  have hCΦ0 : 0 ≤ CΦ := by
    have h1 : 0 ≤ chiConstant d := by unfold chiConstant; positivity
    have h2 : 0 ≤ badConstant d h := by unfold badConstant; positivity
    have h3 : 0 ≤ Csl := zero_le_one.trans hCsl
    positivity
  have hA : 0 < 1 + CΦ ^ p := by have := Real.rpow_nonneg hCΦ0 p; linarith
  refine ⟨g₁ + (h + 4), C ^ p * (4 * (1 + CΦ ^ p)), by omega, by positivity, ?_⟩
  intro jd hjd M hM hrot n l i hn hl0 hi hmol e' he' w hw hws z U hcz hU hUb
  set g := g₁ + (h + 4) with hg
  obtain ⟨V, hVs, hVz⟩ := exmax_exists_parent h w
  obtain ⟨-, hclQ, -⟩ := exmax_geom_child hjd hw hVs hVz (ls := l) (by omega) hcz
  have hQi : cube z (l + jd) ⊆ cube z i := TwoLevel.chainA_cube_subset z hi
  obtain ⟨hnb, hdist'⟩ := window_geometry hjd hw (l := l) (by omega) hcz hi
  replace hU := hnb.trans hU
  obtain ⟨-, Ξ, hΞ, -, hcond, hchild⟩ := H γ hγ hγle p hp le_rfl M hM hrot n hmol e' he' w (by omega) 0 V
    (by omega) (.inr ⟨by omega, hVz⟩)
  obtain ⟨z', hz', hwz'⟩ := hVz
  obtain ⟨hUV, hsize⟩ := hchild z' hz' hwz'
  obtain rfl : M.gamma = γ := hM.1
  have hwl : w.scale ≤ l := by omega
  have hGV : sigmaGT M l ⊔ sigmaLE M l (cube z i)ᶜ ≤ outsideSigma M V :=
    exmax_sigma_le M (c := V.scale) (by omega) (Set.compl_subset_compl.2 (hclQ.trans hQi))
  have hwcs := outsideSigma_le_completedSigma M w
  have hx'loc := measurable_windowShellSum_localSigma M M.gamma w (le_refl l)
  have hx'm : Measurable fun ω ↦ windowShellSum M.gamma l w ω :=
    @measurable_windowShellSum d _ MeasurableSpace.pi M.gamma l w id
      fun k _ ↦ (measurable_windowShellSize _ _ _).comp (measurable_pi_apply k)
  have hind := indep_of_indep_of_le_right (indep_exterior M hM.2.2 l (wtIsOpen_nbhd w _).measurableSet
    (measurableSet_cube z i) hdist') hx'loc.comap_le
  have hgauss : ∫⁻ ω, ENNReal.ofReal (Real.exp (csg * windowShellSum M.gamma l w ω ^ 2))
      ∂completedLaw M ≤ 2 := by
    rw [wtChildren_lintegral_completedLaw M ((hx'm.pow_const 2).const_mul csg).exp.ennreal_ofReal]
    refine le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      ((Hg M w).2 l).1
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have key := condLExp_le_exp_far (μ := completedLaw M) hGV hUV hwcs
    (hx'm.mono (pi_le_completedSigma M) le_rfl)
    ((measurable_farShellSum M M.gamma l w).mono le_sup_left le_rfl) hind hcsg0.le hA.le hgauss
    ((wtChildren_measurable_flatObservable M Cδ e' 0 (by omega) (by linarith)).mono
      (pi_le_completedSigma M) le_rfl).aemeasurable hΞ
    (measurable_tree_phiWeight M w M.gamma csg _ _ p 0) hcond hsize fun ω ↦ by
      rw [← windowShellSum_eq_add M.gamma hwl hl0]
      exact ENNReal.ofReal_le_ofReal (exmax_phi_le hcsg0.le hCΦ0 _)
  filter_upwards [key] with ω hω
  refine hω.trans ?_
  have hH := exproj_shellPsi_nonneg M.gamma U l 0 ω
  have hexp : csg / 64 * farShellSum M.gamma l w ω ^ 2 ≤ c * exprojShellPsi M.gamma U l 0 ω ^ 2 := by
    have h1 := pow_le_pow_left₀ (farShellSum_nonneg M.gamma l w ω) (farShellSum_le M.gamma l hU hUb ω) 2
    have h2 : ((3 : ℝ) ^ (-((1 - M.gamma) * ((l : ℝ) - w.scale)))) ^ 2 ≤ c := by
      have e : (l : ℝ) - w.scale = g := by
        have : w.scale + g = l := by omega
        have : (w.scale : ℝ) + g = l := by exact_mod_cast this
        linarith
      have h3 : (g₁ : ℝ) ≤ g := by exact_mod_cast (by omega : g₁ ≤ g)
      have h4 : (0 : ℝ) ≤ g₁ := Nat.cast_nonneg _
      refine le_trans ?_ hg₁.le
      rw [e, ← Real.rpow_mul_natCast (by norm_num), one_div, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      nlinarith
    have h5 : csg / 64 ≤ 1 := by
      have := min_le_right csg₀ cG
      linarith
    rw [mul_pow] at h1
    calc csg / 64 * farShellSum M.gamma l w ω ^ 2 ≤ 1 * farShellSum M.gamma l w ω ^ 2 :=
          mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ ≤ _ := by
          rw [one_mul]
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  calc _ ≤ ENNReal.ofReal (Real.exp (c * exprojShellPsi M.gamma U l 0 ω ^ 2)) *
        (ENNReal.ofReal (C ^ p) * structureFn M e' p w.scale n (by omega) *
          ENNReal.ofReal (4 * (1 + CΦ ^ p))) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp)) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul (p := C ^ p * (4 * (1 + CΦ ^ p))) (by positivity),
          ENNReal.ofReal_mul (p := C ^ p) (by positivity)]
        ring

end ScalarMultifractal.One.Diff.Moments
