module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.lowerOscExponent
public import ScalarMultifractal.Frozen.Defs.upperOscExponent
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Common.Dimension.Hausdorff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import ScalarMultifractal.Frozen.levels_supergradient
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Levels.Sets.Orders
import ScalarMultifractal.Levels.Upper.Covering
import ScalarMultifractal.Points.Exponents

/-!
# The spectrum of the Hölder exponent (Theorem 3.10)

Source: `sections/02-results.tex:133-145`, proof `sections/08-points.tex:15-24`. The level sets of the
Hölder exponent are those of the local dimension of `μ_ξ`, by Theorem 3.9. The dimension of an exact level
set is given by Theorem 3.7, and that of the set `{dim_loc(μ_ξ, ·) ≤ t}` is bounded by Lemma 7.2. At an
endpoint of `[2q₀, 2q₁]` the infimum is approached along supergradients at interior orders; no bound for the
supergradients is needed, by concavity on a larger interval.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

open Points

noncomputable section

variable {T : ℝ → ℝ} {a₀ a₁ : ℝ}

/-- A number between the one-sided derivatives of a concave function is a supergradient. -/
private theorem le_add_mul_of_deriv (hT : ConcaveOn ℝ (Set.Icc a₀ a₁) T) {c t y : ℝ} (hc : c ∈ Set.Ioo a₀ a₁)
    (h₁ : derivWithin T (Set.Ioi c) c ≤ t) (h₂ : t ≤ derivWithin T (Set.Iio c) c) (hy : y ∈ Set.Icc a₀ a₁) :
    T y ≤ T c + t * (y - c) := by
  have := (Levels.Sets.supergradient_iff hT hc).2 ⟨h₁, h₂⟩ y hy
  linarith

/-- For `b ∈ [q₀, q₁]` and `ε > 0` there are an order `c ∈ (q₀, q₁)` and a supergradient `t` at `c` with
`b t - (c t - T(c)) ≤ T(b) + ε`. -/
private theorem exists_supergradient_near (hT : ConcaveOn ℝ (Set.Icc a₀ a₁) T) {q₀ q₁ b ε : ℝ} (h₀ : a₀ < q₀)
    (h₀₁ : q₀ < q₁) (h₁ : q₁ < a₁) (hb : b ∈ Set.Icc q₀ q₁) (hε : 0 < ε) :
    ∃ c ∈ Set.Ioo q₀ q₁, ∃ t : ℝ, derivWithin T (Set.Ioi c) c ≤ t ∧ t ≤ derivWithin T (Set.Iio c) c ∧
      b * t - (c * t - T c) ≤ T b + ε := by
  have hbi : b ∈ Set.Ioo a₀ a₁ := ⟨h₀.trans_le hb.1, hb.2.trans_lt h₁⟩
  have hcont : ContinuousAt T b := by
    have h := hT.continuousOn_interior
    rw [interior_Icc] at h
    exact h.continuousAt (isOpen_Ioo.mem_nhds hbi)
  -- `2 T(c) - T(2 c - b) → T(b)` as `c → b`
  have hlim : Tendsto (fun c ↦ 2 * T c - T (2 * c - b)) (𝓝 b) (𝓝 (T b)) := by
    have h2 : Tendsto (fun c : ℝ ↦ 2 * c - b) (𝓝 b) (𝓝 b) := by
      have : Continuous fun c : ℝ ↦ 2 * c - b := by fun_prop
      simpa [two_mul] using this.tendsto b
    have := (hcont.tendsto.const_mul 2).sub (hcont.tendsto.comp h2)
    rwa [two_mul, add_sub_cancel_right] at this
  have hmem : ∀ᶠ c in 𝓝 b, 2 * c - b ∈ Set.Icc a₀ a₁ := by
    have : Continuous fun c : ℝ ↦ 2 * c - b := by fun_prop
    exact this.continuousAt.eventually_mem (Icc_mem_nhds (by linarith [hbi.1]) (by linarith [hbi.2]))
  have hne : (𝓝[Set.Ioo q₀ q₁] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h₀₁.ne]
    exact hb
  obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := (((hlim.eventually_le_const (lt_add_of_pos_right (T b) hε)).and hmem).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ c in 𝓝[Set.Ioo q₀ q₁] b, c ∈ Set.Ioo q₀ q₁)).exists
  have hcI : c ∈ Set.Ioo a₀ a₁ := ⟨h₀.trans hc.1, hc.2.trans h₁⟩
  have hlr : derivWithin T (Set.Ioi c) c ≤ derivWithin T (Set.Iio c) c := by
    have := hT.neg.leftDeriv_le_rightDeriv_of_mem_interior (x := c) (by rwa [interior_Icc])
    rw [derivWithin.neg, derivWithin.neg] at this
    linarith
  refine ⟨c, hc, _, hlr, le_rfl, ?_⟩
  have := le_add_mul_of_deriv hT hcI hlr le_rfl hc₂
  linarith

/-- Theorem 3.10: the spectrum of the Hölder exponent. -/
theorem holder_spectrum (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ q0 q1 : ℝ, 1 / 2 < q0 → q0 < 1 → 1 < q1 →
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (2 * q0) (2 * q1), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        let T : ℝ → ℝ := fun b ↦ (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)
        let F : ℝ → ℝ := fun t ↦ ⨅ b : Set.Icc q0 q1, ((b : ℝ) * t - T b)
        let ζ : ℝ → ℝ := fun p ↦ p - ξe p
        let g : ℝ → ℝ := fun t ↦ 1 - γ / 2 + (t - d) / 2
        ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), (V = cube 0 0 ∨ V = cube 0 (-2)) →
          ∀ (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1),
          0 < slopeEnergyMeasure ξ (μ ω) V →
          let Hlevel : ℝ → Set (Vec d) := fun z ↦
            {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ V ∧ lowerOscExponent ξ hξ ω x hx = z}
          let Hexact : ℝ → Set (Vec d) := fun z ↦
            {x | ∃ hx : x ∈ cube (0 : Vec d) 0, x ∈ V ∧ lowerOscExponent ξ hξ ω x hx = z ∧
              upperOscExponent ξ hξ ω x hx = z}
          let Dspec : ℝ → EReal := fun z ↦ hausdorffDim (Hlevel z)
          (∀ b ∈ Set.Ioo q0 q1, ∀ t : ℝ, derivWithin T (Set.Ioi b) b ≤ t →
            t ≤ derivWithin T (Set.Iio b) b →
            Dspec (g t) = hausdorffDim (Hexact (g t)) ∧
            hausdorffDim (Hexact (g t)) = packingDim (Hexact (g t)) ∧
            packingDim (Hexact (g t)) = (F t : EReal) ∧
            F t = ⨅ p : Set.Icc (2 * q0) (2 * q1), ((d : ℝ) + p * g t - ζ p)) ∧
          ∀ p ∈ Set.Icc (2 * q0) (2 * q1),
            ((ζ p : ℝ) : EReal) = ⨅ z : ℝ, (((d : ℝ) + p * z : ℝ) : EReal) - Dspec z := by
  have : NeZero d := ⟨by omega⟩
  intro q0 q1 h0 h01 h1
  set r0 : ℝ := (q0 + 1 / 2) / 2 with hr0
  set r1 : ℝ := q1 + 1 / 2 with hr1
  have e0 : 2 * r0 / 2 = r0 := by ring
  have e1 : 2 * r1 / 2 = r1 := by ring
  obtain ⟨γ₁, hγ₁, H₁⟩ := levels_supergradient d hd cstar hcstar κ hκ r0 r1 (by linarith) (by linarith) (by linarith)
  obtain ⟨γ₂, hγ₂, H₂⟩ := covering_levels d hd cstar hcstar κ hκ (2 * r0) (2 * r1) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨γ₃, _, hγ₃, -, H₃⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (2 * r0) (2 * r1) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨γ₄, hγ₄, H₄⟩ := exists_ae_osc_exponents d hd cstar hcstar κ hκ
  refine ⟨min (min γ₁ γ₂) (min γ₃ γ₄), by positivity, fun γ hγ hle M hM hrot ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨ξe, hval, hF', H₁⟩ := H₁ γ hγ hle.1.1 M hM hrot
  obtain ⟨ξ₂, hval₂, H₂⟩ := H₂ γ hγ hle.1.2 M hM hrot
  obtain ⟨ξ₃, hval₃, -, -, hconv, -⟩ := H₃ γ hγ hle.2.1 M hM hrot
  have E₂ (b : ℝ) (hb : b ∈ Set.Icc r0 r1) : ξ₂ (2 * b) = ξe (2 * b) :=
    have hb' : 2 * b ∈ Set.Icc (2 * r0) (2 * r1) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    (hval _ hb').2 _ (hval₂ _ hb').1
  have hsub {b : ℝ} (hb : b ∈ Set.Icc q0 q1) : b ∈ Set.Icc r0 r1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  refine ⟨ξe, fun p hp ↦ hval p ⟨by linarith [hp.1], by linarith [hp.2]⟩, ?_⟩
  intro T F ζ g μ hμ
  have hT : ConcaveOn ℝ (Set.Icc r0 r1) T := by
    have h : ConvexOn ℝ (Set.Icc r0 r1) fun b ↦ ξe (2 * b) := by
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hm {x : ℝ} (hx : x ∈ Set.Icc r0 r1) : 2 * x ∈ Set.Icc (2 * r0) (2 * r1) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have E {x : ℝ} (hx : x ∈ Set.Icc r0 r1) : ξe (2 * x) = ξ₃ (2 * x) :=
        (hval₃ _ (hm hx)).2 _ (hval _ (hm hx)).1
      simp only [E hx, E hy, E (convex_Icc r0 r1 hx hy ha hb hab)]
      have := hconv.2 (hm hx) (hm hy) ha hb hab
      simp only [smul_eq_mul] at this ⊢
      rwa [show 2 * (a * x + b * y) = a * (2 * x) + b * (2 * y) by ring]
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have := h.2 hx hy ha hb hab
    simp only [smul_eq_mul, T] at this ⊢
    linear_combination this - d * hab
  -- the Legendre transform at a supergradient
  have hFb (b : ℝ) (hb : b ∈ Set.Ioo q0 q1) (t : ℝ) (h₁ : derivWithin T (Set.Ioi b) b ≤ t)
      (h₂ : t ≤ derivWithin T (Set.Iio b) b) : F t = b * t - T b := by
    have hb' := Set.Ioo_subset_Icc_self hb
    have hle (c : Set.Icc q0 q1) : b * t - T b ≤ c * t - T c := by
      have := le_add_mul_of_deriv hT ⟨by linarith [hb.1], by linarith [hb.2]⟩ h₁ h₂ (hsub c.2)
      linarith
    have : Nonempty (Set.Icc q0 q1) := ⟨⟨b, hb'⟩⟩
    exact le_antisymm (ciInf_le ⟨_, Set.forall_mem_range.2 hle⟩ (⟨b, hb'⟩ : Set.Icc q0 q1)) (le_ciInf hle)
  have hleg (b t : ℝ) : (d : ℝ) + 2 * b * g t - ζ (2 * b) = b * t - T b := by
    simp only [g, ζ, T]; ring
  have hFp (t : ℝ) : F t = ⨅ p : Set.Icc (2 * q0) (2 * q1), ((d : ℝ) + p * g t - ζ p) := by
    refine (Function.Surjective.iInf_congr (fun p : Set.Icc (2 * q0) (2 * q1) ↦ (⟨(p : ℝ) / 2,
      by linarith [p.2.1], by linarith [p.2.2]⟩ : Set.Icc q0 q1)) (fun b ↦ ⟨⟨2 * b, by linarith [b.2.1],
        by linarith [b.2.2]⟩, Subtype.ext (by simp)⟩) fun p ↦ ?_).symm
    have := hleg ((p : ℝ) / 2) t
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    exact this.symm
  filter_upwards [H₁ μ hμ, H₂ μ hμ, H₄ γ hγ hle.2.2 M hM hrot μ hμ] with ω ⟨hA, a₁⟩ ⟨hA₂, a₂, _⟩ a₄
  intro V hV ξ hξ hpos Hlevel Hexact Dspec
  have hVo : IsOpen V := by
    rcases hV with rfl | rfl <;> exact (cube_isDomain _ _).1
  have hVD : V ⊆ cube 0 0 := by
    rcases hV with rfl | rfl
    · exact subset_rfl
    · rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball]
      exact Metric.ball_subset_ball (by norm_num)
  have hg (t : ℝ) : g t = (1 - γ / 2 - (d : ℝ) / 2) + 1 / 2 * t := by simp only [g]; ring
  have hlow (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) (t : ℝ) : lowerOscExponent ξ hξ ω x hx = g t ↔
      lowerLocalDim (slopeEnergyMeasure ξ (μ ω)) x = t := by
    obtain ⟨_, h₁, h₂, -⟩ := a₄ ξ hξ x hx
    rw [h₁, h₂, hg]
    exact add_half_mul_eq_iff
  have hup (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) (t : ℝ) : upperOscExponent ξ hξ ω x hx = g t ↔
      upperLocalDim (slopeEnergyMeasure ξ (μ ω)) x = t := by
    obtain ⟨_, -, -, h₁, h₂⟩ := a₄ ξ hξ x hx
    rw [h₁, h₂, hg]
    exact add_half_mul_eq_iff
  have hex (t : ℝ) : Hexact (g t) = exactLevelSet (slopeEnergyMeasure ξ (μ ω)) t V hVo := by
    ext x
    constructor
    · rintro ⟨hx, hxV, h₁, h₂⟩
      exact ⟨hxV, (hlow x hx t).1 h₁, (hup x hx t).1 h₂⟩
    · rintro ⟨hxV, h₁, h₂⟩
      exact ⟨hVD hxV, hxV, (hlow x (hVD hxV) t).2 h₁, (hup x (hVD hxV) t).2 h₂⟩
  -- the covering bound for the level sets of the Hölder exponent
  have hcov (t b : ℝ) (hb : b ∈ Set.Icc q0 q1) : Dspec (g t) ≤ ((b * t - T b : ℝ) : EReal) := by
    have h := (a₂ (some ⟨ξ, hξ⟩) V hVo hVD t b (by rw [e0, e1]; exact hsub hb)).1
    simp only [E₂ b (hsub hb)] at h
    refine (hausdorffDim_mono ?_).trans h
    rintro x ⟨hx, hxV, hxt⟩
    exact ⟨hxV, ((hlow x hx t).1 hxt).le⟩
  have hdim (b : ℝ) (hb : b ∈ Set.Ioo q0 q1) (t : ℝ) (h₁ : derivWithin T (Set.Ioi b) b ≤ t)
      (h₂ : t ≤ derivWithin T (Set.Iio b) b) : hausdorffDim (Hexact (g t)) = (F t : EReal) ∧
        packingDim (Hexact (g t)) = (F t : EReal) ∧ Dspec (g t) = (F t : EReal) := by
    have hb' : b ∈ Set.Ioo r0 r1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨k₁, k₂⟩ := a₁ (some ⟨ξ, hξ⟩) V hVo hV hpos b hb' t h₁ h₂
    have e := (hF' b hb' t h₁ h₂).trans (hFb b hb t h₁ h₂).symm
    have k₁' : hausdorffDim (Hexact (g t)) = (F t : EReal) := by rw [hex, ← e]; exact k₁
    refine ⟨k₁', by rw [hex, ← e]; exact k₂, le_antisymm ?_ ?_⟩
    · rw [hFb b hb t h₁ h₂]
      exact hcov t b (Set.Ioo_subset_Icc_self hb)
    · rw [← k₁']
      exact hausdorffDim_mono fun x ⟨hx, hxV, hxt, _⟩ ↦ ⟨hx, hxV, hxt⟩
  refine ⟨fun b hb t h₁ h₂ ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨k₁, k₂, k₃⟩ := hdim b hb t h₁ h₂
    exact ⟨k₃.trans k₁.symm, k₁.trans k₂.symm, k₂, hFp t⟩
  · obtain ⟨b, rfl⟩ : ∃ b, p = 2 * b := ⟨p / 2, by ring⟩
    have hb : b ∈ Set.Icc q0 q1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hz (z : ℝ) : z = g (2 * (z - 1 + γ / 2) + d) := by simp only [g]; ring
    refine le_antisymm (le_iInf fun z ↦ ?_) (EReal.le_of_forall_lt_iff_le.1 fun x hx ↦ ?_)
    · rw [hz z]
      set t := 2 * (z - 1 + γ / 2) + d
      refine le_trans (le_of_eq ?_) (EReal.sub_le_sub le_rfl (hcov t b hb))
      rw [← EReal.coe_sub, ← hleg]
      congr 1
      ring
    · obtain ⟨c, hc, t, h₁, h₂, h⟩ := exists_supergradient_near hT (by linarith) (h01.trans h1) (by linarith) hb
        (sub_pos.2 (EReal.coe_lt_coe_iff.1 hx))
      refine (iInf_le _ (g t)).trans ?_
      rw [(hdim c hc t h₁ h₂).2.2, hFb c hc t h₁ h₂, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hleg b t]

end

end ScalarMultifractal.Provider
