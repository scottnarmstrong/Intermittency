module

public import SpontaneousStochasticity.Cellprob.Factors
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import SpontaneousStochasticity.Interfaces.Energyform
import ScalarMultifractal.Forced.Defect.Current
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Domain.Close.DefectLimit
import SpontaneousStochasticity.Domain.FluxUniqueness

/-!
# The local dissipation of the viscous resolvents converges

`sections/14-forced.tex:47-55`, Lemma 13.1(b) for one regular sample. If `ν_n → 0`, `θ^{ν_n} → θ` in
`L²` and the cost factor of a cube stays bounded along the sequence, then `∫ χ ν_n |∇θ^{ν_n}|²`
converges for every test `χ` in the cube, and the limit does not depend on the sequence nor on the
bound. SS's theorem is for the discount `1`; the general `λ` is reduced to it by the load
`f - (λ - 1) θ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 TopologicalSpace Filter
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
  SpontaneousStochasticity.Cellprob
open SpontaneousStochasticity.Interfaces.Domain
open scoped ENNReal Distributions Topology

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `|∫ χ (|A|² - |B|²)| ≤ c ‖A - B‖ ‖A + B‖` in `L²`, if `|χ| ≤ c`. -/
theorem abs_integral_weighted_normSq_sub_le {χ : Vec d → ℝ} {c : ℝ} (hχ : Continuous χ)
    (hc : ∀ x, |χ x| ≤ c)
    (A B : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    |(∫ x, χ x * ‖A x‖ ^ 2) - ∫ x, χ x * ‖B x‖ ^ 2| ≤ c * (‖A - B‖ * ‖A + B‖) := by
  have hi (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) : Integrable fun x ↦
    χ x * ‖F x‖ ^ 2 :=
    (Lp.memLp F).norm.integrable_sq.bdd_mul hχ.aestronglyMeasurable (.of_forall hc)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  -- the function `χ (A - B)` of `L²`
  have hm : MemLp (fun x ↦ χ x • (A - B) x) 2 (volume : Measure (Vec d)) :=
    (Lp.memLp (A - B)).of_le_mul (c := c) (hχ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (.of_forall fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))
  have hn : ‖hm.toLp _‖ ≤ c * ‖A - B‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul (hm.coeFn_toLp.mono fun x hx ↦ by
    rw [hx, norm_smul]; exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _))
  have he : (∫ x, χ x * ‖A x‖ ^ 2) - ∫ x, χ x * ‖B x‖ ^ 2 = inner ℝ (hm.toLp _) (A + B) := by
    rw [← integral_sub (hi A) (hi B), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_sub A B, Lp.coeFn_add A B] with x h1 h2 h3
    rw [h1, h2, h3, real_inner_smul_left, Pi.sub_apply, Pi.add_apply, inner_sub_left,
      inner_add_right,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (A x)]
    ring
  rw [he, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- The limit of the local dissipation for the discount `1`. -/
private theorem exists_dissipation_limit_one [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (f θ : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (M : ℕ+)
    {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : tsupport χ ⊆ (triadicCube d M : Set (Vec d)))
    (hχc : HasCompactSupport χ) :
    ∃ I : ℝ,
      ∀ (ν : ℕ → {v : ℝ // 0 < v}) (u : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (K : ℝ≥0∞), K < ⊤ →
      Tendsto (fun n ↦ (ν n).1) atTop (𝓝 0) →
        (∀ n, isWholeSpaceWeakResolvent hγ j (ν n) 1 f (u n)) →
      Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ) →
      (∀ n, cellCostFactor hγ j (originCube d (M : ℤ)) (ν n) (γ / 4) ≤ K) →
      Tendsto (fun n ↦ ∫ x, χ x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) atTop (𝓝 I) := by
  classical
  let D := cubeDomain (originCube d (M : ℤ))
  let W : Opens (Vec d) := ⟨D, D.isOpen⟩
  have hWe : (triadicCube d M : Set (Vec d)) = (W : Set (Vec d)) :=
    Cellpair.triadicCube_eq_cellpair_openCubeSet d M
  rw [hWe] at hs
  obtain ⟨ζ, hζ⟩ := Domain.domain_exists_supported_cutoff W hχc hs
  let χ' : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨χ, hχ, hχc, Set.subset_univ _⟩
  let ζ' : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, Set.subset_univ _⟩
  -- the value of the flux pairing, which does not depend on the sequence
  let pair (a : ℂ) : Prop := hasDomainFluxPairing (3 * γ / 4) (anchoredStream hγ j) θ ζ'
    (fun x i ↦ Complex.ofReal (θ (WithLp.ofLp x) * fderiv ℝ χ' (WithLp.ofLp x) (basisVec i))) a
  let a₀ : ℂ := if h : ∃ a, pair a then h.choose else 0
  refine ⟨-(∫ x in ((⊤ : Opens (Vec d)) : Set (Vec d)), χ' x * θ x * (θ x - f x)) - a₀.re,
    fun ν u K hK hν hu hθ hc ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_gradient_negativeSobolev_le hd hγ (originCube d (M : ℤ)) (θ := 3 * γ / 4)
    (by linarith only [hγ.1]) (by linarith only [hγ.2]) hK
  choose w hw hwg using fun n ↦ exists_h1Function_viscousResolvent (hu n)
  choose J hJ hJd _ using fun n ↦ exists_current_viscousResolvent hd one_pos (hu n) W D.isDomain
  obtain ⟨a, ha, hlim⟩ := Domain.domain_viscous_defect_limit (G := ⊤) (W := W) hγ j (θ := 3 * γ / 4)
    (by linarith only [hγ.1]) (by linarith only [hγ.1]) D.isDomain le_top χ' ζ' ζ.tsupport_subset hζ
    (fun n ↦ (ν n).1) hν (fun n ↦ (ν n).2.le) f θ (fun n ↦ (u n).1) hθ w J
    (fun n ↦ Lp.ext ((w n).coeFn_toScalarL2.trans (.of_eq (hw n))))
    (fun n ↦ by simpa only [inv_one, one_mul] using viscousResolvent_norm_le hd one_pos (hu n))
    (fun n ↦ by
      rw [norm_gradToHilbertVectorL2_eq (hwg n)]
      linarith only [(viscousResolvent_bounds hd hγ j (ν n) one_pos f (u n) (hu n)).2.1,
        sq_nonneg ‖f‖])
    (fun n ↦ by rw [hwg n]; exact hJ n)
    (fun n ↦ (hJd n).mono fun x hx ↦ by rw [hx, one_mul]) (C * ‖f‖)
    (fun n i ↦ by rw [hwg n]; exact hC j (ν n) f (u n) (hu n) (hc n) i)
  have hex : ∃ a, pair a := ⟨a, ha⟩
  have ha₀ : a₀ = a := by
    dsimp only [a₀]
    rw [dite_eq_left hex]
    exact Domain.domain_flux_pairing_value_eq hex.choose_spec ha
  rw [ha₀]
  exact hlim.congr fun n ↦ integral_weighted_vecNormSq_grad_eq (hwg n) χ (ν n).1

/-- **Lemma 13.1(b), one sample.** For a regular sample `j`, `λ > 0` and a test `χ` in the cube
`□_M` there is a number `I` such that `∫ χ ν_n |∇u_n|² → I` for all viscosities `ν_n → 0` with a
bounded cost factor on `□_M` whose resolvents `u_n` converge to `θ` in `L²`. -/
theorem exists_dissipation_limit [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ)
    {lam : ℝ} (hlam : 0 < lam) (f θ : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) (M : ℕ+)
    (χ : Vec d → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : tsupport χ ⊆ (triadicCube d M : Set (Vec d))) :
    ∃ I : ℝ,
      ∀ (ν : ℕ → {v : ℝ // 0 < v}) (u : ℕ → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (K : ℝ≥0∞), K < ⊤ →
      Tendsto (fun n ↦ (ν n).1) atTop (𝓝 0) →
      (∀ n, isWholeSpaceWeakResolvent hγ j (ν n) lam f (u n)) →
      Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ) →
      (∀ n, cellCostFactor hγ j (originCube d (M : ℤ)) (ν n) (γ / 4) ≤ K) →
      Tendsto (fun n ↦ ∫ x, χ x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) atTop (𝓝 I) := by
  have hχc : HasCompactSupport χ := hasCompactSupport_of_tsupport_subset_triadicCube hs
  obtain ⟨I, hI⟩ := exists_dissipation_limit_one hd hγ j (f - (lam - 1) • θ) θ M hχ hs hχc
  refine ⟨I, fun ν u K hK hν hu hθ hc ↦ ?_⟩
  choose v hv _ using fun n ↦ existsUnique_viscousResolvent hd hγ j (ν n) one_pos
    (f - (lam - 1) • θ)
  have hsh n := viscousResolvent_shift hd hγ j (ν n) f θ (u n) (v n) (hu n) (hv n)
  have h0 : Tendsto (fun n ↦ ‖(u n).1 - θ‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hθ
  have h1 : Tendsto (fun n ↦ (u n).1 - (v n).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hsh n).1) (by simpa only [mul_zero] using h0.const_mul |lam - 1|)
  have hvθ : Tendsto (fun n ↦ (v n).1) atTop (𝓝 θ) := by
    simpa only [sub_sub_cancel, sub_zero] using hθ.sub h1
  have hlim := hI ν v K hK hν hv hvθ hc
  obtain ⟨c, hcb⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hcb' : ∀ x, |χ x| ≤ c := hcb
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hcb' 0)
  -- the bounds of the two energies
  let E : ℝ := Real.sqrt ((4 * lam)⁻¹ * ‖f‖ ^ 2) + Real.sqrt ((4 * 1)⁻¹ * ‖f - (lam - 1) • θ‖ ^ 2)
  have hdiff n : |(∫ x, χ x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) - ∫ x, χ x *
    ((ν n).1 * ‖(v n).2 x‖ ^ 2)| ≤
      c * E * (|lam - 1| * ‖(u n).1 - θ‖) := by
    have hν0 := (ν n).2
    set r := Real.sqrt (ν n).1 with hr
    have hr2 : r ^ 2 = (ν n).1 := Real.sq_sqrt hν0.le
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hF (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
        ∫ x, χ x * ((ν n).1 * ‖F x‖ ^ 2) = (ν n).1 * ∫ x, χ x * ‖F x‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ mul_left_comm _ _ _)
    have h2 : r * ‖(u n).2 - (v n).2‖ ≤ |lam - 1| * ‖(u n).1 - θ‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, hr2, mul_pow, sq_abs]
      exact (hsh n).2
    have h3 : r * ‖(u n).2 + (v n).2‖ ≤ E := by
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr0).trans ?_
      rw [mul_add]
      refine add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
      · rw [mul_pow, hr2]
        exact (viscousResolvent_bounds hd hγ j (ν n) hlam f (u n) (hu n)).2.1
      · rw [mul_pow, hr2]
        exact (viscousResolvent_bounds hd hγ j (ν n) one_pos _ (v n) (hv n)).2.1
    rw [hF, hF, ← mul_sub, abs_mul, abs_of_pos hν0]
    calc (ν n).1 * |(∫ x, χ x * ‖(u n).2 x‖ ^ 2) - ∫ x, χ x * ‖(v n).2 x‖ ^ 2|
        ≤ r ^ 2 * (c * (‖(u n).2 - (v n).2‖ * ‖(u n).2 + (v n).2‖)) := by
          rw [hr2]
          exact mul_le_mul_of_nonneg_left (abs_integral_weighted_normSq_sub_le hχ.continuous
            hcb' _ _) hν0.le
      _ = c * ((r * ‖(u n).2 + (v n).2‖) * (r * ‖(u n).2 - (v n).2‖)) := by ring
      _ ≤ c * (E * (|lam - 1| * ‖(u n).1 - θ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (by positivity) (by positivity)) hc0
      _ = _ := by ring
  have h4 := squeeze_zero_norm (fun n ↦ (Real.norm_eq_abs _).trans_le (hdiff n))
    (by simpa only [mul_zero] using (h0.const_mul |lam - 1|).const_mul (c * E))
  simpa only [sub_add_cancel, zero_add] using h4.add hlim

end ScalarMultifractal.Forced
