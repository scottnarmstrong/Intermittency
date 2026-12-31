module

public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Frozen.QuenchedPathSelection
import LagrangianIntermittency.InviscidRes.Semigroup.Event
import ScalarMultifractal.Forced.Limit.Path
import ScalarMultifractal.Forced.Measure.Adjoint
import ScalarMultifractal.Forced.Measure.Cutoff
import ScalarMultifractal.Forced.Measure.Decay
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Resolvent.Bounds
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1

/-!
# No dissipation escapes to infinity

`sections/14-forced.tex:57`, Lemma 13.1(c). Let `θ^{ν_n} → θ` in `L²` for a bounded load `f`. For
every `ε > 0` one ball, which depends only on `f`, `λ`, `θ` and the sample, has for all large `n` at
least the dissipation `⟨f, θ⟩ - λ ‖θ‖² - ε`. The proof tests the dissipation with the resolvent `v`
of a cutoff `g` for the reversed stream: `v ≤ δ` outside a ball, uniformly in `ν`, because the
resolvent of the inviscid diffusion vanishes at infinity and a viscous resolvent satisfies the
maximum principle; and `v → 1` as `g ↑ 1`, because the diffusion is conservative.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Set MarkovProcess MarkovProcess.Semigroup
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces
  SpontaneousStochasticity.Interfaces.Energyform
open SpontaneousStochasticity.Energyform LagrangianIntermittency
open scoped BoundedContinuousFunction Topology

namespace ScalarMultifractal.Forced

section Products

variable {α : Type*} {m0 : MeasurableSpace α} {μ : Measure α}

/-- A bounded function times a product of two functions of `L²` is integrable, with the bound of
Cauchy–Schwarz. -/
private theorem integrable_mul_mul {m : α → ℝ} {c : ℝ} (hm : AEStronglyMeasurable m μ)
    (hc : ∀ᵐ x ∂μ, |m x| ≤ c)
    (a b : Lp ℝ 2 μ) :
    Integrable (fun x ↦ a x * (m x * b x)) μ ∧ |∫ x, a x * (m x * b x) ∂μ| ≤ c * (‖a‖ * ‖b‖) := by
  have hab : Integrable (fun x ↦ |a x| * |b x|) μ :=
    (Lp.memLp a).abs.integrable_mul (Lp.memLp b).abs
  have hle : ∀ᵐ x ∂μ, ‖a x * (m x * b x)‖ ≤ c * (|a x| * |b x|) := hc.mono fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |a x| * (|m x| * |b x|) = |m x| * (|a x| * |b x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
  refine ⟨(hab.const_mul c).mono'
    ((Lp.aestronglyMeasurable a).mul (hm.mul (Lp.aestronglyMeasurable b))) hle, ?_⟩
  rcases (ae μ).eq_or_neBot with h0 | h0
  · rw [ae_eq_bot] at h0
    subst h0
    simp [Lp.norm_def]
  obtain ⟨x, hx⟩ := hc.exists
  refine (Real.norm_eq_abs _).symm.trans_le
    ((norm_integral_le_of_norm_le (hab.const_mul c) hle).trans ?_)
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans hx)
  have h1 : ∫ x, |a x| * |b x| ∂μ = inner ℝ |a| |b| := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs a, Lp.coeFn_abs b] with x h2 h3
    rw [h2, h3]
    simp [mul_comm]
  rw [h1, ← norm_abs_eq_norm a, ← norm_abs_eq_norm b]
  exact real_inner_le_norm _ _

/-- Strong convergence of two factors in `L²` and bounded a.e. convergence of the third pass to the
limit. -/
private theorem tendsto_integral_mul_mul {a b : ℕ → Lp ℝ 2 μ} {a' b' : Lp ℝ 2 μ} {m : ℕ → α → ℝ}
    {m' : α → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b'))
    (hm : ∀ n, AEStronglyMeasurable (m n) μ)
    (hc : ∀ n, ∀ᵐ x ∂μ, |m n x| ≤ c) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ m n x) atTop (𝓝 (m' x))) :
    Tendsto (fun n ↦ ∫ x, a n x * (m n x * b n x) ∂μ) atTop (𝓝 (∫ x, a' x * (m' x * b' x) ∂μ)) := by
  have h3 : Tendsto (fun n ↦ ∫ x, a' x * (m n x * b' x) ∂μ) atTop
    (𝓝 (∫ x, a' x * (m' x * b' x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ c * (|a' x| * |b' x|))
      (fun n ↦ (integrable_mul_mul (hm n) (hc n) a' b').1.aestronglyMeasurable)
      (((Lp.memLp a').abs.integrable_mul (Lp.memLp b').abs).const_mul c)
        (fun n ↦ (hc n).mono fun x hx ↦ ?_)
      (hlim.mono fun x hx ↦ (hx.mul_const _).const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |a' x| * (|m n x| * |b' x|) = |m n x| * (|a' x| * |b' x|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
  have h1 : Tendsto (fun n ↦ c * (‖a n - a'‖ * ‖b n‖) + c * (‖a'‖ * ‖b n - b'‖)) atTop (𝓝 0) := by
    have h4 := ((tendsto_iff_norm_sub_tendsto_zero.1 ha).mul hb.norm).const_mul c
    have h5 := ((tendsto_iff_norm_sub_tendsto_zero.1 hb).const_mul ‖a'‖).const_mul c
    simpa using h4.add h5
  have h2 : Tendsto (fun n ↦ (∫ x, a n x * (m n x * b n x) ∂μ) - ∫ x, a' x *
    (m n x * b' x) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) h1
    have h4 := integrable_mul_mul (hm n) (hc n) (a n - a') (b n)
    have h5 := integrable_mul_mul (hm n) (hc n) a' (b n - b')
    have h6 : (∫ x, a n x * (m n x * b n x) ∂μ) - ∫ x, a' x * (m n x * b' x) ∂μ =
        (∫ x, (a n - a') x * (m n x * b n x) ∂μ) + ∫ x, a' x * (m n x * (b n - b') x) ∂μ := by
      rw [← integral_sub (integrable_mul_mul (hm n) (hc n) _ _).1
        (integrable_mul_mul (hm n) (hc n) _ _).1,
        ← integral_add h4.1 h5.1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (a n) a', Lp.coeFn_sub (b n) b'] with x h7 h8
      rw [h7, h8, Pi.sub_apply, Pi.sub_apply]
      ring
    rw [h6]
    exact (norm_add_le _ _).trans (add_le_add h4.2 h5.2)
  simpa using h2.add h3

end Products

variable {d : ℕ} {γ : ℝ}

/-- The viscous resolvents of a bounded continuous load have versions which converge locally
uniformly to the resolvent of the inviscid law. -/
private theorem exists_version (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    {L : Vec d → PathLaw d}
    (hsel : Markov.selectedCompactUniform hd hγ j L) (lam : PositiveShift) (g : Vec d →ᵇ ℝ)
    (g2 : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (hg : ⇑g =ᵐ[volume] ⇑g2) :
    ∃ w : {v : ℝ // 0 < v} → Vec d → ℝ, (∀ ν u, isWholeSpaceWeakResolvent hγ j ν lam g2 u →
      u.1 =ᵐ[volume] w ν) ∧
      TendstoLocallyUniformly w (energyform_pathLaplace L ⊤ lam g)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  obtain ⟨G, hG, hGL⟩ := exists_continuous_pathLaplace lam g
  refine ⟨fun ν x ↦ G (Viscous.livePathLawFor hd hγ j ν x), fun ν u hu ↦ ?_, ?_⟩
  · obtain ⟨V, hV⟩ := ((Invariance.dissInvarianceIiStmt_holds.2 d hd γ hγ).1 j ν).exists
    obtain ⟨K, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν).1
    rw [viscousResolvent_eq_resolvent hd lam.2 hu V hV]
    exact (resolvent_ae_eq_pathLaplace hK.1 V hV lam g g2 hg).trans (.of_eq (funext (hGL _)))
  · rw [show energyform_pathLaplace L ⊤ lam g = fun x ↦ G (L x) from funext (hGL L)]
    exact tendstoLocallyUniformly_of_selectedCompactUniform hd hγ hsel hG

/-- The dissipation density of a field of `L²` is integrable, with integral `ν ‖F‖²`. -/
theorem integral_dissipation (ν : ℝ)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Integrable (fun x ↦ ν * ‖F x‖ ^ 2) ∧ ∫ x, ν * ‖F x‖ ^ 2 = ν * ‖F‖ ^ 2 := by
  refine ⟨(Lp.memLp F).norm.integrable_sq.const_mul ν, ?_⟩
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- **No dissipation escapes to infinity**, at one regular sample `j` for which the viscous
diffusions of the reversed sample converge to a strong Markov law with a `C₀`-Feller semigroup. -/
theorem exists_ball_le_dissipation (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hsel : Markov.selectedCompactUniform hd hγ (Gauge.negateOmegaReg j) L)
    (hL : IsStrongMarkovPathFamily L K) (hK : K.IsFellerKernelSemigroup) {lam : ℝ} (hlam : 0 < lam)
    (f θ : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) {b : ℝ} (hf : ∀ᵐ x, |f x| ≤ b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℝ, ∀ (ν : ℕ → {v : ℝ // 0 < v}) (u : ℕ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      Tendsto (fun n ↦ (ν n).1) atTop (𝓝 0) →
        (∀ n, isWholeSpaceWeakResolvent hγ j (ν n) lam f (u n)) →
      Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ) →
      ∀ᶠ n in atTop, (∫ x, f x * θ x) - lam * ‖θ‖ ^ 2 - ε ≤
        ∫ x in Metric.ball 0 r, (ν n).1 * ‖(u n).2 x‖ ^ 2 := by
  have hres : volume.restrict (univ : Set (Vec d)) = volume := Measure.restrict_univ
  -- the cutoffs, as bounded continuous functions and in `L²`
  obtain ⟨χ, R, -, -, hχ, hχ1, -⟩ := exists_cutoff_sequence d
  have hχc n : Continuous (χ n) := (hχ n).1.continuous
  have hχs n : HasCompactSupport (χ n) :=
    (isCompact_closedBall (0 : Vec d) (R n)).of_isClosed_subset
    (isClosed_tsupport _) ((hχ n).2.1.trans Metric.ball_subset_closedBall)
  have hχa n x : ‖χ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ((hχ n).2.2 x).1]
    exact ((hχ n).2.2 x).2
  let g (n : ℕ) : Vec d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (χ n)
    (hχc n) 1 (hχa n)
  have hg n : ‖g n‖ ≤ 1 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one
    (hχa n)
  let g2 (n : ℕ) : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) :=
    MemLp.toLp (χ n) ((hχc n).memLp_of_hasCompactSupport (hχs n))
  have hg2 n : ⇑(g n) =ᵐ[volume] ⇑(g2 n) := by
    have h := (MemLp.coeFn_toLp ((hχc n).memLp_of_hasCompactSupport (p := 2)
      (μ := volume.restrict (univ : Set (Vec d))) (hχs n))).symm
    exact h.filter_mono (ae_mono hres.ge)
  let one : PositiveShift := ⟨1, one_pos⟩
  let Φ (n : ℕ) : Vec d → ℝ := energyform_pathLaplace L ⊤ one (g n)
  have hΦ1 x : Tendsto (fun n ↦ Φ n x) atTop (𝓝 1) := by
    simpa [one] using tendsto_pathLaplace_one hL.1 one g hg hχ1 x
  have hΦb n x : |Φ n x| ≤ 1 := by
    have h := norm_energyform_pathLaplace_le L ⊤ one (g n) x
    simp only [one, inv_one, one_mul] at h
    exact h.trans (hg n)
  have hΦm n : AEStronglyMeasurable (Φ n) (volume.restrict (univ : Set (Vec d))) :=
    (measurable_energyform_pathLaplace L hL.1 ⊤ one (g n)).aestronglyMeasurable
  have hχm n : AEStronglyMeasurable (fun x ↦ χ n x - Φ n x)
    (volume.restrict (univ : Set (Vec d))) :=
    (hχc n).aestronglyMeasurable.sub (hΦm n)
  have hχΦ n x : |χ n x - Φ n x| ≤ 2 := by
    have h4 := abs_le.1 (hΦb n x)
    have h5 := (hχ n).2.2 x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the value of the tested dissipation for `ν ↓ 0`, and its limit for `g ↑ 1`
  let a : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) := f - lam • θ
  let D : ℝ := (∫ x, f x * θ x) - lam * ‖θ‖ ^ 2
  let E (N : ℕ) : ℝ := (∫ x in univ, a x * (Φ N x * θ x)) - 1 / 2 * ∫ x in univ, θ x *
    ((χ N x - Φ N x) * θ x)
  have hE : Tendsto E atTop (𝓝 D) := by
    have h4 := tendsto_integral_mul_mul (tendsto_const_nhds (x := a))
      (tendsto_const_nhds (x := θ)) hΦm
      (fun n ↦ .of_forall (hΦb n)) (.of_forall hΦ1)
    have h5 := tendsto_integral_mul_mul (tendsto_const_nhds (x := θ))
      (tendsto_const_nhds (x := θ)) hχm
      (fun n ↦ .of_forall (hχΦ n)) (m' := fun _ ↦ 0) (.of_forall fun x ↦ by
        simpa using (tendsto_const_nhds.congr' ((hχ1 x).mono fun n hn ↦ hn.symm)).sub (hΦ1 x))
    have h6 (p q : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) : ∫ x in univ, p x * q x =
      inner ℝ p q := by
      rw [L2.inner_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [mul_comm]
    have h7 : D = (∫ x in univ, a x * (1 * θ x)) - 1 / 2 * ∫ x in univ, θ x * (0 * θ x) := by
      simp only [one_mul, zero_mul, mul_zero, integral_zero, sub_zero, h6]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← h6, setIntegral_univ]
    rw [h7]
    exact h4.sub (h5.const_mul _)
  let C : ℝ := (4 * lam)⁻¹ * ‖f‖ ^ 2
  have hC : 0 ≤ C := by positivity
  let δ : ℝ := ε / (3 * (C + 1))
  have hδ : 0 < δ := by positivity
  have hδC : δ * C ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N, hN⟩ := (hE.eventually (lt_mem_nhds (show D - ε / 3 < D by linarith))).exists
  -- a ball outside of which the cutoff vanishes and the inviscid resolvent is small
  have hg0 : Tendsto (g N) (cocompact (Vec d)) (𝓝 0) := (hχs N).is_zero_at_infty
  obtain ⟨ρ, hρ, hρΦ, hρχ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (∀ x : Vec d, ρ ≤ ‖x‖ → Φ N x < δ / 2) ∧
      ∀ x : Vec d, ρ ≤ ‖x‖ → χ N x = 0 := by
    have h4 := (tendsto_pathLaplace_cocompact hL hK one (g N) (hg N) hg0).eventually
      (gt_mem_nhds (half_pos hδ))
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h4
    obtain ⟨ρ, hρ⟩ := eventually_atTop.1 h4
    refine ⟨max ρ (max (R N) 1), by positivity, fun x hx ↦
      hρ ‖x‖ ((le_max_left _ _).trans hx) x rfl,
      fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h5 ↦ ?_⟩
    have h6 := mem_ball_zero_iff.1 ((hχ N).2.1 h5)
    exact absurd (((le_max_left _ _).trans (le_max_right _ _)).trans hx) (not_le.2 h6)
  refine ⟨ρ, fun ν u hν hu hθ ↦ ?_⟩
  obtain ⟨w, hw, hwΦ⟩ := exists_version hd hγ (Gauge.negateOmegaReg j) hsel one (g N) (g2 N) (hg2 N)
  choose v hv using fun n ↦
    (existsUnique_viscousResolvent hd hγ (Gauge.negateOmegaReg j) (ν n) one_pos (g2 N)).exists
  have hν' : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hν, .of_forall fun n ↦ (ν n).2⟩)
  have hvw n : (v n).1 =ᵐ[volume] w (ν n) := hw (ν n) (v n) (hv n)
  have hv1 n : ∀ᵐ x, |(v n).1 x| ≤ 1 := by
    have h4 := (viscousResolvent_bounds hd hγ _ (ν n) one_pos (g2 N) (v n) (hv n)).2.2 1
      ((hg2 N).mono fun x hx ↦ hx ▸ hχa N x)
    simpa only [inv_one, one_mul] using h4
  -- the resolvent of the cutoff is small outside the ball
  have hsmall : ∀ᶠ n in atTop, ∀ᵐ x : Vec d, ρ ≤ ‖x‖ → (v n).1 x ≤ δ := by
    have h4 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : Vec d) (ρ + 1))).1 hwΦ.tendstoLocallyUniformlyOn
    filter_upwards [hν'.eventually (Metric.tendstoUniformlyOn_iff.1 h4 (δ / 2) (half_pos hδ))] with
      n hn
    refine viscousResolvent_le_of_le_shell one_pos (hv n) hρ (lt_add_one ρ) hδ.le
      ((hg2 N).mono fun x hx h5 ↦ hx ▸ hρχ x h5) ((hvw n).mono fun x hx h5 h6 ↦ ?_)
    rw [hx]
    have h7 := abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt (hn x (mem_closedBall_zero_iff.2 h6)))
    linarith [h7.1, hρΦ x h5]
  -- the limit of the tested dissipation
  have hlim : Tendsto (fun n ↦ ∫ x, (v n).1 x * ((ν n).1 * ‖(u n).2 x‖ ^ 2)) atTop (𝓝 (E N)) := by
    have hvm n : AEStronglyMeasurable (v n).1 (volume.restrict (univ : Set (Vec d))) :=
      Lp.aestronglyMeasurable _
    have hvΦ : ∀ᵐ x ∂volume.restrict (univ : Set (Vec d)), Tendsto (fun n ↦ (v n).1 x) atTop
      (𝓝 (Φ N x)) := by
      refine Eventually.filter_mono (ae_mono hres.le) ?_
      filter_upwards [ae_all_iff.2 hvw] with x hx
      exact (((tendstoLocallyUniformlyOn_univ.2 hwΦ).tendsto_at (mem_univ x)).comp hν').congr
        fun n ↦ (hx n).symm
    have h4 := tendsto_integral_mul_mul (tendsto_const_nhds.sub (hθ.const_smul lam)) hθ hvm
      (fun n ↦ (hv1 n).filter_mono (ae_mono hres.le)) hvΦ (a' := a)
    have h5 := tendsto_integral_mul_mul hθ hθ (fun n ↦ (hχc N).aestronglyMeasurable.sub (hvm n))
      (c := 2)
      (fun n ↦ ((hv1 n).filter_mono (ae_mono hres.le)).mono fun x hx ↦ by
        have h6 := abs_le.1 hx
        have h7 := (hχ N).2.2 x
        exact abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith, by
          simp only [Pi.sub_apply]; linarith⟩)
      (hvΦ.mono fun x hx ↦ hx.const_sub (χ N x))
    refine (h4.sub (h5.const_mul (1 / 2))).congr fun n ↦ ?_
    rw [integral_mul_dissipation_eq (hu n) (hv n)
      ((viscousResolvent_bounds hd hγ j (ν n) hlam f (u n) (hu n)).2.2 b hf)
        (hv1 n), setIntegral_univ, setIntegral_univ]
    refine congrArg₂ (fun s t : ℝ ↦ s - 1 / 2 * t) (integral_congr_ae ?_) (integral_congr_ae ?_)
    · have h6 := Lp.coeFn_sub f (lam • (u n).1)
      have h7 := Lp.coeFn_smul lam (u n).1
      simp only [Measure.restrict_univ] at h6 h7
      filter_upwards [h6, h7] with x h8 h9
      rw [h8, Pi.sub_apply, h9, Pi.smul_apply, smul_eq_mul]
    · filter_upwards [hg2 N] with x h8
      rw [← h8, one_mul]
      simp only [Pi.sub_apply]
      change _ = (χ N x - _) * _
      ring
  filter_upwards [hsmall, hlim.eventually (lt_mem_nhds hN)] with n h4 h5
  obtain ⟨hGi, hG⟩ := integral_dissipation (ν n).1 (u n).2
  have h6 : ∫ x, (v n).1 x * ((ν n).1 * ‖(u n).2 x‖ ^ 2) ≤
      (∫ x in Metric.ball 0 ρ, (ν n).1 * ‖(u n).2 x‖ ^ 2) + δ * ∫ x, (ν n).1 * ‖(u n).2 x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul,
      ← integral_add (hGi.indicator measurableSet_ball) (hGi.const_mul δ)]
    refine integral_mono_ae (hGi.bdd_mul (c := 1) ?_ (hv1 n))
      ((hGi.indicator measurableSet_ball).add
      (hGi.const_mul δ)) ?_
    · exact (Lp.aestronglyMeasurable (v n).1).mono_measure hres.ge
    · filter_upwards [h4, hv1 n] with x h7 h8
      have h9 : 0 ≤ (ν n).1 * ‖(u n).2 x‖ ^ 2 := mul_nonneg (ν n).2.le (sq_nonneg _)
      by_cases hx : x ∈ Metric.ball (0 : Vec d) ρ
      · simp only [indicator_of_mem hx]
        nlinarith [mul_le_mul_of_nonneg_right (abs_le.1 h8).2 h9, mul_nonneg hδ.le h9]
      · simp only [indicator_of_notMem hx, zero_add]
        exact mul_le_mul_of_nonneg_right (h7 (not_lt.1 fun h ↦ hx (mem_ball_zero_iff.2 h))) h9
  have h7 : δ * ∫ x, (ν n).1 * ‖(u n).2 x‖ ^ 2 ≤ ε / 3 := by
    rw [hG]
    exact (mul_le_mul_of_nonneg_left
      (viscousResolvent_bounds hd hγ j (ν n) hlam f (u n) (hu n)).2.1 hδ.le).trans hδC
  change D - ε ≤ _
  linarith

/-- **No dissipation escapes to infinity** (Lemma 13.1(c)). Almost surely, for all `λ > 0`, bounded
loads `f ∈ L²` and `ε > 0` there is one ball such that along all viscosities `ν_n → 0` with
`θ^{ν_n} → θ` in `L²` the ball has for all large `n` at least the dissipation
`⟨f, θ⟩ - λ ‖θ‖² - ε`. -/
theorem ae_exists_ball_le_dissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧ ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ, ∀ lam : ℝ, 0 < lam →
      ∀ (f θ : Lp ℝ 2 (volume.restrict (univ : Set (Vec d)))) (b : ℝ), (∀ᵐ x, |f x| ≤ b) →
        ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, ∀ (ν : ℕ → {v : ℝ // 0 < v}) (u : ℕ → Lp ℝ 2 (volume.restrict (univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        Tendsto (fun n ↦ (ν n).1) atTop (𝓝 0) →
        (∀ n, isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ (ν n) lam f (u n)) →
        Tendsto (fun n ↦ (u n).1) atTop (𝓝 θ) →
        ∀ᶠ n in atTop, (∫ x, f x * θ x) - lam * ‖θ‖ ^ 2 - ε ≤
          ∫ x in Metric.ball 0 r, (ν n).1 * ‖(u n).2 x‖ ^ 2 := by
  obtain ⟨g0, hg0⟩ := quenchedPathSelection d hd cstar hcstar
  refine ⟨g0.1, g0.2.1, g0.2.2, fun γ hγ hle P hP ↦ ?_⟩
  obtain ⟨V, hV, A, hA, L, hsign, hmeas, hP1, -, hL⟩ := hg0 γ ⟨hγ.1, hle⟩ P hP
  filter_upwards [ae_iff.2 ((prob_compl_eq_zero_iff hmeas).2 hP1)] with ω hω
  refine ⟨hA hω, fun lam hlam f θ b hf ε hε ↦ ?_⟩
  have hω' := (hsign ω).2 hω
  obtain ⟨-, ⟨K, hs, hK⟩, hlp, -⟩ := hL ⟨_, hω'⟩
  exact exists_ball_le_dissipation hd hγ ⟨ω, hA hω⟩ (InviscidRes.lrsemi_selectedCompactUniform hd hγ
    (InviscidRes.lrsemi_isInviscidLaw_of_viscous hd hγ (V := V ⟨_, hA hω'⟩) (fun ν ↦ hV _ ν) hlp))
      hs hK hlam f θ hf hε

end ScalarMultifractal.Forced
