module

public import IntermittentField.Inviscid.Selection.Chain
import AnomalousScaling.Model.BlockLinear.Linearity
import IntermittentField.Inviscid.Derivative.Quotient

/-!
# (e.A.osc) at `m = 0` (07:106–111, Step 5)

The dyadic chaining: the increments of level `j` on `[b/2, b]` (`ivselA_chain`) control `u^t - u^{b/2}` for
every `t ∈ [b/2, b]` (continuity and lower semicontinuity of the `L^∞` norm), and the blocks `[2^{-i-1}ν, 2^{-i}ν]`
are chained to `ν`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 DivergenceFormProcess.Form
open scoped ENNReal

namespace IntermittentField

/-- The `L^∞` ball is closed in `L²` (a convergent sequence has an a.e. convergent subsequence). -/
theorem ivselA_isClosed_linf {α : Type*} [MeasurableSpace α] (μ : Measure α) (m : ℝ≥0∞) :
    IsClosed {z : Lp ℝ 2 μ | eLpNorm z ⊤ μ ≤ m} := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  obtain ⟨f, hf, hfz⟩ := mem_closure_iff_seq_limit.1 hz
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hfz).exists_seq_tendsto_ae'
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ Lp.aestronglyMeasurable _) z
    (Lp.aestronglyMeasurable _) hae).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hf _)

variable {d : ℕ}

private theorem ivselA_linf_add_le (x y : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    ivselA_linf (x + y) ≤ ivselA_linf x + ivselA_linf y := by
  unfold ivselA_linf
  rw [map_add, eLpNorm_congr_ae (Lp.coeFn_add _ _)]
  exact eLpNorm_add_le le_top

private theorem ivselA_linf_neg (x : ZeroTraceSobolev (cube (0 : Vec d) 0)) : ivselA_linf (-x) = ivselA_linf x := by
  unfold ivselA_linf
  rw [map_neg, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]

private theorem ivselA_linf_zero : ivselA_linf (0 : ZeroTraceSobolev (cube (0 : Vec d) 0)) = 0 := by
  unfold ivselA_linf
  rw [map_zero, eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]

private theorem ivselA_linf_tri (a b c : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    ivselA_linf (a - c) ≤ ivselA_linf (a - b) + ivselA_linf (b - c) := by
  rw [← sub_add_sub_cancel a b c]; exact ivselA_linf_add_le _ _

private theorem ivselA_tau_zero (b : ℝ) (j : ℕ) : ivselA_tau b j 0 = b / 2 := by simp [ivselA_tau]

private theorem ivselA_tau_double (b : ℝ) (J k : ℕ) : ivselA_tau b (J + 1) (2 * k) = ivselA_tau b J k := by
  unfold ivselA_tau
  push_cast
  rw [pow_succ]
  field_simp

/-- The chain: a point of the level-`J` grid is joined to `b/2` by at most one increment of each level `≤ J`. -/
private theorem ivselA_dyadic {w : ℝ → ZeroTraceSobolev (cube (0 : Vec d) 0)} {b : ℝ} {m : ℕ → ℝ≥0∞}
    (hm : ∀ j k, k < 2 ^ j → ivselA_linf (w (ivselA_tau b j (k + 1)) - w (ivselA_tau b j k)) ≤ m j) :
    ∀ J k, k ≤ 2 ^ J → ivselA_linf (w (ivselA_tau b J k) - w (b / 2)) ≤ ∑ j ∈ Finset.range (J + 1), m j := by
  intro J
  induction J with
  | zero =>
    intro k hk
    interval_cases k
    · rw [ivselA_tau_zero, sub_self, ivselA_linf_zero]; exact zero_le
    · have := hm 0 0 (by norm_num)
      rw [ivselA_tau_zero, zero_add] at this
      simpa using this
  | succ J ih =>
    intro k hk
    obtain ⟨k', rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [ivselA_tau_double]
      exact (ih k' (by rw [pow_succ] at hk; omega)).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _)))
    · have hk' : k' < 2 ^ J := by rw [pow_succ] at hk; omega
      have h1 := hm (J + 1) (2 * k') (by rw [pow_succ]; omega)
      have h2 := ih k' hk'.le
      rw [← ivselA_tau_double b J k'] at h2
      have h3 := ivselA_linf_tri (w (ivselA_tau b (J + 1) (2 * k' + 1))) (w (ivselA_tau b (J + 1) (2 * k')))
        (w (b / 2))
      rw [Finset.sum_range_succ]
      exact h3.trans ((add_le_add h1 h2).trans_eq (add_comm _ _))

/-- From the dyadic points to the whole block `[b/2, b]`, by continuity of `t ↦ u^t` in `L²` and the lower
semicontinuity of the `L^∞` norm. -/
private theorem ivselA_block {w : ℝ → ZeroTraceSobolev (cube (0 : Vec d) 0)} {b : ℝ} (hb : 0 < b) {m : ℕ → ℝ≥0∞}
    (hw : ∀ t ∈ Icc (b / 2) b, ContinuousAt w t)
    (hm : ∀ j k, k < 2 ^ j → ivselA_linf (w (ivselA_tau b j (k + 1)) - w (ivselA_tau b j k)) ≤ m j) :
    ∀ t ∈ Icc (b / 2) b, ivselA_linf (w t - w (b / 2)) ≤ ∑' j, m j := by
  intro t ht
  set μ := volume.restrict (cube (0 : Vec d) 0)
  have hΦ : ContinuousOn (fun s ↦ ZeroTraceSobolev.toL2 (w s - w (b / 2))) (Icc (b / 2) b) := fun s hs ↦
    ((ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) 0)).continuous.continuousAt.comp
      ((hw s hs).sub continuousAt_const)).continuousWithinAt
  have hclosed := hΦ.preimage_isClosed_of_isClosed isClosed_Icc (ivselA_isClosed_linf μ (∑' j, m j))
  set x : ℝ := 2 * t / b - 1 with hx
  have hx0 : 0 ≤ x := by rw [hx, sub_nonneg, le_div_iff₀ hb]; linarith [ht.1]
  have hx1 : x ≤ 1 := by rw [hx, sub_le_iff_le_add, div_le_iff₀ hb]; linarith [ht.2]
  set k : ℕ → ℕ := fun J ↦ ⌊x * 2 ^ J⌋₊ with hk
  have hkle : ∀ J, k J ≤ 2 ^ J := fun J ↦ by
    have : (k J : ℝ) ≤ 2 ^ J := (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) hx1)
    exact_mod_cast this
  refine (hclosed.mem_of_tendsto (b := atTop) (f := fun J ↦ ivselA_tau b J (k J)) ?_ (Eventually.of_forall fun J ↦ ⟨?_, ?_⟩)).2
  · have hf : Tendsto (fun J : ℕ ↦ (k J : ℝ) / 2 ^ J) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun J : ℕ ↦ x - (1 / 2 : ℝ) ^ J) (h := fun _ ↦ x)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_sub x)
        tendsto_const_nhds (fun J ↦ ?_) (fun J ↦ ?_)
      · have := Nat.lt_floor_add_one (x * 2 ^ J)
        rw [le_div_iff₀ (by positivity), sub_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        linarith
      · rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have h2 := (hf.const_add 1).const_mul (b / 2)
    have h3 : b / 2 * (1 + x) = t := by rw [hx]; field_simp; ring
    rw [h3] at h2
    exact h2
  · have h0 : (0 : ℝ) ≤ (k J : ℝ) / 2 ^ J := by positivity
    have h1 : (k J : ℝ) / 2 ^ J ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hkle J)
    unfold ivselA_tau
    exact ⟨by nlinarith, by nlinarith⟩
  · exact (ivselA_dyadic hm J (k J) (hkle J)).trans (ENNReal.sum_le_tsum _)

private theorem ivselA_linf_comm (a b : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    ivselA_linf (a - b) = ivselA_linf (b - a) := by rw [← neg_sub, ivselA_linf_neg]

/-- The chain over the blocks `[2^{-i-1}ν, 2^{-i}ν]`: `‖u^t - u^ν‖_∞ ≤ 2 ∑_i ∑_j m_{ij}` for every `t ∈ (0, ν]`. -/
private theorem ivselA_chain_det {w : ℝ → ZeroTraceSobolev (cube (0 : Vec d) 0)} {ν : ℝ} (hν : 0 < ν)
    {m : ℕ → ℕ → ℝ≥0∞} (hw : ∀ t, 0 < t → ContinuousAt w t)
    (hm : ∀ i j k, k < 2 ^ j → ivselA_linf (w (ivselA_tau (ν / 2 ^ i) j (k + 1)) - w (ivselA_tau (ν / 2 ^ i) j k)) ≤
      m i j) :
    ∀ t, 0 < t → t ≤ ν → ivselA_linf (w t - w ν) ≤ 2 * ∑' i, ∑' j, m i j := by
  set b : ℕ → ℝ := fun i ↦ ν / 2 ^ i with hb
  set σ : ℕ → ℝ≥0∞ := fun i ↦ ∑' j, m i j with hσ
  have hb0 : ∀ i, 0 < b i := fun i ↦ by positivity
  have hbs : ∀ i, b (i + 1) = b i / 2 := fun i ↦ by rw [hb]; simp only; rw [pow_succ]; field_simp
  have hblock : ∀ i, ∀ t ∈ Icc (b i / 2) (b i), ivselA_linf (w t - w (b i / 2)) ≤ σ i := fun i ↦
    ivselA_block (hb0 i) (fun t ht ↦ hw t (by linarith [ht.1, hb0 i])) (hm i)
  have hstep : ∀ i, ivselA_linf (w (b i) - w (b i / 2)) ≤ σ i := fun i ↦
    hblock i (b i) ⟨by linarith [hb0 i], le_rfl⟩
  have htele : ∀ i, ivselA_linf (w (b i) - w ν) ≤ ∑ i' ∈ Finset.range i, σ i' := by
    intro i
    induction i with
    | zero => simp [hb, ivselA_linf_zero]
    | succ i ih =>
      have h1 := ivselA_linf_tri (w (b (i + 1))) (w (b i)) (w ν)
      have h2 : ivselA_linf (w (b (i + 1)) - w (b i)) ≤ σ i := by
        rw [hbs, ivselA_linf_comm]; exact hstep i
      rw [Finset.sum_range_succ]
      exact h1.trans ((add_le_add h2 ih).trans_eq (add_comm _ _))
  intro t ht0 htν
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := ν / t) (y := (2 : ℝ)) ((one_le_div ht0).2 htν) (by norm_num)
  have htn : t ≤ b n := by
    rw [hb]; simp only
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ ht0] at hn1
    linarith
  have htn' : b n / 2 ≤ t := by
    rw [← hbs, hb]; simp only
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ ht0] at hn2
    nlinarith
  have h1 := hblock n t ⟨htn', htn⟩
  have h2 := hstep n
  have h3 := ivselA_linf_tri (w t) (w (b n / 2)) (w (b n))
  have h4 := ivselA_linf_tri (w t) (w (b n)) (w ν)
  have h5 := htele n
  have h6 : ∑ i' ∈ Finset.range (n + 1), σ i' ≤ ∑' i, σ i := ENNReal.sum_le_tsum _
  rw [ivselA_linf_comm (w (b n / 2)) (w (b n))] at h3
  rw [Finset.sum_range_succ] at h6
  calc ivselA_linf (w t - w ν) ≤ ivselA_linf (w t - w (b n)) + ivselA_linf (w (b n) - w ν) := h4
    _ ≤ (σ n + σ n) + ∑ i' ∈ Finset.range n, σ i' := add_le_add (h3.trans (add_le_add h1 h2)) h5
    _ = (σ n + ∑ i' ∈ Finset.range n, σ i') + σ n := by ring
    _ ≤ ((∑ i' ∈ Finset.range n, σ i') + σ n) + ((∑ i' ∈ Finset.range n, σ i') + σ n) :=
        add_le_add (add_comm _ _).le le_add_self
    _ = 2 * ((∑ i' ∈ Finset.range n, σ i') + σ n) := (two_mul _).symm
    _ ≤ 2 * ∑' i, σ i := by gcongr

/-- `u^t_0[c e] - ℓ_{ce} = c (u^t_0[e] - ℓ_e)`. -/
private theorem ivselA_w_smul [NeZero d] (c : ℝ) (e : Vec d) (ω : ℤ → ShellField d) (t : ℝ) :
    ivderiv_w (c • e) ω t = c • ivderiv_w e ω t := by
  unfold ivderiv_w
  split_ifs with h
  · have hU := cube_isDomain (0 : Vec d) 0
    have ha := coeffField_isUniformlyElliptic h 0 ω hU.2.1
    have h1 := AnomalousScaling.Model.solutionZeroTrace_smul_add hU ha c e 0 0 0
    have h2 := AnomalousScaling.Model.solutionZeroTrace_smul_add hU ha 1 0 0 0 0
    simp only [one_smul, smul_zero, add_zero] at h1 h2
    have h0 : solutionZeroTrace (cube 0 0) hU (coeffField t 0 ω) ha 0 0 = 0 := by
      simpa using h2
    simpa [h0] using h1
  · simp

private theorem ivselA_linf_smul (c : ℝ) (x : ZeroTraceSobolev (cube (0 : Vec d) 0)) :
    ivselA_linf (c • x) = ENNReal.ofReal |c| * ivselA_linf x := by
  unfold ivselA_linf
  rw [map_smul, eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]

/-- The supremum over `t, t' ≤ ν` of the `L^∞` increments of `u^t_0[e]`. -/
private noncomputable def ivselA_sup [NeZero d] (e : Vec d) (ν : ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν ∧ t'.1 ≤ ν),
    ivselA_linf (ivderiv_w e ω t.1 - ivderiv_w e ω t'.1)

private theorem ivselA_sup_smul [NeZero d] {r : ℝ} (hr : 0 ≤ r) (e : Vec d) (ν : ℝ) (ω : ℤ → ShellField d) :
    ivselA_sup (r • e) ν ω = ENNReal.ofReal r * ivselA_sup e ν ω := by
  unfold ivselA_sup
  simp only [ivselA_w_smul, ← smul_sub, ivselA_linf_smul, abs_of_nonneg hr, ENNReal.mul_iSup]

private theorem ivselA_sup_le_sqrt [NeZero d] (e : Vec d) (ν : ℝ) (ω : ℤ → ShellField d) :
    ivselA_sup e ν ω ≤ ENNReal.ofReal (Real.sqrt d * vecNorm e) :=
  iSup_le fun t ↦ iSup_le fun t' ↦ iSup_le fun _ ↦ ivselA_linf_le_sqrt e ω t'.2 t.2

private theorem ivselA_sup_le_det [NeZero d] (e : Vec d) {ν : ℝ} (hν : 0 < ν) (ω : ℤ → ShellField d)
    {m : ℕ → ℕ → ℝ≥0∞}
    (hm : ∀ i j k, k < 2 ^ j → ivselA_linf (ivderiv_w e ω (ivselA_tau (ν / 2 ^ i) j (k + 1)) -
      ivderiv_w e ω (ivselA_tau (ν / 2 ^ i) j k)) ≤ m i j) :
    ivselA_sup e ν ω ≤ 4 * ∑' i, ∑' j, m i j := by
  have h := ivselA_chain_det (w := ivderiv_w e ω) hν (fun t ht ↦ ivderiv_continuousAt_w e ω ht) hm
  refine iSup_le fun t ↦ iSup_le fun t' ↦ iSup_le fun ht ↦ ?_
  have h1 := h t.1 t.2 ht.1
  have h2 := h t'.1 t'.2 ht.2
  rw [ivselA_linf_comm] at h2
  calc _ ≤ ivselA_linf (ivderiv_w e ω t.1 - ivderiv_w e ω ν) + ivselA_linf (ivderiv_w e ω ν - ivderiv_w e ω t'.1) :=
        ivselA_linf_tri _ _ _
    _ ≤ 2 * ∑' i, ∑' j, m i j + 2 * ∑' i, ∑' j, m i j := add_le_add h1 h2
    _ = _ := by ring

private theorem ivselA_geom_id {η κ q C₀ ν s₀ : ℝ} (hη : η = ν / s₀) (hν : 0 < ν) (hs : 0 < s₀) (i j : ℕ) :
    C₀ * (ν / 2 ^ i / s₀) ^ κ * (2 : ℝ) ^ (-(q * j)) =
      C₀ * η ^ κ * ((2 : ℝ) ^ (-κ)) ^ i * ((2 : ℝ) ^ (-q)) ^ j := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have e1 : ν / 2 ^ i / s₀ = η * ((2 : ℝ) ^ i)⁻¹ := by rw [hη]; field_simp
  rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul h2.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-κ)), ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-q)), ← Real.rpow_mul h2.le, ← Real.rpow_neg (by positivity)]
  have : (2 : ℝ) ^ (-(q * j)) = 2 ^ (-q * j) := by rw [neg_mul]
  rw [this, show (-κ * i) = -((i : ℝ) * κ) by ring]
  ring

private theorem ivselA_rpow_le_max {x a : ℝ} (hx : 0 ≤ x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : x ^ a ≤ max x 1 := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h ha0).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le h ha1).trans_eq (Real.rpow_one x) |>.trans (le_max_left _ _)

/-- (e.A.osc) at `m = 0` (07:110–111): `(E sup_{t,t' ≤ ν} ‖u^t - u^{t'}‖_{L^∞(□_0)}^p)^{1/p} ≤ C |ξ| η^{κ'/p}`,
`η = ν/σ̄_0(0)`, with `C` independent of `p`. -/
theorem ivselA_osc (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ κ' C : ℝ, (0 < κ' ∧ κ' < 1) ∧ 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℝ, Tendsto (fun ν : {v : ℝ // 0 < v} ↦ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 s₀) →
      let u : {v : ℝ // 0 < v} → Vec d → (ℤ → ShellField d) → Vec d → ℝ := fun ν ξ ω ↦
        TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0
      ∀ (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ → ∀ p : ℝ, 1 ≤ p →
        (∫⁻ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
          eLpNorm (fun x ↦ u t ξ ω x - u t' ξ ω x) ⊤ (volume.restrict (cube 0 0))) ^ p
            ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * vecNorm ξ * (ν.1 / s₀) ^ (κ' / p)) := by
  obtain ⟨γA, hγA, hch⟩ := ivselA_chain d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle ↦ ?_⟩
  obtain ⟨κ, q, C₀, hκ, hq, hC₀, hch'⟩ := hch γ hγ hle
  have h2 : (0 : ℝ) < 2 := by norm_num
  set g : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-κ)) with hg
  set h : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-q)) with hh
  have hg1 : g < 1 := by
    rw [hg, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hh1 : h < 1 := by
    rw [hh, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  set K : ℝ≥0∞ := (∑' i : ℕ, g ^ i) * ∑' j : ℕ, h ^ j with hK
  have hKt : K ≠ ⊤ := by
    rw [hK, ENNReal.tsum_geometric, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hg1).ne') (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hh1).ne')
  set Kr : ℝ := K.toReal with hKr
  have hKr0 : 0 ≤ Kr := ENNReal.toReal_nonneg
  set κ' : ℝ := min κ (1 / 2) with hκ'
  set Cf : ℝ := max (Real.sqrt d) 1 * max (4 * C₀ * Kr) 1 with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨κ', Cf, ⟨lt_min hκ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, hCf0,
    fun M hM hrot s₀ hs₀ ↦ ?_⟩
  intro u ξ ν hνs p hp
  set μ := M.P.toMeasure with hμ
  have hν0 : 0 < ν.1 := ν.2
  have hs₀0 : 0 < s₀ := hν0.trans_le hνs
  set η : ℝ := ν.1 / s₀ with hη
  have hη0 : 0 < η := div_pos hν0 hs₀0
  have hη1 : η ≤ 1 := (div_le_one hs₀0).2 hνs
  set r : ℝ := vecNorm ξ with hr
  have hr0 : 0 ≤ r := vecNorm_nonneg ξ
  obtain ⟨e, he, hξe⟩ : ∃ e : Vec d, vecNorm e ≤ 1 ∧ ξ = r • e := by
    by_cases h0 : r = 0
    · have h1 : vecNormSq ξ = 0 := by rw [← vecNorm_sq_eq_vecNormSq, ← hr, h0]; norm_num
      refine ⟨0, ?_, by rw [h0, zero_smul]; exact vecNormSq_eq_zero h1⟩
      have : vecNorm (0 : Vec d) ^ 2 = 0 := by rw [vecNorm_sq_eq_vecNormSq]; simp [vecNormSq, vecDot]
      nlinarith [vecNorm_nonneg (0 : Vec d)]
    · refine ⟨r⁻¹ • ξ, ?_, by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
      have : vecNorm (r⁻¹ • ξ) ^ 2 = 1 := by
        rw [vecNorm_sq_eq_vecNormSq, vecNormSq_smul, ← vecNorm_sq_eq_vecNormSq, ← hr]; field_simp
      nlinarith [vecNorm_nonneg (r⁻¹ • ξ)]
  have hS : ∀ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
      eLpNorm (fun x ↦ u t ξ ω x - u t' ξ ω x) ⊤ (volume.restrict (cube 0 0))) =
      ENNReal.ofReal r * ivselA_sup e ν.1 ω := fun ω ↦ by
    rw [← ivselA_sup_smul hr0, ← hξe]
    unfold ivselA_sup
    exact iSup_congr fun t ↦ iSup_congr fun t' ↦ iSup_congr fun _ ↦ ivselA_eLpNorm_diff ξ ω t t'
  simp only [hS]
  -- the first moment of the supremum
  have hE : ∫⁻ ω, ivselA_sup e ν.1 ω ∂μ ≤ ENNReal.ofReal (4 * C₀ * Kr * η ^ κ) := by
    choose G hGm hGae hGint using fun i j : ℕ ↦ hch' M hM hrot s₀ hs₀ (ν.1 / 2 ^ i) (by positivity)
      ((div_le_self hν0.le (one_le_pow₀ (by norm_num))).trans hνs) e he j
    have hae : ∀ᵐ ω ∂μ, ∀ i j k, k < 2 ^ j → ivselA_linf (ivderiv_w e ω (ivselA_tau (ν.1 / 2 ^ i) j (k + 1)) -
        ivderiv_w e ω (ivselA_tau (ν.1 / 2 ^ i) j k)) ≤ G i j ω :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hGae i j
    have hA : (0 : ℝ) ≤ C₀ * η ^ κ := by positivity
    calc ∫⁻ ω, ivselA_sup e ν.1 ω ∂μ ≤ ∫⁻ ω, 4 * ∑' i, ∑' j, G i j ω ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          exact ivselA_sup_le_det e hν0 ω (m := fun i j ↦ G i j ω) hω
      _ = 4 * ∑' i, ∑' j, ∫⁻ ω, G i j ω ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_tsum (fun i ↦ (Measurable.tsum (hGm i)).aemeasurable)]
          congr 1
          refine tsum_congr fun i ↦ ?_
          exact lintegral_tsum (fun j ↦ (hGm i j).aemeasurable)
      _ ≤ 4 * ∑' i, ∑' j, ENNReal.ofReal (C₀ * η ^ κ) * g ^ i * h ^ j := by
          gcongr with i j
          refine (hGint i j).trans (le_of_eq ?_)
          rw [ivselA_geom_id hη hν0 hs₀0 i j, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
      _ = 4 * (ENNReal.ofReal (C₀ * η ^ κ) * K) := by
          congr 1
          have h1 : ∀ i : ℕ, ∑' j : ℕ, ENNReal.ofReal (C₀ * η ^ κ) * g ^ i * h ^ j =
              ENNReal.ofReal (C₀ * η ^ κ) * g ^ i * ∑' j : ℕ, h ^ j := fun i ↦ ENNReal.tsum_mul_left
          simp_rw [h1]
          rw [ENNReal.tsum_mul_right]
          simp_rw [ENNReal.tsum_mul_left]
          rw [hK]
          ring
      _ = ENNReal.ofReal (4 * C₀ * Kr * η ^ κ) := by
          rw [show 4 * C₀ * Kr * η ^ κ = 4 * (C₀ * η ^ κ * Kr) by ring, ENNReal.ofReal_mul (p := 4) (by norm_num),
            ENNReal.ofReal_mul (p := C₀ * η ^ κ) hA, hKr, ENNReal.ofReal_toReal hKt]
          simp
  have hp0 : 0 ≤ p - 1 := by linarith
  have hpos : 0 < p := by linarith
  set D : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt d) with hD
  have hSle : ∀ ω, ivselA_sup e ν.1 ω ≤ D := fun ω ↦
    (ivselA_sup_le_sqrt e ν.1 ω).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.sqrt_nonneg _) he))
  have hmom : ∫⁻ ω, ivselA_sup e ν.1 ω ^ p ∂μ ≤ D ^ (p - 1) * ∫⁻ ω, ivselA_sup e ν.1 ω ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun ω ↦ ?_
    have : ivselA_sup e ν.1 ω ^ p = ivselA_sup e ν.1 ω ^ (p - 1) * ivselA_sup e ν.1 ω := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ hp0 zero_le_one, ENNReal.rpow_one]
    rw [this]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hSle ω) hp0) _
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hc4 : 0 ≤ 4 * C₀ * Kr := by positivity
  have hreal : ((Real.sqrt d) ^ (p - 1) * (4 * C₀ * Kr * η ^ κ)) ^ (1 / p) ≤ Cf * η ^ (κ' / p) := by
    have h1 : η ^ κ ≤ η ^ κ' := Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (min_le_left _ _)
    calc ((Real.sqrt d) ^ (p - 1) * (4 * C₀ * Kr * η ^ κ)) ^ (1 / p)
        ≤ ((Real.sqrt d) ^ (p - 1) * (4 * C₀ * Kr * η ^ κ')) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
      _ = ((Real.sqrt d) ^ ((p - 1) / p) * (4 * C₀ * Kr) ^ (1 / p)) * η ^ (κ' / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc4 (by positivity),
            ← Real.rpow_mul hsd0, ← Real.rpow_mul hη0.le, mul_one_div, mul_one_div]
          ring
      _ ≤ Cf * η ^ (κ' / p) := by
          rw [hCf]
          gcongr
          · exact ivselA_rpow_le_max hsd0 (div_nonneg hp0 hpos.le) ((div_le_one hpos).2 (by linarith))
          · exact ivselA_rpow_le_max hc4 (by positivity) ((div_le_one hpos).2 hp)
  have hbound : (∫⁻ ω, ivselA_sup e ν.1 ω ^ p ∂μ) ^ (1 / p) ≤ ENNReal.ofReal (Cf * η ^ (κ' / p)) := by
    calc (∫⁻ ω, ivselA_sup e ν.1 ω ^ p ∂μ) ^ (1 / p)
        ≤ (D ^ (p - 1) * ENNReal.ofReal (4 * C₀ * Kr * η ^ κ)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (hmom.trans (mul_le_mul_right hE _)) (by positivity)
      _ = ENNReal.ofReal (((Real.sqrt d) ^ (p - 1) * (4 * C₀ * Kr * η ^ κ)) ^ (1 / p)) := by
          rw [hD, ENNReal.ofReal_rpow_of_nonneg hsd0 hp0, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  calc (∫⁻ ω, (ENNReal.ofReal r * ivselA_sup e ν.1 ω) ^ p ∂μ) ^ (1 / p)
      = ENNReal.ofReal r * (∫⁻ ω, ivselA_sup e ν.1 ω ^ p ∂μ) ^ (1 / p) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpos.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne',
          ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal (Cf * η ^ (κ' / p)) := mul_le_mul_right hbound _
    _ = ENNReal.ofReal (Cf * r * η ^ (κ' / p)) := by
        rw [← ENNReal.ofReal_mul hr0]
        congr 1
        ring

end IntermittentField
