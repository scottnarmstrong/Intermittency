module

public import AnomalousScaling.LocalStability.Whitney.Packing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth partition on the graded patch

Each bump is a rescaling of one bump on the unit cube. Near a point of the
patch the normalizing sum has finitely many terms, indexed by cubes whose
twenty-sevenfold dilations contain that point.
-/

public section

namespace AnomalousScaling.LocalStability.Whitney

open Homogenization Metric MeasureTheory Set Filter Function
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

private def unitBump (d : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private def rescaledBump (Q : TriadicCube d) (x : Vec d) : ℝ :=
  unitBump d ((cubeScaleFactor Q)⁻¹ • (x - cubeCenter Q))

private theorem side_pos (Q : TriadicCube d) : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _

private theorem rescaledBump_contDiff (Q : TriadicCube d) : ContDiff ℝ ∞ (rescaledBump Q) := by
  apply (unitBump d).contDiff.comp
  change ContDiff ℝ ∞ ((cubeScaleFactor Q)⁻¹ • (fun x : Vec d => x - cubeCenter Q))
  exact contDiff_const.smul (contDiff_id.sub contDiff_const)

private theorem rescaledBump_one {Q : TriadicCube d} {x : Vec d} (hx : x ∈ cubeSet Q) :
    rescaledBump Q x = 1 := by
  apply (unitBump d).one_of_mem_closedBall
  have hx' := cubeSet_subset_closedBall Q hx
  rw [mem_closedBall, dist_eq_norm, cubeRadius] at hx'
  change dist ((cubeScaleFactor Q)⁻¹ • (x - cubeCenter Q)) 0 ≤ 1 / 2
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (side_pos Q).le)]
  exact (mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr (side_pos Q).le)).trans_eq (by field_simp [(side_pos Q).ne'])

private theorem tsupport_rescaledBump (Q : TriadicCube d) :
    tsupport (rescaledBump Q) ⊆ closedBall (cubeCenter Q) (3 / 4 * cubeScaleFactor Q) := by
  apply isClosed_closedBall.closure_subset_iff.mpr
  intro x hx
  have hx' : (cubeScaleFactor Q)⁻¹ • (x - cubeCenter Q) ∈ support (⇑(unitBump d)) := hx
  rw [(unitBump d).support_eq, mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (side_pos Q).le)] at hx'
  change dist x (cubeCenter Q) ≤ _
  rw [dist_eq_norm]
  exact ((inv_mul_lt_iff₀ (side_pos Q)).mp hx').le.trans_eq (by change cubeScaleFactor Q * (3 / 4) = _; ring)

private theorem rescaledBump_derivative (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : TriadicCube d) (x : Vec d),
      ‖fderiv ℝ (rescaledBump Q) x‖ ≤ B * (cubeScaleFactor Q)⁻¹ := by
  have hC : HasCompactSupport (⇑(unitBump d)) := by
    rw [HasCompactSupport, (unitBump d).tsupport_eq]
    exact isCompact_closedBall _ _
  have hSmooth : ContDiff ℝ ∞ (⇑(unitBump d)) := (unitBump d).contDiff
  obtain ⟨B, hB⟩ := (hC.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hSmooth.continuous_fderiv (by simp))
  refine ⟨max 0 B, le_max_left _ _, fun Q x => ?_⟩
  let s := (cubeScaleFactor Q)⁻¹
  let M := (s • ContinuousLinearMap.id ℝ (Vec d))
  have hM : HasFDerivAt (fun y : Vec d => s • (y - cubeCenter Q)) M x := by
    change HasFDerivAt (s • (fun y : Vec d => y - cubeCenter Q)) M x
    exact ((hasFDerivAt_id x).sub_const (cubeCenter Q)).const_smul s
  have h := (hSmooth.differentiable (by simp) _).hasFDerivAt.comp x hM
  change ‖fderiv ℝ ((⇑(unitBump d)) ∘ (fun y : Vec d => s • (y - cubeCenter Q))) x‖ ≤ _
  rw [h.fderiv]
  have hMn : ‖M‖ ≤ s := by
    rw [show ‖M‖ = ‖s‖ * ‖ContinuousLinearMap.id ℝ (Vec d)‖ by exact norm_smul _ _,
      Real.norm_of_nonneg (inv_nonneg.mpr (side_pos Q).le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (side_pos Q).le) ContinuousLinearMap.norm_id_le
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul ((hB _).trans (le_max_right _ _)) hMn (norm_nonneg _) (le_max_left _ _))

private theorem support_index_near [NeZero d] {W : Set (Vec d)} {L : ℤ} {x : Vec d}
    (hx : x ∈ patch W L) {y : Vec d} (hy : y ∈ ball x (patchRadius W L x / 100))
    {Q : TriadicCube d} (hQ : Q ∈ whitneyCubes W L) (hb : y ∈ tsupport (rescaledBump Q)) :
    x ∈ dilatedCube 27 Q := by
  have hs := side_pos Q
  have hbc := tsupport_rescaledBump Q hb
  have h5 : y ∈ dilatedCube 5 Q := by
    change dist y (cubeCenter Q) < _
    rw [mem_closedBall] at hbc
    rw [cubeRadius]
    linarith only [hbc, hs]
  have hu := ((whitney_partition_b hQ).1 y h5).2
  change patchRadius W L y < 13 * cubeScaleFactor Q at hu
  have hr := (abs_le.mp (abs_patchRadius_sub_le W L x y)).2
  have hd := dist_triangle x y (cubeCenter Q)
  rw [dist_comm x y] at hr hd
  rw [mem_ball] at hy
  rw [mem_closedBall] at hbc
  change dist x (cubeCenter Q) < _
  rw [cubeRadius]
  have hpos : 0 < patchRadius W L x := hx
  linarith only [hd, hy, hbc, hu, hr, hpos, hs]

private theorem quotient_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f S : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hS : DifferentiableAt ℝ S x)
    (hx : 1 ≤ S x) (hf0 : 0 ≤ f x) (hf1 : f x ≤ 1) :
    ‖fderiv ℝ (fun y => f y / S y) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ S x‖ := by
  have hpos : 0 < S x := zero_lt_one.trans_le hx
  have hI := (hasFDerivAt_inv hpos.ne').comp x hS.hasFDerivAt
  have hi : HasFDerivAt (fun y => (S y)⁻¹) (-(S x ^ 2)⁻¹ • fderiv ℝ S x) x := by
    have he : ContinuousLinearMap.toSpanSingleton ℝ (-(S x ^ 2)⁻¹) ∘SL fderiv ℝ S x =
        -(S x ^ 2)⁻¹ • fderiv ℝ S x := by
      ext v
      change fderiv ℝ S x v * (-(S x ^ 2)⁻¹) = -(S x ^ 2)⁻¹ * fderiv ℝ S x v
      exact mul_comm _ _
    rw [he] at hI
    exact hI
  have hj := (hf.hasFDerivAt.mul hi)
  have he : fderiv ℝ (fun y => f y / S y) x =
      f x • (-(S x ^ 2)⁻¹ • fderiv ℝ S x) + (S x)⁻¹ • fderiv ℝ f x := by
    rw [show (fun y => f y / S y) = f * (fun y => (S y)⁻¹) by funext y; exact div_eq_mul_inv _ _]
    exact hj.fderiv
  have hS1 : (S x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hS2 : (S x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) |>.trans_eq (add_comm _ _)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg hf0, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (S x ^ 2)⁻¹)]
    exact (mul_le_of_le_one_left (by positivity) hf1).trans
      (mul_le_of_le_one_left (norm_nonneg _) hS2)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (S x)⁻¹)]
    exact mul_le_of_le_one_left (norm_nonneg _) hS1

private theorem gradient_norm_le_fderiv (f : Vec d → ℝ) (x : Vec d)
    (hf : DifferentiableAt ℝ f x) :
    ‖gradient (f ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Vec d)) (WithLp.toLp 2 x)‖ ≤
      ‖fderiv ℝ f x‖ := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
  have he : ‖e‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    exact fun i => PiLp.norm_apply_le v i
  have hh := hf.hasFDerivAt.comp (WithLp.toLp 2 x) e.hasFDerivAt
  change ‖gradient (f ∘ e) (WithLp.toLp 2 x)‖ ≤ _
  rw [gradient, LinearIsometryEquiv.norm_map, hh.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) he)

/-- AZ Lemma l.loc.partition (f). The derivative bound uses the Euclidean gradient. -/
theorem whitney_partition_f (d : ℕ) [NeZero d] :
    ∃ C : ℝ, ∀ (W : Set (Vec d)) (L : ℤ),
      ∃ χ : {Q // Q ∈ whitneyCubes W L} → Vec d → ℝ,
        (∀ Q, ContDiff ℝ ∞ (χ Q) ∧ HasCompactSupport (χ Q) ∧
          tsupport (χ Q) ⊆ dilatedCube 3 Q.1 ∧
          ∀ x, 0 ≤ χ Q x ∧ χ Q x ≤ 1 ∧
            ‖gradient (χ Q ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Vec d))
              (WithLp.toLp 2 x)‖ ≤ C * (3 : ℝ) ^ (-Q.1.scale)) ∧
        ∀ x, HasSum (fun Q => χ Q x) ((patch W L).indicator (fun _ => 1) x) := by
  classical
  obtain ⟨B, hB, hder⟩ := rescaledBump_derivative d
  obtain ⟨K, hK⟩ := whitney_partition_c d
  refine ⟨B + K * (27 * B), fun W L => ?_⟩
  let I := {Q // Q ∈ whitneyCubes W L}
  let b : I → Vec d → ℝ := fun Q => rescaledBump Q.1
  let S : Vec d → ℝ := fun x => ∑' Q : I, b Q x
  let χ : I → Vec d → ℝ := fun Q x => b Q x / S x
  have hb (Q : I) (x : Vec d) : 0 ≤ b Q x ∧ b Q x ≤ 1 :=
    ⟨(unitBump d).nonneg, (unitBump d).le_one⟩
  have hts (Q : I) : tsupport (b Q) ⊆ dilatedCube 2 Q.1 :=
    (tsupport_rescaledBump Q.1).trans (closedBall_subset_ball (by rw [cubeRadius]; linarith [side_pos Q.1]))
  have htp (Q : I) : tsupport (χ Q) ⊆ tsupport (b Q) := by
    apply closure_mono
    intro x hx
    by_contra hn
    have hz : b Q x = 0 := notMem_support.mp hn
    exact hx (show χ Q x = 0 by simp [χ, hz])
  have hlocal (x : Vec d) (hx : x ∈ patch W L) :
      ∃ F : Finset I, (∀ Q : I, Q ∈ F ↔ x ∈ dilatedCube 27 Q.1) ∧ F.card ≤ K ∧
        S =ᶠ[𝓝 x] fun y => ∑ Q ∈ F, b Q y := by
    let T := {Q ∈ whitneyCubes W L | x ∈ dilatedCube 27 Q}
    have hTc : T.encard ≤ K := (hK W L).2 x
    have hTf := finite_of_encard_le_coe hTc
    let F : Finset I := hTf.toFinset.preimage Subtype.val Subtype.val_injective.injOn
    have hF (Q : I) : Q ∈ F ↔ x ∈ dilatedCube 27 Q.1 := by
      simp only [F, Finset.mem_preimage, Finite.mem_toFinset, T, mem_ofPred_eq, Q.2, true_and]
    have hcard : F.card ≤ K := by
      rw [hTf.encard_eq_coe_toFinset_card] at hTc
      have hle : F.card ≤ hTf.toFinset.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun Q hQ => Finset.mem_preimage.mp hQ) Subtype.val_injective.injOn
      exact hle.trans (by exact_mod_cast hTc)
    refine ⟨F, hF, hcard, ?_⟩
    have hr : 0 < patchRadius W L x := hx
    filter_upwards [ball_mem_nhds x (show 0 < patchRadius W L x / 100 by positivity)] with y hy
    apply tsum_eq_sum
    intro Q hQ
    apply notMem_support.mp
    intro hn
    exact hQ ((hF Q).mpr (support_index_near hx hy Q.2 (subset_tsupport _ hn)))
  have S_bounds (x : Vec d) (hx : x ∈ patch W L) : 1 ≤ S x := by
    obtain ⟨Q, hQ, hxQ⟩ := exists_whitney_cube_mem hx
    let q : I := ⟨Q, hQ⟩
    obtain ⟨F, hF, _, hSF⟩ := hlocal x hx
    rw [hSF.eq_of_nhds]
    have hq : q ∈ F := (hF q).mpr
      (closedCube_subset_dilatedCube Q (by norm_num) (cubeSet_subset_closedBall Q hxQ))
    have hle : b q x ≤ ∑ R ∈ F, b R x := Finset.single_le_sum (fun R _ => (hb R x).1) hq
    simpa only [b, q, rescaledBump_one hxQ] using hle
  have S_smooth (x : Vec d) (hx : x ∈ patch W L) : ContDiffAt ℝ ∞ S x := by
    obtain ⟨F, _, _, hSF⟩ := hlocal x hx
    have hsum : ContDiff ℝ ∞ (fun y => ∑ Q ∈ F, b Q y) := by
      simpa only [Finset.sum_apply] using (ContDiff.sum (s := F) fun Q _ => rescaledBump_contDiff Q.1)
    exact hsum.contDiffAt.congr_of_eventuallyEq hSF
  have hzero (Q : I) {x : Vec d} (hx : x ∉ tsupport (χ Q)) : χ Q =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport (χ Q)).isOpen_compl.mem_nhds hx] with y hy
    exact notMem_support.mp (fun h => hy (subset_tsupport _ h))
  have hsm (Q : I) : ContDiff ℝ ∞ (χ Q) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ patch W L
    · exact (rescaledBump_contDiff Q.1).contDiffAt.div (S_smooth x hx) (by linarith [S_bounds x hx])
    · have hnot : x ∉ tsupport (χ Q) := fun h =>
        hx ((whitney_partition_b Q.2).2.2.2.2
          (dilatedCube_mono Q.1 (by norm_num) (hts Q (htp Q h))))
      exact contDiffAt_const.congr_of_eventuallyEq (hzero Q hnot)
  refine ⟨χ, ?_, ?_⟩
  · intro Q
    have hqc := (htp Q).trans (tsupport_rescaledBump Q.1)
    have hcompact : HasCompactSupport (χ Q) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hqc
    refine ⟨hsm Q, hcompact, (htp Q).trans ((hts Q).trans (dilatedCube_mono Q.1 (by norm_num))), ?_⟩
    intro x
    by_cases hxt : x ∈ tsupport (χ Q)
    · have hxQ := dilatedCube_mono Q.1 (by norm_num : (2 : ℝ) ≤ 27) (hts Q (htp Q hxt))
      have hx := (whitney_partition_b Q.2).2.2.2.2 hxQ
      have hS := S_bounds x hx
      have hSdiff := (S_smooth x hx).differentiableAt (by simp)
      have hbdiff := (rescaledBump_contDiff Q.1).differentiable (by simp) x
      obtain ⟨F, hF, hcard, hSF⟩ := hlocal x hx
      have hD : ‖fderiv ℝ S x‖ ≤ (K : ℝ) * (27 * B * (cubeScaleFactor Q.1)⁻¹) := by
        rw [hSF.fderiv_eq, fderiv_fun_sum (fun R _ =>
          (rescaledBump_contDiff R.1).differentiable (by simp) x)]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
          (g := fun _ => 27 * B * (cubeScaleFactor Q.1)⁻¹) fun R hR => ?_).trans ?_)
        · have hs := (hK W L).1 Q.1 Q.2 R.1 R.2 ⟨x, hxQ, (hF R).mp hR⟩
          have hscale : -R.1.scale ≤ -Q.1.scale + 3 := by
            rw [abs_le] at hs
            omega
          have hpow := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hscale
          rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hpow
          norm_num at hpow
          refine (hder R.1 x).trans ?_
          unfold cubeScaleFactor
          calc
            _ ≤ B * (((3 : ℝ) ^ Q.1.scale)⁻¹ * 27) := mul_le_mul_of_nonneg_left hpow hB
            _ = _ := by ring
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (mul_nonneg (by norm_num) hB) (inv_nonneg.mpr (side_pos Q.1).le))
      refine ⟨div_nonneg (hb Q x).1 (by linarith), (div_le_one (by linarith)).2 ((hb Q x).2.trans hS), ?_⟩
      have hquot := quotient_fderiv_bound hbdiff hSdiff hS (hb Q x).1 (hb Q x).2
      refine (gradient_norm_le_fderiv _ _ ((hsm Q).differentiable (by simp) x)).trans
        (hquot.trans ((add_le_add (hder Q.1 x) hD).trans_eq ?_))
      rw [zpow_neg]
      unfold cubeScaleFactor
      ring
    · have hh := gradient_norm_le_fderiv _ _ ((hsm Q).differentiable (by simp) x)
      rw [(hzero Q hxt).fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero] at hh
      have hχ : χ Q x = 0 := (hzero Q hxt).eq_of_nhds
      exact ⟨hχ.ge, hχ ▸ zero_le_one, hh.trans (by positivity)⟩
  · intro x
    by_cases hx : x ∈ patch W L
    · obtain ⟨F, hF, _, _⟩ := hlocal x hx
      have hsum : Summable (fun Q : I => χ Q x) := by
        apply summable_of_ne_finset_zero (s := F)
        intro Q hQ
        have hnb : x ∉ support (b Q) := fun h =>
          hQ ((hF Q).mpr (dilatedCube_mono Q.1 (by norm_num) (hts Q (subset_tsupport _ h))))
        simp only [χ, notMem_support.mp hnb, zero_div]
      have heq : (∑' Q : I, χ Q x) = 1 := by
        rw [show (∑' Q : I, χ Q x) = S x / S x from tsum_div_const,
          div_self (by linarith [S_bounds x hx])]
      rw [indicator_of_mem hx, ← heq]
      exact hsum.hasSum
    · rw [indicator_of_notMem hx]
      have hzeros : (fun Q : I => χ Q x) = 0 := by
        funext Q
        have hnb : x ∉ support (b Q) := fun h =>
          hx ((whitney_partition_b Q.2).2.2.2.2 (dilatedCube_mono Q.1
            (by norm_num) (hts Q (subset_tsupport _ h))))
        change χ Q x = 0
        simp only [χ, notMem_support.mp hnb, zero_div]
      rw [hzeros]
      exact hasSum_zero

end

end AnomalousScaling.LocalStability.Whitney
