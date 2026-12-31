module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2Reg
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.TwoLevel.Descent.Harmonic
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous

/-!
# The response to a bounded divergence-form forcing

Step D3 of the block shells, (e.bsD.resp). A function `ψ ∈ H¹₀(□₀)` with `-Δψ = ∇·g` and `|g| ≤ G`
has oscillation at most `C G`, excess at most `C G` on every cube `□_{-j}`, and affine slope at most
`C (1 + j) G` on `□_{-j}`. The excess is iterated by harmonic replacement, so that no singular
integral is needed.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
  (isDivFormWeakSolutionOn_restrict)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
  (toEuc exists_harmonicRepresentative_full)
open Algsuperdiff.Section4.Provider.Schauder
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- A continuous function is square integrable on a cube. -/
theorem memLp_two_cube [NeZero d] {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopologyEither (Vec d) E] {f : Vec d → E} (hf : Continuous f) (n : ℤ) :
    MemLp f 2 (volume.restrict (cube (0 : Vec d) n)) := by
  have hU := isBox_cube (0 : Vec d) n
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) n)) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  obtain ⟨K, hK⟩ := hU.isBounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable K
    (ae_restrict_of_forall_mem hU.measurableSet fun y hy ↦ hK y (subset_closure hy))

/-- The energy and Poincaré inequalities for a bounded forcing. -/
theorem dirichlet_value_le [NeZero d] {n : ℤ} {g : Vec d → Vec d} {σ G : ℝ} (hσ : 0 < σ)
    (hG : 0 ≤ G) (hg : MemVectorL2 (cube (0 : Vec d) n) g)
    (hb : ∀ x ∈ cube (0 : Vec d) n, vecNorm (g x) ≤ G) (w : H10Function (cube (0 : Vec d) n))
    (hw : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) n)
      w.toH1Function g) :
    (3 : ℝ) ^ (-n) * normalizedL2On (cube (0 : Vec d) n) w.toH1Function.toFun ≤
      schauderDirichletPoincareConst d * d * (σ⁻¹ * G) := by
  have hU := isBox_cube (0 : Vec d) n
  have hsq : normalizedL2On (cube (0 : Vec d) n) (fun x ↦ vecNorm (g x)) ≤ G := by
    have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) n)) :=
      isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
    have hm : MemLp (fun x ↦ vecNorm (g x)) 2 (volume.restrict (cube (0 : Vec d) n)) :=
      (memHilbertVectorL2_hilbertifyVecField hg).norm
    refine normalizedL2On_le_of_sq_le hG ?_
    rw [volumeAverage, inv_mul_le_iff₀ hU.volume_toReal_pos]
    refine (setIntegral_mono_on hm.integrable_sq (integrable_const (G ^ 2)) hU.measurableSet
      fun x hx ↦ pow_le_pow_left₀ (vecNorm_nonneg _) (hb x hx) 2).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  exact (cube_dirichlet_value_bound w).trans (mul_le_mul_of_nonneg_left
    ((dirichlet_grad_bound hσ hg w hw).trans (mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hσ.le)))
    (mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg _)))

/-- Harmonic replacement on a cube, with the bound of the difference. -/
private theorem exists_replacement [NeZero d] {n : ℤ} {g : Vec d → Vec d} {G : ℝ} (hG : 0 ≤ G)
    (hg : MemVectorL2 (cube (0 : Vec d) n) g) (hb : ∀ x, vecNorm (g x) ≤ G)
    (u : H1Function (cube (0 : Vec d) n))
    (hu : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) n) u g) :
    ∃ v : Vec d → ℝ,
      InnerProductSpace.HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube (0 : Vec d) n) ∧
      MemLp (fun x ↦ u.toFun x - v x) 2 (volume.restrict (cube (0 : Vec d) n)) ∧
      (3 : ℝ) ^ (-n) * normalizedL2On (cube (0 : Vec d) n) (fun x ↦ u.toFun x - v x) ≤
        schauderDirichletPoincareConst d * d * G := by
  have hU := (compare_cube_domain (0 : Vec d) n).1.isOpen
  obtain ⟨H, hH, ⟨w, hw⟩, -⟩ := harmonic_replacement u
  have hneg : IsWeaklyHarmonicOn (cube (0 : Vec d) n) (-H) := by
    intro φ
    have h := hH φ
    simpa only [H1Function.neg_grad, Pi.neg_apply, vecDot_neg_left, integral_neg, neg_eq_zero]
      using h
  have hsum : IsDivFormWeakSolutionOn (fun _ ↦ (1 : ℝ) • (1 : Mat d)) (cube (0 : Vec d) n)
      (u + -H) (g + 0) :=
    laplacian_add hg MemLp.zero (by simpa only [one_smul] using hu) (laplacian_of_harmonic 1 hneg)
  have hwu : w.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) n)] (u + -H).toFun := by
    filter_upwards [hw] with x hx
    rw [hx, H1Function.sub_toFun, H1Function.add_toFun, H1Function.neg_toFun]
    exact sub_eq_add_neg _ _
  have hgr := Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU hwu
  have hws : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) n)
      w.toH1Function g := by
    intro φ
    have h := hsum φ
    rw [one_smul, add_zero] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hgr] with x hx
    rw [hx]
  obtain ⟨v, hv, hva⟩ := exists_harmonicRepresentative_full hU hH
  have hae : w.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) n)]
      fun x ↦ u.toFun x - v x := by
    filter_upwards [hw, ae_restrict_of_ae hva, ae_restrict_mem hU.measurableSet] with x h1 h2 h3
    rw [h1, h2, Set.indicator_of_mem h3, H1Function.sub_toFun]
  refine ⟨v, hv, w.toH1Function.memL2.ae_eq hae, ?_⟩
  have hnorm : normalizedL2On (cube (0 : Vec d) n) (fun x ↦ u.toFun x - v x) =
      normalizedL2On (cube (0 : Vec d) n) w.toH1Function.toFun := by
    unfold normalizedL2On volumeAverage
    rw [integral_congr_ae (hae.symm.mono fun x hx ↦ congrArg (· ^ (2 : ℕ)) hx)]
  rw [hnorm]
  simpa only [inv_one, one_mul] using dirichlet_value_le one_pos hG hg (fun x _ ↦ hb x) w
    (by simpa only [one_smul] using hws)

/-- The oscillation, excess and slope bounds of (e.bsD.resp) for a forcing bounded by `G`.
The first bound is for the function itself, from the zero boundary values. -/
theorem exists_bounded_response (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → Vec d) (G : ℝ), 0 ≤ G →
      MemVectorL2 (cube (0 : Vec d) 0) g → (∀ x, vecNorm (g x) ≤ G) →
      ∀ ψ : H10Function (cube (0 : Vec d) 0),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) ψ.toH1Function g →
      normalizedL2On (cube (0 : Vec d) 0) ψ.toH1Function.toFun ≤ C * G ∧
      cubeOscillation (cube (0 : Vec d) 0) 0 ψ.toH1Function.toFun ≤ C * G ∧
      (∀ j : ℕ, affineExcessScaled (-(j : ℤ)) (cube (0 : Vec d) (-(j : ℤ)))
        ψ.toH1Function.toFun ≤ C * G) ∧
      ∀ (j : ℕ) (hψ : MemLp ψ.toH1Function.toFun 2
          (volume.restrict (cube (0 : Vec d) (-(j : ℤ))))),
        vecNorm (affineSlope (cube (0 : Vec d) (-(j : ℤ)))
          (isBox_cube (0 : Vec d) (-(j : ℤ))).affineDomain (hψ.toLp _)) ≤ C * (1 + j) * G := by
  obtain ⟨K, hK, k₀, hstep⟩ := exists_descent_excess_step d
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * K) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨Cc, hCc, hchain⟩ := exists_cube_chain_bound_real d
  set t := max (max 1 k₀) N with ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht0 : k₀ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hθ : K * (3 : ℝ) ^ (-(t : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos,
      one_mul, mul_comm]
    exact hN.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  set P := schauderDirichletPoincareConst d * d with hP
  have hP0 : 0 ≤ P := mul_nonneg (schauderDirichletPoincareConst_nonneg d) (Nat.cast_nonneg _)
  set T := K + (3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d) with hT
  have hT0 : 0 ≤ T := by positivity
  set W := (3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d) with hW
  have hW1 : 1 ≤ W := by
    have h1 : (1 : ℝ) ≤ 3 ^ t := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h1 (Real.one_le_sqrt.2 (one_le_pow₀ h1))
  set E := W * P + 2 * (T * P) with hE
  have hE0 : 0 ≤ E := by positivity
  have hPE : P ≤ E := by
    have h1 := le_mul_of_one_le_left hP0 hW1
    have h2 : 0 ≤ T * P := mul_nonneg hT0 hP0
    linarith only [h1, h2, hE]
  have hCc0 : 0 ≤ Cc := zero_le_one.trans hCc
  refine ⟨E + 14 * P + Cc * (P + P) + 1, by positivity, ?_⟩
  intro g G hG hg hb ψ hψ
  set u := ψ.toH1Function with hu
  set F := u.toFun with hF
  have hC1 : P * G ≤ (E + 14 * P + Cc * (P + P) + 1) * G :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hPE, hP0, mul_nonneg hCc0 hP0]) hG
  have hval : normalizedL2On (cube (0 : Vec d) 0) F ≤ P * G := by
    simpa only [neg_zero, zpow_zero, one_mul, inv_one] using dirichlet_value_le one_pos hG hg
      (fun x _ ↦ hb x) ψ (by simpa only [one_smul] using hψ)
  have hmem (n : ℤ) (hn : n ≤ 0) : MemLp F 2 (volume.restrict (cube (0 : Vec d) n)) :=
    u.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono _ hn) le_rfl)
  have hrep (n : ℤ) (hn : n ≤ 0) : ∃ v : Vec d → ℝ,
      InnerProductSpace.HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube (0 : Vec d) n) ∧
      MemLp (fun x ↦ F x - v x) 2 (volume.restrict (cube (0 : Vec d) n)) ∧
      (3 : ℝ) ^ (-n) * normalizedL2On (cube (0 : Vec d) n) (fun x ↦ F x - v x) ≤ P * G := by
    have hopen := (compare_cube_domain (0 : Vec d) n).1.isOpen
    have hsub := compare_cube_mono (0 : Vec d) hn
    exact exists_replacement hG (hg.mono_measure (Measure.restrict_mono hsub le_rfl)) hb
      (u.restrict hopen hsub) (isDivFormWeakSolutionOn_restrict hopen hsub hψ)
  have hU := isBox_cube (0 : Vec d) 0
  have hosc : cubeOscillation (cube (0 : Vec d) 0) 0 F ≤ P * G := by
    refine le_trans ?_ hval
    simp only [cubeOscillation, neg_zero, zpow_zero, one_mul]
    apply le_of_sq_le_sq _ (normalizedL2On_nonneg _ _)
    rw [normalizedL2On_sq, normalizedL2On_sq]
    have h := chain_sq_split hU.isBounded.measure_lt_top.ne hU.volume_toReal_pos u.memL2 0
    simp only [sub_zero] at h
    rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hexc0 : affineExcessScaled 0 (cube (0 : Vec d) 0) F ≤ P * G := by
    refine le_trans ?_ hval
    have h := affineExcessRaw_le_affineDistOn (W := cube (0 : Vec d) 0) (u := F) 0 0
    simp only [affineExcessScaled, neg_zero, zpow_zero, one_mul]
    refine h.trans_eq ?_
    simp [affineDistOn, affineEval, vecDot]
  have hexc (j : ℕ) : affineExcessScaled (-(j : ℤ)) (cube (0 : Vec d) (-(j : ℤ))) F ≤ E * G := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < t
      · have h := excess_le_of_subset_box hU (isBox_cube (0 : Vec d) (-(j : ℤ)))
          (compare_cube_mono _ (by omega)) u.memL2
        rw [chain_volume_cube, chain_volume_cube, zpow_zero, one_pow, zero_sub, neg_neg,
          zpow_neg, one_div, inv_pow, inv_inv, zpow_natCast] at h
        have h3 : (3 : ℝ) ^ j ≤ 3 ^ t := pow_le_pow_right₀ (by norm_num) hj.le
        have hfac : (3 : ℝ) ^ j * Real.sqrt (((3 : ℝ) ^ j) ^ d) ≤ W := by
          rw [hW]
          gcongr
        refine h.trans ((mul_le_mul hfac hexc0 (mul_nonneg (by positivity)
          (affineExcessRaw_nonneg _ _)) (zero_le_one.trans hW1)).trans ?_)
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hG
        have h2 : 0 ≤ T * P := mul_nonneg hT0 hP0
        linarith only [h2, hE]
      · push Not at hj
        obtain ⟨v, hv, hvm, hvb⟩ := hrep (-((j - t : ℕ) : ℤ)) (by omega)
        have h := hstep 0 (-((j - t : ℕ) : ℤ)) t ht0 F v hv (hmem _ (by omega)) hvm
        rw [show -((j - t : ℕ) : ℤ) - t = -(j : ℤ) by omega] at h
        have hi := ih (j - t) (by omega)
        have h0 : 0 ≤ affineExcessScaled (-((j - t : ℕ) : ℤ))
            (cube (0 : Vec d) (-((j - t : ℕ) : ℤ))) F :=
          mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
        have h1 := mul_le_mul hθ hi h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2 := mul_le_mul_of_nonneg_left hvb hT0
        have h3 : 0 ≤ W * P * G := by positivity
        have h4 : E * G = W * P * G + 2 * (T * (P * G)) := by rw [hE]; ring
        linarith only [h, h1, h2, h3, h4]
  refine ⟨hval.trans hC1, hosc.trans hC1, fun j ↦ (hexc j).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [hP0, mul_nonneg hCc0 hP0]) hG), ?_⟩
  intro j hψj
  have hs0 := AnomalousScaling.FirstOrder.osa_vecNorm_affineSlope_le (0 : Vec d) 0 u.memL2
  have hs0' : vecNorm (affineSlope (cube (0 : Vec d) 0) hU.affineDomain (u.memL2.toLp F)) ≤
      14 * (P * G) := hs0.trans (mul_le_mul_of_nonneg_left hosc (by norm_num))
  have hPG : 0 ≤ P * G := mul_nonneg hP0 hG
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hEG : 0 ≤ E * G := mul_nonneg hE0 hG
  have hCP : 0 ≤ Cc * (P * G) := mul_nonneg hCc0 hPG
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h : vecNorm (affineSlope (cube (0 : Vec d) (-((0 : ℕ) : ℤ)))
        (isBox_cube (0 : Vec d) (-((0 : ℕ) : ℤ))).affineDomain (hψj.toLp _)) ≤ 14 * (P * G) := by
      have hgen : ∀ (n : ℤ), n = 0 → ∀ hn : MemLp F 2 (volume.restrict (cube (0 : Vec d) n)),
          vecNorm (affineSlope (cube (0 : Vec d) n) (isBox_cube (0 : Vec d) n).affineDomain
            (hn.toLp F)) ≤ 14 * (P * G) := by
        rintro _ rfl hn
        exact hs0'
      exact hgen _ (by simp) hψj
    refine h.trans ?_
    simp only [Nat.cast_zero, add_zero, mul_one]
    linarith only [hEG, hCP, hG]
  · choose! v hv hvm hvb using hrep
    have h := hchain 0 (-(j : ℤ)) 0 (by omega) F u.memL2 v
      (fun l hl ↦ hv l (Finset.mem_Ioc.1 hl).2) (fun l hl ↦ hvm l (Finset.mem_Ioc.1 hl).2)
    have hs : ∑ l ∈ Finset.Ioc (-(j : ℤ)) 0, (3 : ℝ) ^ (-l) *
        normalizedL2On (cube (0 : Vec d) l) (fun x ↦ F x - v l x) ≤ j * (P * G) := by
      refine (Finset.sum_le_card_nsmul _ _ (P * G)
        fun l hl ↦ hvb l (Finset.mem_Ioc.1 hl).2).trans_eq ?_
      rw [Int.card_Ioc, nsmul_eq_mul, sub_neg_eq_add, zero_add, Int.toNat_natCast]
    have hpos : 0 ≤ ∑ l ∈ Finset.Icc (-(j : ℤ)) 0, affineExcessScaled l (cube (0 : Vec d) l) F :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
    have htri : ∀ a b : Vec d, vecNorm a ≤ vecNorm (a - b) + vecNorm b := fun a b ↦ by
      simpa only [sub_add_cancel] using vecNorm_triangle (a - b) b
    refine (htri _ (affineSlope (cube (0 : Vec d) 0) hU.affineDomain (u.memL2.toLp F))).trans ?_
    have h5 := h.trans (mul_le_mul_of_nonneg_left (add_le_add hexc0 hs) hCc0)
    have h6 := (le_add_of_nonneg_left hpos).trans h5
    refine (add_le_add h6 hs0').trans ?_
    have h7 : 0 ≤ j * (E * G) := mul_nonneg hj0 hEG
    have h8 : 0 ≤ j * (P * G) := mul_nonneg hj0 hPG
    have h9 : 0 ≤ j * (Cc * (P * G)) := mul_nonneg hj0 hCP
    have h10 : 0 ≤ j * G := mul_nonneg hj0 hG
    linarith only [h7, h8, h9, h10, hEG, hCP, hG]

end QuenchedIntermittency.ShellQuadrupole
