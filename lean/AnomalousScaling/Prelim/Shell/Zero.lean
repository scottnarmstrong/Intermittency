module

public import AnomalousScaling.Prelim.Shell.ZeroCell
public import AnomalousScaling.Prelim.Shell.Increment
import AnomalousScaling.Prelim.Shell.Net
import AnomalousScaling.Prelim.Shell.Supremum
import AnomalousScaling.Prelim.Shell.Concentration
import AnomalousScaling.Prelim.Shell.Lattice
import AnomalousScaling.Prelim.Shell.Partition

/-!
# Concentration of the zero-shell Dirichlet gradient

Decompose the forcing with the lattice partition and sum the local
observables using the unconditional form of Lemma 5.9(b).
-/

public section

open Homogenization Book.Ch02 MeasureTheory ProbabilityTheory DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Real ContDiff Pointwise

namespace AnomalousScaling.Prelim.Shell

open AnomalousScaling.SubGaussian

private theorem psi2Norm_le_scaledGauge {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → E} {χ : Ω → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hχ : ∀ s, 0 ≤ χ s) (hψ : psi2Norm χ μ ≤ ENNReal.ofReal b)
    (hY : ∀ s, ‖Y s‖ ≤ a * χ s) :
    psi2Norm Y μ ≤ ENNReal.ofReal (a * b) := by
  refine (psi2Norm_mono_ae (Y := fun s ↦ a • χ s) (.of_forall fun s ↦ ?_)).trans ?_
  · simpa only [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg ha (hχ s))] using hY s
  · rw [psi2Norm_const_smul, abs_of_nonneg ha, ENNReal.ofReal_mul ha]
    exact mul_le_mul_right hψ _

private theorem shellZero_integrable_of_psi2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {Y : Ω → E}
    (hY : AEStronglyMeasurable Y μ) (hψ : psi2Norm Y μ < ⊤) : Integrable Y μ := by
  rw [← memLp_one_iff_integrable, memLp_iff,
    eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top hY, ENNReal.toReal_one]
  exact ((eLpNorm'_le_psi2Norm (μ := μ) (X := Y) (q := 1) le_rfl).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ))

private theorem shellCell_cutoffMemLp {d : ℕ} (j : ShellField d) (ξ : Vec d)
    {φ : Vec d → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) (U : Set (Vec d)) :
    MemHilbertVectorL2 U (fun x ↦ HilbertVec.ofVec (φ x • matVecMul (j x) ξ)) := by
  have hmat : Continuous (fun x : Vec d ↦ matVecMul (j x) ξ) := by
    refine continuous_pi fun i ↦ ?_
    unfold matVecMul
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp j.1.1.continuous)).mul continuous_const
  have hF := (HilbertVec.ofVecL d).continuous.comp (hc.smul hmat)
  have hc' : HasCompactSupport (fun x ↦ HilbertVec.ofVec (φ x • matVecMul (j x) ξ)) :=
    hs.mono' fun x hx ↦ subset_tsupport _ (fun hz ↦ hx (by
      change HilbertVec.ofVec (φ x • matVecMul (j x) ξ) = 0
      rw [hz, zero_smul]
      rfl))
  exact (hF.memLp_of_hasCompactSupport hc').restrict U

/-- Lemma 5.9(a) at shell zero, including the supremum. The gradient
is the continuous representative of the solution of Definition 3.2(a). -/
theorem exists_shellZero_gradient (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b ξ : Vec d) (S : ℝ), 0 < S → vecNorm ξ = 1 →
      let U := axisCube b S
      ∀ (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty)
        (aId : IsUniformlyElliptic U (fun _ ↦ 1))
        (f : (ℤ → ShellField d) → HilbertVectorL2 U),
      (∀ sample, f sample =ᵐ[volume.restrict U]
        fun x ↦ HilbertVec.ofVec (matVecMul (sample 0 x) ξ)) →
      ∃ G : (ℤ → ShellField d) → Vec d → Vec d,
        (∀ sample, ContinuousOn (G sample) U ∧ G sample =ᵐ[volume.restrict U]
          solutionGrad U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 (f sample))) ∧
        (∀ x ∈ U, Measurable (fun sample ↦ G sample x) ∧
          psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x)) M.P.toMeasure ≤ ENNReal.ofReal C ∧
          ∀ y ∈ U, let r := euclideanDist x y
            psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) M.P.toMeasure ≤
              ENNReal.ofReal (C * r * (1 + log⁺ r⁻¹))) ∧
        (∀ sample, BddAbove (Set.range fun x : U ↦ ‖HilbertVec.ofVec (G sample x.val)‖)) ∧
        Measurable (fun sample ↦ ⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) ∧
        psi2Norm (fun sample ↦ ⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) M.P.toMeasure ≤
          ENNReal.ofReal (C * √(1 + Real.log (1 + S))) := by
  classical
  obtain ⟨A, hA, hPartition⟩ := exists_shellPartition d
  obtain ⟨D, hD, hCell⟩ := exists_shellZero_cellGradient d
  obtain ⟨B, hB, hConc⟩ := exists_psi2Norm_latticeShellSum d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨Q, hQ, hLattice⟩ := exists_shellLatticeSum_bound d (2 * d) (by linarith)
  obtain ⟨P, hP, hFar⟩ := exists_shellLatticeSum_bound d (1 + d) (by linarith)
  let K := D * A * (2 * (4 : ℝ) ^ d)
  let J := B * K * √Q
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  let Bₙ := 2 * √(1 + (d : ℝ) * Real.log (d + 2) + d) * J
  let Bₛ := 2 * √(1 + (d : ℝ) * Real.log 3 + d) * (2 * (4 : ℝ) ^ d)
  let R := D * A * P
  let C := 2 * J + (Bₙ + R * Bₛ)
  have hBₙ : 0 ≤ Bₙ := by dsimp [Bₙ]; positivity
  have hBₛ : 0 ≤ Bₛ := by dsimp [Bₛ]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hCJ : 2 * J ≤ C := le_add_of_nonneg_right (add_nonneg hBₙ (mul_nonneg hR hBₛ))
  refine ⟨C, (by positivity : 0 < 2 * J).trans_le hCJ, ?_⟩
  intro M γ cstar hM b ξ S hS hξ U hU aId f hf
  obtain ⟨s, φ, hcard, hφ, hsum⟩ := hPartition b S hS
  let c (z : Fin d → ℤ) : Vec d := fun i ↦ (z i : ℝ)
  have hcompact (z : s) : HasCompactSupport (φ z) :=
    (cube_isDomain (c z) 1).2.1.isCompact_closure.of_isClosed_subset isClosed_closure
      ((hφ z z.property).2.1.trans subset_closure)
  let F (z : s) (sample : ℤ → ShellField d) : HilbertVectorL2 U :=
    toHilbertVectorL2 (shellCell_cutoffMemLp (sample 0) ξ (hφ z z.property).1.continuous (hcompact z) U)
  have hF (z : s) (sample : ℤ → ShellField d) :
      F z sample =ᵐ[volume.restrict U]
        fun x ↦ HilbertVec.ofVec (φ z x • matVecMul (sample 0 x) ξ) :=
    coeFn_toHilbertVectorL2 _
  choose V χ hχm hχn hχψ hVrep hVl hVb using fun z : s ↦
    hCell M b (c z) ξ S hS hξ hU aId (φ z) A hA.le (hφ z z.property).1
      (hcompact z) (hφ z z.property).2.1 (hφ z z.property).2.2 (F z) (hF z)
  let G (sample : ℤ → ShellField d) (x : Vec d) := ∑ z : s, V z sample x
  have hg (sample) : ContinuousOn (G sample) U :=
    continuousOn_finsetSum _ fun z _ ↦ (hVrep z sample).1
  obtain ⟨T, _, hT⟩ := exists_solutionZeroTrace_id_gradientCLM hU aId
  have hFsum (sample) : ∑ z : s, F z sample = f sample := by
    apply Lp.ext
    have hh := Filter.eventually_all.2 (fun z : s ↦ hF z sample)
    filter_upwards [hh, Lp.coeFn_finsetSum Finset.univ (fun z : s ↦ F z sample), hf sample,
      ae_restrict_mem hU.1.measurableSet] with x hx h1 h2 h3
    rw [Finset.sum_apply] at h1
    rw [h1, h2]
    simp_rw [hx, show ∀ v : Vec d, HilbertVec.ofVec v = HilbertVec.ofVecL d v from fun _ ↦ rfl,
      map_smul, ← Finset.sum_smul]
    have hsum' : ∑ z : s, φ z x = 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach s (fun z ↦ φ z x)]
      exact hsum x h3
    rw [hsum', one_smul]
  have hGrep (sample) : G sample =ᵐ[volume.restrict U]
      solutionGrad U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 (f sample)) := by
    have he (z : s) : V z sample =ᵐ[volume.restrict U]
        hilbertVectorL2ToVectorL2 (T (F z sample)) := by
      have hh := (hVrep z sample).2
      change V z sample =ᵐ[volume.restrict U]
        (fun x ↦ 0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient
          (solutionZeroTrace U hU (fun _ ↦ 1) aId 0 (hilbertVectorL2ToVectorL2 (F z sample)))) x) at hh
      simpa only [zero_add, ← hT (F z sample)] using hh
    have hh := Filter.eventually_all.2 he
    have hsum' : (∑ z : s, hilbertVectorL2ToVectorL2 (T (F z sample))) =
        hilbertVectorL2ToVectorL2 (T (f sample)) := by
      rw [← map_sum, ← map_sum, hFsum]
    have hLp := Lp.coeFn_finsetSum Finset.univ
      (fun z : s ↦ hilbertVectorL2ToVectorL2 (T (F z sample)))
    filter_upwards [hh, hLp] with x h1 h2
    rw [Finset.sum_apply] at h2
    change (∑ z : s, V z sample x) = 0 + hilbertVectorL2ToVectorL2
      (ZeroTraceSobolev.gradient (solutionZeroTrace U hU (fun _ ↦ 1) aId 0
        (hilbertVectorL2ToVectorL2 (f sample)))) x
    simp only [h1, ← h2, hsum', ← hT (f sample), zero_add]
  let rWeight (x : Vec d) (z : Fin d → ℤ) := (1 + euclideanDist x (c z)) ^ (-(d : ℝ))
  have hrw (x z) : 0 ≤ rWeight x z :=
    Real.rpow_nonneg (add_nonneg zero_le_one (euclideanDist_nonneg _ _)) _
  have hweights (x : Vec d) : ∑ z ∈ s, rWeight x z ^ 2 ≤ Q := by
    have h := hLattice x s
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).le.trans h
    have he : euclideanDist x (c z) = vecNorm (x - c z) := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
      rfl
    change (rWeight x z) ^ 2 = (1 + vecNorm (x - c z)) ^ (-(2 * (d : ℝ)))
    rw [← he]
    dsimp only [rWeight]
    rw [← Real.rpow_mul_natCast (add_nonneg zero_le_one (euclideanDist_nonneg _ _))]
    congr 1
    push_cast
    ring
  let Z (z : Fin d → ℤ) (x : Vec d) (sample : ℤ → ShellField d) : HilbertVec d :=
    if hz : z ∈ s then HilbertVec.ofVec (V ⟨z, hz⟩ sample x) else 0
  have hZ (z) (hz : z ∈ s) (x) : Z z x = fun sample ↦ HilbertVec.ofVec (V ⟨z, hz⟩ sample x) :=
    funext fun _ ↦ dite_eq_left hz
  have hZm (z) (hz : z ∈ s) (x) (hx : x ∈ U) :
      Measurable[MeasurableSpace.comap (fun (sample : ℤ → ShellField d) (y : cube (c z) 1) ↦
        sample 0 y) inferInstance] (Z z x) := by
    rw [hZ z hz x]
    exact (HilbertVec.ofVecL d).continuous.measurable.comp (hVl ⟨z, hz⟩ x hx).1
  have hZm' (z) (hz : z ∈ s) (x) (hx : x ∈ U) : Measurable (Z z x) :=
    (hZm z hz x hx).mono (Measurable.comap_le (Measurable.of_eval fun y ↦
      (ShellField.continuous_eval y.val).measurable.comp ShellField.measurable_zeroShellMap)) le_rfl
  have hZ0 (z) (hz : z ∈ s) (x) (hx : x ∈ U) : ∫ sample, Z z x sample ∂M.P.toMeasure = 0 := by
    rw [hZ z hz x]
    exact (hVl ⟨z, hz⟩ x hx).2
  have hψZ (z) (hz : z ∈ s) (x) (hx : x ∈ U) :
      psi2Norm (Z z x) M.P.toMeasure ≤ ENNReal.ofReal (K * rWeight x z) := by
    rw [hZ z hz x]
    refine (psi2Norm_le_scaledGauge (mul_nonneg (mul_nonneg hD.le hA.le) (hrw x z))
      (hχn ⟨z, hz⟩) (hχψ ⟨z, hz⟩) fun sample ↦ ?_).trans_eq ?_
    · have h := (hVb ⟨z, hz⟩ sample x hx).1
      refine h.trans_eq ?_
      dsimp only [rWeight]
      ring
    · congr 1
      dsimp only [K]
      ring
  have hsumZ (sample : ℤ → ShellField d) (x : Vec d) :
      ∑ z ∈ s, Z z x sample = HilbertVec.ofVec (G sample x) := by
    rw [← Finset.sum_attach s (fun z ↦ Z z x sample), ← Finset.univ_eq_attach]
    have hZ' (z : s) : Z z.val x sample = HilbertVec.ofVec (V z sample x) :=
      congrFun (hZ z.val z.property x) sample
    simp only [hZ', G]
    exact (map_sum (HilbertVec.ofVecL d) (fun z : s ↦ V z sample x) Finset.univ).symm
  have hGm (x) (hx : x ∈ U) : Measurable (fun sample ↦ G sample x) := by
    have h := Finset.measurable_fun_sum s fun z hz ↦ hZm' z hz x hx
    simp_rw [hsumZ] at h
    exact (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp h
  have conc {x : Vec d} (a : ℝ) (ha : 0 ≤ a)
      (Y : (Fin d → ℤ) → (ℤ → ShellField d) → HilbertVec d)
      (hm : ∀ z ∈ s, Measurable[MeasurableSpace.comap (fun (sample : ℤ → ShellField d)
        (y : cube (c z) 1) ↦ sample 0 y) inferInstance] (Y z))
      (h0 : ∀ z ∈ s, ∫ sample, Y z sample ∂M.P.toMeasure = 0)
      (hψ : ∀ z ∈ s, psi2Norm (Y z) M.P.toMeasure ≤ ENNReal.ofReal (a * rWeight x z)) :
      psi2Norm (fun sample ↦ ∑ z ∈ s, Y z sample) M.P.toMeasure ≤ ENNReal.ofReal (B * a * √Q) := by
    have hh := hConc M γ cstar hM 0 s Y (fun z ↦ a * rWeight x z)
      (fun z hz ↦ by
        have hcenter : (3 : ℝ) ^ (0 : ℤ) • (fun i : Fin d ↦ (z i : ℝ)) = c z := by
          simp only [zpow_zero, one_smul, c]
        have hcube : cube ((3 : ℝ) ^ (0 : ℤ) • (fun i : Fin d ↦ (z i : ℝ))) (0 + 1) =
            cube (c z) 1 := congrArg (fun y ↦ cube y 1) hcenter
        exact hcube.symm ▸ hm z hz)
      h0 (fun z hz ↦ ⟨mul_nonneg ha (hrw x z), hψ z hz⟩)
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hweights x)) (mul_nonneg hB.le ha)
  have hpoint (x) (hx : x ∈ U) :
      psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x)) M.P.toMeasure ≤ ENNReal.ofReal J := by
    simpa only [hsumZ, J] using conc (x := x) K hK.le (fun z ↦ Z z x)
      (fun z hz ↦ hZm z hz x hx) (fun z hz ↦ hZ0 z hz x hx) (fun z hz ↦ hψZ z hz x hx)
  have hpoints (x : Vec d) (hx : x ∈ U) :
      Measurable (fun sample ↦ G sample x) ∧
      psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x)) M.P.toMeasure ≤ ENNReal.ofReal C ∧
      ∀ y ∈ U, let r := euclideanDist x y
        psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) M.P.toMeasure ≤
          ENNReal.ofReal (C * r * (1 + log⁺ r⁻¹)) := by
    refine ⟨hGm x hx, ?_, ?_⟩
    · exact (hpoint x hx).trans (ENNReal.ofReal_le_ofReal (by linarith only [hJ, hCJ]))
    · intro y hy r
      have hYeq : (fun sample ↦ HilbertVec.ofVec (G sample x - G sample y)) =
          fun sample ↦ HilbertVec.ofVec (G sample x) - HilbertVec.ofVec (G sample y) := by
        funext sample
        exact (HilbertVec.ofVecL d).map_sub _ _
      have hr : 0 ≤ r := euclideanDist_nonneg _ _
      rcases hr.eq_or_lt with hr | hr
      · have hxy := euclideanDist_eq_zero_iff.1 hr.symm
        subst y
        simp only [sub_self]
        exact (psi2Norm_zero (μ := M.P.toMeasure) (E := HilbertVec d)).le.trans bot_le
      by_cases hr1 : r ≤ 1
      · let E := r * (1 + Real.log r⁻¹)
        have hlog : 0 ≤ Real.log r⁻¹ := Real.log_nonneg ((one_le_inv₀ hr).2 hr1)
        have hE : 0 ≤ E := mul_nonneg hr.le (add_nonneg zero_le_one hlog)
        have he (sample : ℤ → ShellField d) :
            ∑ z ∈ s, (Z z x sample - Z z y sample) = HilbertVec.ofVec (G sample x - G sample y) := by
          rw [Finset.sum_sub_distrib, hsumZ, hsumZ]
          exact ((HilbertVec.ofVecL d).map_sub _ _).symm
        have hh := conc (x := x) (K * E) (mul_nonneg hK.le hE) (fun z sample ↦ Z z x sample - Z z y sample)
          (fun z hz ↦ (hZm z hz x hx).sub (hZm z hz y hy))
          (fun z hz ↦ by
            have hix := shellZero_integrable_of_psi2 (hZm' z hz x hx).aestronglyMeasurable
              ((hψZ z hz x hx).trans_lt ENNReal.ofReal_lt_top)
            have hiy := shellZero_integrable_of_psi2 (hZm' z hz y hy).aestronglyMeasurable
              ((hψZ z hz y hy).trans_lt ENNReal.ofReal_lt_top)
            rw [integral_sub hix hiy, hZ0 z hz x hx, hZ0 z hz y hy, sub_self])
          (fun z hz ↦ by
            simp only [hZ z hz]
            refine (psi2Norm_le_scaledGauge
              (mul_nonneg (mul_nonneg (mul_nonneg hD.le hA.le) (hrw x z)) hE)
              (hχn ⟨z, hz⟩) (hχψ ⟨z, hz⟩) ?_).trans_eq ?_
            · intro sample
              have hi := (hVb ⟨z, hz⟩ sample x hx).2 y hy hr hr1
              change ‖(HilbertVec.ofVecL d) (V ⟨z, hz⟩ sample x) -
                  (HilbertVec.ofVecL d) (V ⟨z, hz⟩ sample y)‖ ≤ _
              rw [← map_sub]
              refine hi.trans ?_
              have hrw' : (1 + euclideanDist x (c z)) ^ (-(1 + (d : ℝ))) ≤ rWeight x z :=
                Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (euclideanDist_nonneg _ _)) (by linarith)
              have h := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrw' (mul_nonneg (mul_nonneg hD.le hA.le) (hχn ⟨z, hz⟩ sample))) hE
              dsimp only [E] at h
              convert h using 1 <;> ring
            · congr 1
              dsimp only [K]
              ring)
        simp_rw [he] at hh
        refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [Real.posLog_apply, max_eq_right hlog]
        rw [mul_assoc C]
        change B * (K * E) * √Q ≤ C * E
        have hJC : J ≤ C := by linarith only [hJ, hCJ]
        calc
          _ = J * E := by dsimp [J]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hJC hE
      · rw [hYeq]
        simp only [sub_eq_add_neg]
        have h := psi2Norm_add_le (μ := M.P.toMeasure) ((HilbertVec.ofVecL d).continuous.measurable.comp
          (hGm x hx)).aestronglyMeasurable (Y := fun sample ↦ -HilbertVec.ofVec (G sample y))
        refine h.trans ?_
        have hneg : psi2Norm (fun sample ↦ -HilbertVec.ofVec (G sample y)) M.P.toMeasure =
            psi2Norm (fun sample ↦ HilbertVec.ofVec (G sample y)) M.P.toMeasure :=
          psi2Norm_congr_norm_ae (.of_forall fun _ ↦ norm_neg _)
        rw [hneg]
        refine (add_le_add (hpoint x hx) (hpoint y hy)).trans ?_
        rw [← ENNReal.ofReal_add hJ.le hJ.le]
        exact ENNReal.ofReal_le_ofReal (by
          have h1 := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hr1)) (show 0 ≤ 2 * J by positivity)
          have h2 : (2 * J * r) * 1 ≤ (2 * J * r) * (1 + log⁺ r⁻¹) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Real.posLog_nonneg)
            (show 0 ≤ 2 * J * r by positivity)
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCJ hr.le)
            (add_nonneg zero_le_one (Real.posLog_nonneg (x := r⁻¹)))
          linarith only [h1, h2, h3])

  obtain ⟨N, hN, hNc, hnet⟩ := exists_shellUnitNet d b hS
  have hs : s.Nonempty := by
    obtain ⟨x, hx⟩ := hU.2.2
    by_contra! h
    simpa only [h, Finset.sum_empty, zero_ne_one] using hsum x hx
  let E : Finset s := Finset.univ
  have hE : E.Nonempty := by
    obtain ⟨z, hz⟩ := hs
    exact ⟨⟨z, hz⟩, Finset.mem_univ _⟩
  let maxG (sample : ℤ → ShellField d) := N.sup' hN fun x ↦ ‖HilbertVec.ofVec (G sample x.val)‖
  let maxχ (sample : ℤ → ShellField d) := E.sup' hE fun z ↦ ‖χ z sample‖
  have hmaxχ (sample : ℤ → ShellField d) (z : s) : χ z sample ≤ maxχ sample := by
    rw [← Real.norm_of_nonneg (hχn z sample)]
    exact Finset.le_sup' (fun z : s ↦ ‖χ z sample‖) (show z ∈ E from Finset.mem_univ z)
  have hmG : Measurable maxG := by
    have he : maxG = N.sup' hN (fun x sample ↦ ‖HilbertVec.ofVec (G sample x.val)‖) := by
      funext sample
      rw [Finset.sup'_apply]
    rw [he]
    exact Finset.measurable_sup' hN fun x _ ↦
      ((HilbertVec.ofVecL d).continuous.measurable.comp (hGm x.val x.property)).norm
  have hψG : psi2Norm maxG M.P.toMeasure ≤ ENNReal.ofReal (Bₙ * √(1 + Real.log (1 + S))) :=
    psi2Norm_shellFiniteMax hN (fun x _ ↦
      ((HilbertVec.ofVecL d).continuous.measurable.comp (hGm x.val x.property)).aestronglyMeasurable)
      hJ.le (by linarith only [hd]) hS.le d hNc (fun x _ ↦ hpoint x.val x.property)
  have hEc : (E.card : ℝ) ≤ (3 : ℝ) ^ d * (1 + S) ^ d := by
    simpa only [E, Finset.card_univ, Fintype.card_coe] using hcard
  have hψχ : psi2Norm maxχ M.P.toMeasure ≤ ENNReal.ofReal (Bₛ * √(1 + Real.log (1 + S))) :=
    psi2Norm_shellFiniteMax hE (fun z _ ↦ (hχm z).aestronglyMeasurable)
      (by positivity) (by norm_num) hS.le d hEc (fun z _ ↦ hχψ z)
  let P' (sample : ℤ → ShellField d) := maxG sample + R * maxχ sample
  have hnetDom (sample : ℤ → ShellField d) (x : U) : ‖HilbertVec.ofVec (G sample x.val)‖ ≤ P' sample := by
    obtain ⟨y, hy, hxy⟩ := hnet x
    have hGmax : ‖HilbertVec.ofVec (G sample y.val)‖ ≤ maxG sample :=
      Finset.le_sup' (fun y : U ↦ ‖HilbertVec.ofVec (G sample y.val)‖) hy
    have hχ0 : 0 ≤ maxχ sample := by
      obtain ⟨z, hz⟩ := hs
      exact (hχn ⟨z, hz⟩ sample).trans (hmaxχ sample ⟨z, hz⟩)
    let r := euclideanDist x.val y.val
    by_cases hz : r = 0
    · have hxy' : x.val = y.val := euclideanDist_eq_zero_iff.1 hz
      rw [hxy']
      exact hGmax.trans (le_add_of_nonneg_right (mul_nonneg hR hχ0))
    have hr : 0 < r := lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm hz)
    have hE₁ : r * (1 + Real.log r⁻¹) ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hr)) hr.le
      rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at hh
      linarith only [hh]
    have hGdiff : ‖HilbertVec.ofVec (G sample x.val - G sample y.val)‖ ≤ R * maxχ sample := by
      let w (z : Fin d → ℤ) := (1 + euclideanDist x.val (c z)) ^ (-(1 + (d : ℝ)))
      have hw₀ (z) : 0 ≤ w z :=
        Real.rpow_nonneg (add_nonneg zero_le_one (euclideanDist_nonneg _ _)) _
      have hw : ∑ z : s, w z.val ≤ P := by
        rw [Finset.univ_eq_attach, Finset.sum_attach s w]
        have e (z : Fin d → ℤ) : euclideanDist x.val (c z) = vecNorm (x.val - c z) := by
          rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
          rfl
        simp only [w, e]
        exact hFar x.val s
      have he : HilbertVec.ofVec (G sample x.val - G sample y.val) =
            ∑ z : s, HilbertVec.ofVec (V z sample x.val - V z sample y.val) := by
        change (HilbertVec.ofVecL d) ((∑ z : s, V z sample x.val) - ∑ z : s, V z sample y.val) = _
        rw [← Finset.sum_sub_distrib, map_sum]
        rfl
      rw [he]
      calc
        _ ≤ ∑ z : s, ‖HilbertVec.ofVec (V z sample x.val - V z sample y.val)‖ := norm_sum_le _ _
        _ ≤ ∑ z : s, D * A * maxχ sample * w z.val := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have h := (hVb z sample x.val x.property).2 y.val y.property hr hxy
          change ‖HilbertVec.ofVec (V z sample x.val - V z sample y.val)‖ ≤
            D * A * χ z sample * w z.val * r * (1 + Real.log r⁻¹) at h
          rw [mul_assoc (D * A * χ z sample * w z.val)] at h
          refine h.trans ((mul_le_of_le_one_right
            (mul_nonneg (mul_nonneg (mul_nonneg hD.le hA.le) (hχn z sample)) (hw₀ _)) hE₁).trans ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmaxχ sample z)
            (mul_nonneg hD.le hA.le)) (hw₀ _)
        _ = D * A * maxχ sample * ∑ z : s, w z.val := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hw
            (mul_nonneg (mul_nonneg hD.le hA.le) hχ0)
          refine h.trans_eq ?_
          dsimp only [R]
          ring
    let Vx := HilbertVec.ofVec (G sample x.val)
    let Vy := HilbertVec.ofVec (G sample y.val)
    have he : Vx = Vy + (Vx - Vy) := by abel
    change ‖Vx‖ ≤ _
    rw [he]
    have hd' : ‖Vx - Vy‖ ≤ R * maxχ sample := by
      exact ((HilbertVec.ofVecL d).map_sub _ _ ▸ hGdiff)
    exact (norm_add_le _ _).trans (add_le_add hGmax hd')
  have hbd (sample : ℤ → ShellField d) :
      BddAbove (Set.range fun x : U ↦ ‖HilbertVec.ofVec (G sample x.val)‖) :=
    ⟨P' sample, Set.forall_mem_range.2 (hnetDom sample)⟩
  let _ : Nonempty U := by
    obtain ⟨x, hx⟩ := hU.2.2
    exact ⟨⟨x, hx⟩⟩
  have hSupM : Measurable (fun sample ↦ ⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) :=
    measurable_shellSup (fun sample ↦ ((HilbertVec.ofVecL d).continuous.comp
      (continuousOn_iff_continuous_domRestrict.1 (hg sample))).norm)
      hbd (fun x ↦ ((HilbertVec.ofVecL d).continuous.measurable.comp
        (hGm x.val x.property)).norm)
  refine ⟨G, fun sample ↦ ⟨hg sample, hGrep sample⟩, hpoints, hbd, hSupM, ?_⟩
  have hdom (sample : ℤ → ShellField d) : 0 ≤ ⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖ := by
    obtain ⟨x, hx⟩ := hU.2.2
    exact (norm_nonneg _).trans (le_ciSup (hbd sample) ⟨x, hx⟩)
  have hdom' (sample : ℤ → ShellField d) : (⨆ x : U, ‖HilbertVec.ofVec (G sample x.val)‖) ≤ P' sample :=
    ciSup_le (hnetDom sample)
  refine (psi2Norm_mono_ae (Y := P') (.of_forall fun sample ↦ ?_)).trans ?_
  · rw [Real.norm_of_nonneg (hdom sample), Real.norm_of_nonneg ((hdom sample).trans (hdom' sample))]
    exact hdom' sample
  · have h := psi2Norm_add_le (μ := M.P.toMeasure) (Y := fun sample ↦ R • maxχ sample)
      hmG.aestronglyMeasurable
    refine h.trans ?_
    rw [psi2Norm_const_smul, abs_of_nonneg hR]
    refine (add_le_add hψG (mul_le_mul_right hψχ _)).trans ?_
    rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (Bₙ + R * Bₛ) * √(1 + Real.log (1 + S)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.sqrt_nonneg _)

end AnomalousScaling.Prelim.Shell
