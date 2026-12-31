module

public import IntermittentField.Second.Dirichlet.Basic
import AnomalousScaling.Exports.HarmonicP3
import IntermittentField.Second.H10.Closure
import IntermittentField.Second.H10.Cutoff
import IntermittentField.Second.H10.Dist
import IntermittentField.Second.H10.Dominated
import IntermittentField.Second.H10.Weak
import IntermittentField.Second.Frac.Energy

/-! # `H¹₀` membership by distance decay

`sections/10-second.tex:89`: "`z_c ∈ H¹(D)` and `|z_c(x)| ≤ C dist(x, ∂D)`, so `z_c ∈ H¹₀(D)`". A function
that is `C¹` on `D = cube 0 0` with `L²` gradient and `|z| ≤ C dist(·, Dᶜ)` is an element of AZ's
`ZeroTraceSobolev D`, with the same value and gradient a.e.

Proof: `z ∈ H¹(D)` (`srh10_hasWeakPartialDerivOn`); the cutoffs `ζ_n ∈ C_c^∞(D)` of `srh10_exists_cutoff`
(`ζ_n = 1` off a strip of width `4/n`, `|∇ζ_n| ≤ B n`) give `ζ_n z ∈ H¹₀(D)`
(`memH10_mul_of_contDiff_hasCompactSupport`), with gradient `ζ_n ∇z + z ∇ζ_n`, and `ζ_n z → z` in `H¹`
by dominated convergence, because `|z| |∇ζ_n| ≤ 2|C| B` on the strip (`srh10_mem_of_approx`).
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form AnomalousScaling Filter

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- **`H¹₀` membership by distance decay.** A function `C¹` on `D = cube 0 0` with `L²` gradient and
`|z x| ≤ C · dist(x, Dᶜ)` on `D` is (a.e. in `D`) the value, with gradient `∇z`, of an element of
`ZeroTraceSobolev D`. -/
theorem srh10_mem [NeZero d] {z : Vec d → ℝ} (hz : ContDiffOn ℝ 1 z (cube (0 : Vec d) 0))
    (hgrad : ∀ l, MemLp (fun x ↦ fderiv ℝ z x (Pi.single l 1)) 2
      (volume.restrict (cube (0 : Vec d) 0)))
    {C : ℝ} (hdist : ∀ x ∈ cube (0 : Vec d) 0, |z x| ≤ C * Metric.infDist x (cube (0 : Vec d) 0)ᶜ) :
    ∃ Z : ZeroTraceSobolev (cube (0 : Vec d) 0),
      ⇑(ZeroTraceSobolev.toL2 Z) =ᵐ[volume.restrict (cube (0 : Vec d) 0)] z ∧
      sodirGrad Z =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        fun x l ↦ fderiv ℝ z x (Pi.single l 1) := by
  have hD := (compare_cube_domain (0 : Vec d) 0).1
  have hDopen : IsOpen (cube (0 : Vec d) 0) := hD.isOpen
  have hDmeas : MeasurableSet (cube (0 : Vec d) 0) := hDopen.measurableSet
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using
      lt_top_iff_ne_top.2 (compare_cube_domain (0 : Vec d) 0).2.2.1⟩
  -- `z` is bounded on `D`
  have hzbd : ∀ x ∈ cube (0 : Vec d) 0, |z x| ≤ |C| * (1 / 2) := fun x hx ↦
    (hdist x hx).trans (mul_le_mul (le_abs_self C)
      ((srh10_infDist_le hx 0).trans (by linarith [abs_nonneg (x 0)]))
      Metric.infDist_nonneg (abs_nonneg C))
  have hzL2 : MemLp z 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    MemLp.of_bound (hz.continuousOn.aestronglyMeasurable hDmeas) (|C| * (1 / 2))
      ((ae_restrict_iff' hDmeas).2 (Eventually.of_forall hzbd))
  -- the `H¹(D)` function `z`
  let h : H1Function (cube (0 : Vec d) 0) :=
    ⟨z, fun x l ↦ fderiv ℝ z x (Pi.single l 1), hzL2, hgrad,
      fun i ↦ srh10_hasWeakPartialDerivOn hDopen hz i⟩
  -- cutoffs
  obtain ⟨B, hB0, hcut⟩ := srh10_exists_cutoff d
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 5) with hε
  have hε0 (n : ℕ) : 0 < ε n := by simp only [hε]; positivity
  have hε4 (n : ℕ) : ε n < 1 / 4 := by
    simp only [hε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hεlim : Tendsto ε atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4) |>.congr fun n ↦ by
      simp only [hε, Function.comp]; push_cast; ring_nf
  choose ζ hζ using fun n ↦ hcut (ε n) (hε0 n) (hε4 n)
  have hprod (n : ℕ) : ContDiffOn ℝ 1 (fun x ↦ ζ n x * z x) (cube (0 : Vec d) 0) :=
    (((hζ n).1.of_le (by exact_mod_cast le_top)).contDiffOn).mul hz
  have hmem (n : ℕ) : MemH10 (cube (0 : Vec d) 0) (fun x ↦ ζ n x * z x) :=
    memH10_mul_of_contDiff_hasCompactSupport hD (hζ n).1 (hζ n).2.1 (hζ n).2.2.1 ⟨h, rfl⟩
  choose v hv using hmem
  -- the gradient of `ζ_n z`
  have hgn (n : ℕ) (i : Fin d) : ∀ᵐ x ∂(volume.restrict (cube (0 : Vec d) 0)),
      (v n).grad x i = ζ n x * fderiv ℝ z x (Pi.single i 1) +
        z x * fderiv ℝ (ζ n) x (Pi.single i 1) := by
    have hw1 : HasWeakPartialDerivOn (cube (0 : Vec d) 0) i (fun x ↦ ζ n x * z x)
        (fun x ↦ (v n).grad x i) := by
      have := (v n).hasWeakGradient i
      rwa [hv n] at this
    have hw2 := srh10_hasWeakPartialDerivOn hDopen (hprod n) i
    have hl1 : LocallyIntegrableOn (fun x ↦ (v n).grad x i) (cube (0 : Vec d) 0) volume :=
      IntegrableOn.locallyIntegrableOn (((v n).gradMemL2 i).integrable one_le_two)
    have hl2 : LocallyIntegrableOn
        (fun x ↦ fderiv ℝ (fun y ↦ ζ n y * z y) x (basisVec i)) (cube (0 : Vec d) 0) volume :=
      (((hprod n).continuousOn_fderiv_of_isOpen hDopen le_rfl).clm_apply
        continuousOn_const).locallyIntegrableOn hDmeas
    filter_upwards [HasWeakPartialDerivOn.ae_eq hDopen hl1 hl2 hw1 hw2,
      ae_restrict_mem hDmeas] with x hx hxD
    rw [hx]
    have hzx : DifferentiableAt ℝ z x := (hz.contDiffAt (hDopen.mem_nhds hxD)).differentiableAt one_ne_zero
    have hζx : DifferentiableAt ℝ (ζ n) x := ((hζ n).1.differentiable (by simp)) x
    rw [fderiv_fun_mul hζx hzx]
    simp [basisVec]
  -- off the strip `ζ_n = 1` and `∇ζ_n = 0`
  have hone (x : Vec d) (hx : x ∈ cube (0 : Vec d) 0) :
      ∀ᶠ n in atTop, ζ n x = 1 ∧ ∀ i, fderiv ℝ (ζ n) x (Pi.single i 1) = 0 := by
    have : ∀ᶠ n in atTop, ∀ i, |x i| ≤ 1 / 2 - 2 * ε n :=
      Filter.eventually_all.2 fun i ↦ by
        have hxi := sofrac_mem_cube.1 hx i
        filter_upwards [hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 2 - |x i|) / 2 by
          linarith))] with n hn
        linarith
    filter_upwards [this] with n hn
    have h1 := (hζ n).2.2.2.2.1 x hn
    refine ⟨h1, fun i ↦ ?_⟩
    have hmax : IsLocalMax (ζ n) x :=
      Eventually.of_forall fun y ↦ h1 ▸ ((hζ n).2.2.2.1 y).2
    rw [hmax.fderiv_eq_zero]
    rfl
  -- convergence of the values
  have hv_tend : Tendsto (fun n ↦ eLpNorm (fun x ↦ (v n).toFun x - h.toFun x) 2
      (volumeMeasureOn (cube (0 : Vec d) 0))) atTop (nhds 0) := by
    refine srh10_tendsto_eLpNorm (F := z) hzL2 (f := fun n x ↦ (v n).toFun x - z x)
      (fun n ↦ ((v n).memL2.aestronglyMeasurable.sub hzL2.aestronglyMeasurable)) (fun n ↦ ?_) ?_
    · refine Eventually.of_forall fun x ↦ ?_
      have e : (v n).toFun x = ζ n x * z x := congrFun (hv n) x
      have h1 := (hζ n).2.2.2.1 x
      rw [e, show ζ n x * z x - z x = -((1 - ζ n x) * z x) by ring, abs_neg, abs_mul,
        abs_of_nonneg (by linarith [h1.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h1.1])
    · filter_upwards [ae_restrict_mem hDmeas] with x hx
      filter_upwards [hone x hx] with n hn
      rw [show (v n).toFun x = ζ n x * z x from congrFun (hv n) x, hn.1, one_mul, sub_self]
  -- convergence of the gradients
  have hg_tend (i : Fin d) : Tendsto (fun n ↦ eLpNorm (fun x ↦ (v n).grad x i - h.grad x i) 2
      (volumeMeasureOn (cube (0 : Vec d) 0))) atTop (nhds 0) := by
    have hF : MemLp (fun x ↦ ‖fderiv ℝ z x (Pi.single i 1)‖ + 2 * |C| * B) 2
        (volume.restrict (cube (0 : Vec d) 0)) := (hgrad i).norm.add (memLp_const _)
    refine srh10_tendsto_eLpNorm hF (f := fun n x ↦ (v n).grad x i - fderiv ℝ z x (Pi.single i 1))
      (fun n ↦ ((v n).gradMemL2 i).aestronglyMeasurable.sub (hgrad i).aestronglyMeasurable)
      (fun n ↦ ?_) ?_
    · filter_upwards [hgn n i, ae_restrict_mem hDmeas] with x hx hxD
      have hnn : 0 ≤ ‖fderiv ℝ z x (Pi.single i 1)‖ + 2 * |C| * B := by positivity
      rw [abs_of_nonneg hnn, hx]
      set a := fderiv ℝ z x (Pi.single i 1)
      have h1 := (hζ n).2.2.2.1 x
      have e : ζ n x * a + z x * fderiv ℝ (ζ n) x (Pi.single i 1) - a =
          -((1 - ζ n x) * a) + z x * fderiv ℝ (ζ n) x (Pi.single i 1) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_mul, abs_of_nonneg (by linarith [h1.2])]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [h1.1])).trans_eq
          (Real.norm_eq_abs a).symm
      · by_cases hall : ∀ j, |x j| ≤ 1 / 2 - 2 * ε n
        · have hmax : IsLocalMax (ζ n) x :=
            Eventually.of_forall fun y ↦ ((hζ n).2.2.2.2.1 x hall) ▸ ((hζ n).2.2.2.1 y).2
          rw [hmax.fderiv_eq_zero]
          simp
          positivity
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          have hzx : |z x| ≤ |C| * (2 * ε n) := by
            refine (hdist x hxD).trans (mul_le_mul (le_abs_self C) ?_ Metric.infDist_nonneg
              (abs_nonneg C))
            linarith [srh10_infDist_le hxD j]
          have hdz := (hζ n).2.2.2.2.2 x i
          rw [abs_mul]
          calc |z x| * |fderiv ℝ (ζ n) x (Pi.single i 1)|
              ≤ (|C| * (2 * ε n)) * (B / ε n) :=
                mul_le_mul hzx hdz (abs_nonneg _) (by have := hε0 n; positivity)
            _ = 2 * |C| * B := by have := (hε0 n).ne'; field_simp
    · filter_upwards [(ae_restrict_iff' hDmeas).2 (Eventually.of_forall fun x hx ↦ hx),
        ae_all_iff.2 (fun n ↦ hgn n i)] with x hx hx'
      filter_upwards [hone x hx] with n hn
      rw [hx' n, hn.1, hn.2 i]
      ring
  obtain ⟨Z, hZ1, hZ2⟩ := srh10_mem_of_approx h v hv_tend hg_tend
  refine ⟨Z, ?_, ?_⟩
  · rw [hZ1]
    exact h.coeFn_toScalarL2
  · filter_upwards [h.coeFn_gradToHilbertVectorL2,
      coeFn_hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient Z)] with x hx hx'
    rw [sodirGrad, hx', hZ2, hx]
    rfl

end

end IntermittentField
