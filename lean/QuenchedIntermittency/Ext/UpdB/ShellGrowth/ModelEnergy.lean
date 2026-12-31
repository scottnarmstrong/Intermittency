module

public import AnomalousScaling.Frozen.Defs.IsShellModel
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.ModelProjection

/-! # The energy of (J4): isotropy and scaling

The energy of (J4) is the quadratic form `e ↦ ‖zeroShellPotentialCorrector P _ e _‖²` of the law of
the zero shell. If this law is invariant under the signed permutations of the axes, the form is a
multiple of `|e|²` (`exists_energy_eq`). If the zero shell is multiplied by `c > 0`, the energy is
multiplied by `c²` (`energy_scale`). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Probability.Stationary
open scoped RealInnerProductSpace

namespace QuenchedIntermittency.ShellGrowth

variable {d : ℕ}

/-- The regular field law of shell zero is stationary. -/
abbrev RegStationary (P : ProbabilityMeasure (ℤ → ShellField d)) : Prop :=
  ∀ z : Vec d, Measure.map (translateReg z) (zeroShellRegLaw P).toMeasure =
    (zeroShellRegLaw P).toMeasure

/-- Comparison of the energies of two laws along a map of the fields. -/
private theorem norm_corrector_le {P P' : ProbabilityMeasure (ℤ → ShellField d)}
    (hP : RegStationary P) (hP' : RegStationary P') {T : RegCoeffField d → RegCoeffField d}
    (hT : MeasurePreserving T (zeroShellRegLaw P).toMeasure (zeroShellRegLaw P').toMeasure)
    (σ : Equiv.Perm (Fin d)) {s : Fin d → ℝ} (hs : ∀ i, s i * s i = 1)
    (hequiv : ∀ (t : ℝ) (i : Fin d) (a : RegCoeffField d),
      T (translateReg (t • (Pi.single i 1 : Vec d)) a) =
        translateReg ((t * s i) • (Pi.single (σ i) 1 : Vec d)) (T a))
    {c : ℝ} (hc : 0 ≤ c) {e e' : Vec d}
    (he : MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure)
    (he' : MemLp (originForcing e') 2 (zeroShellRegLaw P').toMeasure)
    (hF : ∀ a i, c * originForcing e a i = s i * originForcing e' (T a) (σ i)) :
    ‖zeroShellPotentialCorrector P' hP' e' he'‖ ≤ c * ‖zeroShellPotentialCorrector P hP e he‖ := by
  let := zeroShellRegLaw_vaddInvariant P hP
  let := zeroShellRegLaw_vaddInvariant P' hP'
  have h := norm_projection_le_of_measurePreserving hT σ hs hequiv
    (F := c • zeroShellForcingL2 P e he) (F' := zeroShellForcingL2 P' e' he') (by
      filter_upwards [Lp.coeFn_smul c (zeroShellForcingL2 P e he), coeFn_zeroShellForcingL2 P e he,
        hT.quasiMeasurePreserving.ae (coeFn_zeroShellForcingL2 P' e' he')] with a h1 h2 h3 i
      rw [h1, Pi.smul_apply, h2, h3]
      exact hF a i)
  rw [map_smul, norm_smul, Real.norm_of_nonneg hc] at h
  rw [zeroShellPotentialCorrector, zeroShellPotentialCorrector, norm_neg, norm_neg]
  exact h

private theorem originForcing_apply (e : Vec d) (a : RegCoeffField d) (i : Fin d) :
    originForcing e a i = ∑ k, a 0 i k * e k := rfl

private theorem matVecMul_signed {R : Mat d} {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hR : ∀ i j, R i j = if i = σ j then s j else 0) (e : Vec d) (i : Fin d) :
    matVecMul R e i = s (σ.symm i) * e (σ.symm i) := by
  change ∑ j, R i j * e j = _
  rw [Finset.sum_eq_single (σ.symm i)]
  · rw [hR, ite_eq_left (σ.apply_symm_apply i).symm]
  · intro j _ hj
    rw [hR, ite_eq_right fun h ↦ hj (by rw [h, σ.symm_apply_apply]), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The energy at `e` is at most the energy at `R e` for every signed permutation `R`. -/
private theorem norm_corrector_le_rotate {P : ProbabilityMeasure (ℤ → ShellField d)}
    (hP : RegStationary P) {R : Mat d} (hR : IsSignedPermutationMatrix R)
    (hinv : (zeroShellRegLaw P).toMeasure.map (rotateReg R hR) = (zeroShellRegLaw P).toMeasure)
    (hmem : ∀ e, MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure) (e : Vec d) :
    ‖zeroShellPotentialCorrector P hP e (hmem e)‖ ≤
      ‖zeroShellPotentialCorrector P hP (matVecMul R e) (hmem _)‖ := by
  obtain ⟨σ, s, hs, hRdef⟩ := id hR
  have hs' (i : Fin d) : s i * s i = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
  rw [← one_mul ‖zeroShellPotentialCorrector P hP (matVecMul R e) (hmem _)‖]
  refine norm_corrector_le hP hP ⟨measurable_rotateReg R hR, hinv⟩ σ.symm
    (s := fun i ↦ s (σ.symm i)) (fun i ↦ hs' _) (fun t i a ↦ ?_) zero_le_one (hmem _) (hmem _)
    fun a i ↦ ?_
  · refine RegCoeffField.ext fun x ↦ ?_
    rw [rotateReg_apply, translateReg_apply, translateReg_apply, rotateReg_apply]
    have h : matVecMul R (x + (t * s (σ.symm i)) • (Pi.single (σ.symm i) 1 : Vec d)) =
        matVecMul R x + t • (Pi.single i 1 : Vec d) := by
      refine (Matrix.mulVec_add R _ _).trans (congrArg (matVecMul R x + ·) (funext fun k ↦ ?_))
      refine (matVecMul_signed hRdef _ k).trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]
      split_ifs with hk
      · rw [hk, mul_one, mul_one, mul_left_comm, hs', mul_one]
      · simp only [mul_zero]
    rw [h]
  · rw [one_mul, originForcing_apply, originForcing_apply, ← Equiv.sum_comp σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : matVecMul R (0 : Vec d) = 0 := Matrix.mulVec_zero R
    rw [matVecMul_signed hRdef, σ.symm_apply_apply, rotateReg_apply, hz,
      matTranspose_mul_mul_apply hRdef, σ.apply_symm_apply]
    linear_combination (-(s k * a 0 i (σ k) * e k)) * hs' (σ.symm i)

/-- **Isotropy.** The energy of (J4) of a law which is invariant under the signed permutations of
the axes is a multiple of `|e|²`. -/
theorem exists_energy_eq {P : ProbabilityMeasure (ℤ → ShellField d)} (hP : RegStationary P)
    (hinv : ∀ (R : Mat d) (hR : IsSignedPermutationMatrix R),
      (zeroShellRegLaw P).toMeasure.map (rotateReg R hR) = (zeroShellRegLaw P).toMeasure)
    (hmem : ∀ e, MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure) (i₀ : Fin d)
    (e : Vec d) :
    ‖zeroShellPotentialCorrector P hP e (hmem e)‖ ^ 2 =
      ‖zeroShellPotentialCorrector P hP (Pi.single i₀ 1) (hmem _)‖ ^ 2 * vecNormSq e := by
  let := zeroShellRegLaw_vaddInvariant P hP
  let p (i : Fin d) := zeroShellPotentialCorrector P hP (Pi.single i 1) (hmem _)
  have hlin (e : Vec d) : zeroShellPotentialCorrector P hP e (hmem e) = ∑ i, e i • p i := by
    have h : zeroShellForcingL2 P e (hmem e) =
        ∑ i, e i • zeroShellForcingL2 P (Pi.single i 1) (hmem _) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_zeroShellForcingL2 P e (hmem e),
        Lp.coeFn_finsetSum Finset.univ fun i ↦ e i • zeroShellForcingL2 P (Pi.single i 1) (hmem _),
        ae_all_iff.2 fun i ↦ Lp.coeFn_smul (e i) (zeroShellForcingL2 P (Pi.single i 1) (hmem _)),
        ae_all_iff.2 fun i ↦ coeFn_zeroShellForcingL2 P (Pi.single i 1) (hmem _)] with a h1 h2 h3 h4
      rw [h1, h2, Finset.sum_apply]
      refine HilbertVec.ext fun k ↦ ?_
      simp only [h3, Pi.smul_apply, h4, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, originForcing_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    change -stationaryPotentialProjection (zeroShellForcingL2 P e (hmem e)) =
      ∑ i, e i • -stationaryPotentialProjection (zeroShellForcingL2 P (Pi.single i 1) (hmem _))
    rw [h, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_neg]
  have hrot (σ : Equiv.Perm (Fin d)) (s : Fin d → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (e : Vec d) :
      ‖∑ i, e i • p i‖ ≤ ‖∑ i, (s (σ.symm i) * e (σ.symm i)) • p i‖ := by
    let R : Mat d := Matrix.of fun i j ↦ if i = σ j then s j else 0
    have hR : IsSignedPermutationMatrix R := ⟨σ, s, hs, fun _ _ ↦ rfl⟩
    have h := norm_corrector_le_rotate hP hR (hinv R hR) hmem e
    rw [hlin, hlin] at h
    simpa only [matVecMul_signed (R := R) (σ := σ) (s := s) fun _ _ ↦ rfl] using h
  have hsingle (i : Fin d) : ∑ k, (Pi.single i 1 : Vec d) k • p k = p i := by
    simp [Pi.single_apply]
  have hle (i j : Fin d) : ‖p i‖ ≤ ‖p j‖ := by
    have h := hrot (Equiv.swap i j) 1 (fun _ ↦ .inl rfl) (Pi.single i 1)
    rw [hsingle] at h
    refine h.trans_eq (congrArg norm ?_)
    rw [← hsingle j]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • p k) ?_
    rw [Pi.one_apply, one_mul, Pi.single_apply, Pi.single_apply, Equiv.symm_swap]
    refine if_congr ?_ rfl rfl
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have horth (i j : Fin d) (hij : i ≠ j) : ⟪p i, p j⟫ = 0 := by
    have hflip (c : ℝ) : ‖c • p i + p j‖ ≤ ‖-c • p i + p j‖ := by
      let e : Vec d := c • Pi.single i 1 + Pi.single j 1
      have h1 (e : Vec d) (c : ℝ) (he : e = c • Pi.single i 1 + Pi.single j 1) :
          ∑ k, e k • p k = c • p i + p j := by
        simp only [he, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
          ← Finset.smul_sum, hsingle]
      have h := hrot (.refl _) (fun k ↦ if k = i then -1 else 1)
        (fun k ↦ by split_ifs <;> simp) e
      rw [h1 e c rfl] at h
      refine h.trans_eq (congrArg norm (h1 _ _ (funext fun k ↦ ?_)))
      simp only [Equiv.refl_symm, Equiv.refl_apply, e, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases hk : k = i
      · subst hk
        simp [hij]
      · simp [hk]
    have h1 := hflip 1
    have h2 := hflip (-1)
    rw [neg_neg] at h2
    have h3 := congrArg (· ^ 2) (le_antisymm h1 h2)
    simp only [one_smul, neg_smul, norm_add_sq_real, inner_neg_left, norm_neg] at h3
    linarith only [h3]
  rw [hlin, ← real_inner_self_eq_norm_sq, sum_inner]
  have h (i : Fin d) : ⟪e i • p i, ∑ k, e k • p k⟫ = ‖p i₀‖ ^ 2 * (e i * e i) := by
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        le_antisymm (hle i i₀) (hle i₀ i)]
      ring
    · intro k _ hk
      rw [real_inner_smul_left, real_inner_smul_right, horth i k hk.symm, mul_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  simp only [h, ← Finset.mul_sum]
  rfl

private theorem measurable_const_smul_reg (c : ℝ) :
    Measurable fun a : RegCoeffField d ↦ c • a := by
  refine measurable_of_entryTestR_transport (fun y i j ↦ ?_) fun i j φ hφ ↦
    ⟨c, i, j, φ, hφ, fun a ↦ ?_⟩
  · exact (measurable_apply_entry y i j).const_mul c
  · unfold entryTestR
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_assoc _ _ _)

/-- One half of the scaling of the energy. -/
private theorem norm_corrector_scale_le {P P' : ProbabilityMeasure (ℤ → ShellField d)}
    (hP : RegStationary P) (hP' : RegStationary P') {c : ℝ} (hc : 0 ≤ c)
    (hscale : (zeroShellRegLaw P).toMeasure.map (fun a ↦ c • a) = (zeroShellRegLaw P').toMeasure)
    {e : Vec d} (he : MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure)
    (he' : MemLp (originForcing e) 2 (zeroShellRegLaw P').toMeasure) :
    ‖zeroShellPotentialCorrector P' hP' e he'‖ ≤ c * ‖zeroShellPotentialCorrector P hP e he‖ := by
  refine norm_corrector_le hP hP' ⟨measurable_const_smul_reg c, hscale⟩ 1 (s := 1)
    (fun _ ↦ one_mul 1) (fun t i a ↦ ?_) hc he he' fun a i ↦ ?_
  · rw [Pi.one_apply, mul_one, Equiv.Perm.one_apply]
    rfl
  · rw [Pi.one_apply, one_mul, Equiv.Perm.one_apply, originForcing_apply, originForcing_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm

/-- **Scaling.** If the zero shell is multiplied by `c > 0`, the energy is multiplied by `c²`. -/
theorem energy_scale {P P' : ProbabilityMeasure (ℤ → ShellField d)}
    (hP : RegStationary P) (hP' : RegStationary P') {c : ℝ} (hc : 0 < c)
    (hscale : (zeroShellLaw P).toMeasure.map (ShellField.scale c) = (zeroShellLaw P').toMeasure)
    {e : Vec d} (he : MemLp (originForcing e) 2 (zeroShellRegLaw P).toMeasure)
    (he' : MemLp (originForcing e) 2 (zeroShellRegLaw P').toMeasure) :
    ‖zeroShellPotentialCorrector P' hP' e he'‖ ^ 2 =
      c ^ 2 * ‖zeroShellPotentialCorrector P hP e he‖ ^ 2 := by
  have h1 : (zeroShellRegLaw P).toMeasure.map (fun a ↦ c • a) = (zeroShellRegLaw P').toMeasure := by
    rw [zeroShellRegLaw_toMeasure_eq_map_forgetShell, zeroShellRegLaw_toMeasure_eq_map_forgetShell,
      ← hscale, Measure.map_map (measurable_const_smul_reg c) measurable_forgetShell,
      Measure.map_map measurable_forgetShell (continuous_scale c).measurable]
    rfl
  have h2 : (zeroShellRegLaw P').toMeasure.map (fun a ↦ c⁻¹ • a) =
      (zeroShellRegLaw P).toMeasure := by
    rw [← h1, Measure.map_map (measurable_const_smul_reg _) (measurable_const_smul_reg _)]
    refine Eq.trans (congrArg (fun f ↦ Measure.map f _) (funext fun a ↦ ?_)) Measure.map_id
    exact RegCoeffField.ext fun x ↦ inv_smul_smul₀ hc.ne' (a x)
  have h3 := norm_corrector_scale_le hP hP' hc.le h1 he he'
  have h4 := norm_corrector_scale_le hP' hP (inv_pos.2 hc).le h2 he' he
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm] at h4
  rw [le_antisymm h3 h4, mul_pow]

end QuenchedIntermittency.ShellGrowth
