module
public import QuenchedIntermittencyChallenges.Bridge.Projection
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import AnomalousScaling.Exports.ABKCellP3
import IntermittentField.Frozen.NonVacuity.exists_shellModel_isRotationInvariant

/-! Transport a library shell model to the compact sample space and apply the non-vacuity theorem. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

open Homogenization (RegCoeffField HilbertVec)
open Algsuperdiff.Probability.Stationary
private abbrev forget (j : Shell d) : RegCoeffField d := ShellField.forgetShell (shellEquiv j)

private theorem measurable_forget : Measurable (forget (d := d)) :=
  ShellField.measurable_forgetShell.comp shellEquiv.measurable

private theorem exists_comp_forget {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [Nonempty E] [BorelSpace E] [IsCompletelyMetrizableSpace E]
    {f : Shell d → E} {μ : Measure (Shell d)} (hf : AEStronglyMeasurable f μ) :
    ∃ F : RegCoeffField d → E, StronglyMeasurable F ∧ f =ᵐ[μ] F ∘ forget := by
  have hσ : (inferInstance : MeasurableSpace (RegCoeffField d)).comap forget =
      instMeasurableSpaceShell (d := d) := comap_forgetShell
  have hm := Eq.mpr (congrArg (fun m ↦ @StronglyMeasurable _ _ _ m (hf.mk f)) hσ)
    hf.stronglyMeasurable_mk
  obtain ⟨F, hF, hEq⟩ := hm.exists_eq_measurable_comp
  exact ⟨F, hF, hf.ae_eq_mk.trans (EventuallyEq.of_eq hEq)⟩

private theorem forget_translate (z : Vec d) (j : Shell d) :
    forget (j.translate z) = z +ᵥ forget j := by
  apply RegCoeffField.ext
  intro x
  rfl

section Transport

variable {μ : Measure (Shell d)} {ρ : Measure (RegCoeffField d)}

private theorem measurePreserving_translate (h : MeasurePreserving (forget (d := d)) μ ρ)
    [VAddInvariantMeasure (Vec d) (RegCoeffField d) ρ] (z : Vec d) :
    MeasurePreserving (Shell.translate z) μ μ := by
  have hm : Measurable (Shell.translate z) :=
    measurable_to_shell fun x ↦ measurable_shell_eval (x + z)
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [← comap_forgetShell] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hz : MeasurePreserving (fun a : RegCoeffField d ↦ z +ᵥ a) ρ ρ :=
    measurePreserving_const_vadd z
  rw [Measure.map_apply hm (h.measurable ht)]
  change μ ((forget ∘ Shell.translate z) ⁻¹' t) = μ (forget ⁻¹' t)
  simp_rw [show forget ∘ Shell.translate z = (z +ᵥ ·) ∘ forget from funext (forget_translate z)]
  rw [Set.preimage_comp, ← Measure.map_apply h.measurable (hz.measurable ht), h.map_eq,
    ← Measure.map_apply hz.measurable ht, hz.map_eq, ← Measure.map_apply h.measurable ht,
    h.map_eq]

/-- Every square-integrable shell observable has an L² representative on regular fields. -/
private theorem exists_regularL2 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (h : MeasurePreserving (forget (d := d)) μ ρ) {f : Shell d → E} (hf : MemLp f 2 μ) :
    ∃ F : Lp E 2 ρ, f =ᵐ[μ] F ∘ forget := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨F, hF, hEq⟩ := exists_comp_forget hf.aestronglyMeasurable
  have hmem : MemLp F 2 ρ := by
    rw [← h.map_eq, memLp_map_measure_iff hF.aestronglyMeasurable h.measurable.aemeasurable]
    exact hf.ae_eq hEq
  exact ⟨hmem.toLp F, hEq.trans (h.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp).symm⟩

private theorem coe_vectorL2Coord (q : VectorL2 d ρ) (i : Fin d) :
    (vectorL2Coord (d := d) (μ := ρ) i q : RegCoeffField d → ℝ) =ᵐ[ρ] fun a ↦ q a i := by
  let L : HilbertVec d →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin d ↦ ℝ) i
  change (L.compLpL 2 ρ q : RegCoeffField d → ℝ) =ᵐ[ρ] fun a ↦ L (q a)
  exact L.coeFn_compLpL q

/-- Fixed shifts preserve a.e. equality, so the two difference quotients represent
the same L² error under the pullback. -/
private theorem hasGradient_iff (h : MeasurePreserving (forget (d := d)) μ ρ)
    [VAddInvariantMeasure (Vec d) (RegCoeffField d) ρ]
    {f : Shell d → ℝ} {g : Shell d → Vec d} {φ : ScalarL2 ρ} {q : VectorL2 d ρ}
    (hf : f =ᵐ[μ] φ ∘ forget) (hg : (fun j ↦ HilbertVec.ofVec (g j)) =ᵐ[μ] q ∘ forget) :
    HasGradient μ f g ↔ HasHorizontalGradient φ q := by
  have hfm : MemLp f 2 μ := ((Lp.memLp φ).comp_measurePreserving h).ae_eq hf.symm
  have hgm : MemLp (fun j ↦ HilbertVec.ofVec (g j)) 2 μ :=
    ((Lp.memLp q).comp_measurePreserving h).ae_eq hg.symm
  have hzero : koopman (μ := ρ) (0 : Vec d) φ = φ := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving φ (measurePreserving_const_vadd (μ := ρ) (0 : Vec d))).mono
      fun a ha ↦ ha.trans (congrArg (fun b ↦ φ b) (zero_vadd (Vec d) a))
  have hlimit (i : Fin d) :
      HasDerivAt (fun t : ℝ ↦ koopman (μ := ρ) (t • (Pi.single i 1 : Vec d)) φ)
        (vectorL2Coord i q) 0 ↔
      Tendsto (fun t : ℝ ↦ eLpNorm
        (fun j ↦ t⁻¹ * (f (j.translate (t • Pi.single i 1)) - f j) - g j i) 2 μ)
        (𝓝[≠] 0) (𝓝 0) := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_edist_tendsto_0]
    simp only [zero_add, zero_smul, hzero]
    apply eq_iff_iff.mp
    refine congrArg (fun k : ℝ → ℝ≥0∞ ↦ Tendsto k (𝓝[≠] 0) (𝓝 0)) ?_
    funext t
    let z : Vec d := t • Pi.single i 1
    let w : ScalarL2 ρ := t⁻¹ • (koopman z φ - φ)
    let v : ScalarL2 ρ := vectorL2Coord i q
    change edist w v = _
    have hw : w =ᵐ[ρ] fun a ↦ t⁻¹ * (φ (z +ᵥ a) - φ a) := by
      filter_upwards [Lp.coeFn_smul t⁻¹ (koopman z φ - φ), Lp.coeFn_sub (koopman z φ) φ,
        Lp.coeFn_compMeasurePreserving φ (measurePreserving_const_vadd (μ := ρ) z)]
        with a hs hd hk
      rw [hs]
      change t⁻¹ * (koopman z φ - φ) a = _
      rw [hd]
      change t⁻¹ * (koopman z φ a - φ a) = _
      rw [show koopman z φ a = φ (z +ᵥ a) from hk]
    have ha : AEStronglyMeasurable (fun a ↦ w a - v a) ρ :=
      (Lp.aestronglyMeasurable w).sub (Lp.aestronglyMeasurable v)
    rw [Lp.edist_def]
    change eLpNorm (fun a ↦ w a - v a) 2 ρ = _
    rw [← eLpNorm_comp_measurePreserving ha h]
    apply eLpNorm_congr_ae
    filter_upwards [h.quasiMeasurePreserving.ae_eq_comp hw,
      h.quasiMeasurePreserving.ae_eq_comp (coe_vectorL2Coord q i),
      (measurePreserving_translate h z).quasiMeasurePreserving.ae_eq_comp hf, hf, hg]
      with j h1 h2 h3 h4 h5
    change w (forget j) - v (forget j) =
      t⁻¹ * (f (j.translate z) - f j) - g j i
    rw [show w (forget j) = t⁻¹ * (φ (z +ᵥ forget j) - φ (forget j)) from h1,
      show v (forget j) = q (forget j) i from h2]
    rw [show f (j.translate z) = φ (z +ᵥ forget j) from
      h3.trans (congrArg (fun a ↦ φ a) (forget_translate z j)),
      show f j = φ (forget j) from h4, show g j i = q (forget j) i from
        congrArg (fun a : HilbertVec d ↦ a i) h5]
  exact ⟨fun hG i ↦ (hlimit i).2 (hG.2 i).2,
    fun hG ↦ ⟨hfm, fun i ↦ ⟨hgm.eval_piLp i, (hlimit i).1 (hG i)⟩⟩⟩

private theorem inner_eq_integral_forget (h : MeasurePreserving (forget (d := d)) μ ρ)
    (q Q : VectorL2 d ρ) :
    inner ℝ q Q = ∫ j, inner ℝ (q (forget j)) (Q (forget j)) ∂μ := by
  rw [L2.inner_def]
  let ψ : RegCoeffField d → ℝ := fun a ↦ inner ℝ (q a) (Q a)
  change (∫ a, ψ a ∂ρ) = ∫ j, ψ (forget j) ∂μ
  rw [← h.map_eq, integral_map h.measurable.aemeasurable]
  rw [h.map_eq]
  exact (Lp.aestronglyMeasurable q).inner (Lp.aestronglyMeasurable Q)

end Transport

/-! ### Transport of the model law -/

private theorem c2Norm_le (j : Shell d) :
    c2Norm j ≤ ENNReal.ofReal (ShellField.j2Observable d (shellEquiv j)) := by
  let K := shellEquiv j
  have hmem {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
      x ∈ Homogenization.openCubeSet (Homogenization.originCube d 0) := by
    rw [Homogenization.mem_openCubeSet_originCube_iff]
    simpa [cube, abs_lt] using hx
  rw [c2Norm, ShellField.j2Observable,
    ENNReal.ofReal_add (add_nonneg (ShellField.unitCubeValueNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (ShellField.unitCubeDerivNorm_nonneg _)))
      (mul_nonneg (Nat.cast_nonneg _) (ShellField.unitCubeSecondDerivNorm_nonneg _)),
    ENNReal.ofReal_add (ShellField.unitCubeValueNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (ShellField.unitCubeDerivNorm_nonneg _)),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine add_le_add (add_le_add ?_ (mul_le_mul_right ?_ _)) (mul_le_mul_right ?_ _)
  · exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal
      (ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm K ⟨x, hmem hx⟩)
  · refine iSup₂_le fun x hx ↦ iSup_le fun v ↦ ENNReal.ofReal_le_ofReal ?_
    exact (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm (K.deriv x) v.1 v.2).trans
      (Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_deriv_le_unitCubeDerivNorm K (hmem hx))
  · refine iSup₂_le fun x hx ↦ iSup_le fun u ↦ iSup_le fun v ↦ ENNReal.ofReal_le_ofReal ?_
    exact ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm (K.secondDeriv x u.1) v.1 v.2).trans
      (ShellField.matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm (K.secondDeriv x) u.1 u.2)).trans
      (Algsuperdiff.Section3.Provider.Stream.matrixSecondDerivativeNorm_secondDeriv_le_unitCubeSecondDerivNorm
        K (hmem hx))

/-- The library's law on the compact sample space. -/
def compactLaw (L : ProbabilityMeasure (ℤ → ShellField d)) : Measure (Env d) :=
  L.toMeasure.map envEquiv.symm

private theorem compactLaw_map (L : ProbabilityMeasure (ℤ → ShellField d)) :
    (compactLaw L).map envEquiv = L.toMeasure := by
  unfold compactLaw
  rw [Measure.map_map envEquiv.measurable envEquiv.symm.measurable]
  rw [show (envEquiv (d := d)) ∘ envEquiv.symm = id from funext fun x ↦ envEquiv.apply_symm_apply x,
    Measure.map_id]

private theorem compactLaw_apply (L : ProbabilityMeasure (ℤ → ShellField d)) (s : Set (Env d)) :
    compactLaw L s = L.toMeasure (envEquiv.symm ⁻¹' s) :=
  MeasurableEquiv.map_apply _ _

private theorem map_transport (L : ProbabilityMeasure (ℤ → ShellField d))
    {F G : (ℤ → ShellField d) → ShellField d} (hF : Measurable F) (hG : Measurable G)
    (h : L.toMeasure.map F = L.toMeasure.map G) :
    (compactLaw L).map (fun ω ↦ shellEquiv.symm (F (envEquiv ω))) =
      (compactLaw L).map (fun ω ↦ shellEquiv.symm (G (envEquiv ω))) := by
  have e {H : (ℤ → ShellField d) → ShellField d} (hH : Measurable H) :
      (compactLaw L).map (fun ω ↦ shellEquiv.symm (H (envEquiv ω))) =
        (L.toMeasure.map H).map shellEquiv.symm := by
    rw [← compactLaw_map L, Measure.map_map hH envEquiv.measurable,
      Measure.map_map shellEquiv.symm.measurable (hH.comp envEquiv.measurable)]
    rfl
  rw [e hF, e hG, h]

private theorem map_transport_seq (L : ProbabilityMeasure (ℤ → ShellField d))
    {F : (ℤ → ShellField d) → ℤ → ShellField d} (hF : Measurable F)
    (h : L.toMeasure.map F = L.toMeasure) :
    (compactLaw L).map (fun ω ↦ envEquiv.symm (F (envEquiv ω))) =
      (compactLaw L).map (fun ω ↦ ω) := by
  have e {H : (ℤ → ShellField d) → ℤ → ShellField d} (hH : Measurable H) :
      (compactLaw L).map (fun ω ↦ envEquiv.symm (H (envEquiv ω))) =
        (L.toMeasure.map H).map envEquiv.symm := by
    rw [← compactLaw_map L, Measure.map_map hH envEquiv.measurable,
      Measure.map_map envEquiv.symm.measurable (hH.comp envEquiv.measurable)]
    rfl
  rw [e hF, h]
  exact (Measure.map_id (μ := compactLaw L)).symm

private theorem forget_mp (L : ProbabilityMeasure (ℤ → ShellField d)) :
    MeasurePreserving (forget (d := d)) ((compactLaw L).map fun ω ↦ ω 0)
      (ShellField.zeroShellRegLaw L).toMeasure := by
  refine ⟨measurable_forget, ?_⟩
  have h0 : Measurable (fun ω : Env d ↦ ω 0) := measurable_pi_apply (0 : ℤ)
  have h0' : Measurable (fun F : ℤ → ShellField d ↦ F 0) := measurable_pi_apply (0 : ℤ)
  rw [ShellField.zeroShellRegLaw_toMeasure_eq_map_forgetShell, Measure.map_map measurable_forget h0]
  change _ = (L.toMeasure.map fun F : ℤ → ShellField d ↦ F 0).map ShellField.forgetShell
  rw [← compactLaw_map L, Measure.map_map h0' envEquiv.measurable,
    Measure.map_map ShellField.measurable_forgetShell (h0'.comp envEquiv.measurable)]
  rfl

private theorem rev_normalization (M : ABKModel d) (e : Vec d) (he : vnorm e = 1) :
    ∃ g : Shell d → Vec d,
      IsPotentialPart ((compactLaw M.P).map fun ω ↦ ω 0) (fun j ↦ j 0 *ᵥ e) g ∧
        ∫ ω, vnorm (g (ω 0)) ^ 2 ∂(compactLaw M.P) =
          Algsuperdiff.Section3.Disorder.cstar M * Real.log 3 := by
  have hc := (Algsuperdiff.Section3.Disorder.cstar_characterization M).2.1 ⟨e, he⟩
  let μ : Measure (Shell d) := (compactLaw M.P).map fun ω ↦ ω 0
  let L := M.P
  let ρ := (ShellField.zeroShellRegLaw L).toMeasure
  let hs := ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary L M.J1.stationary
  let := ShellField.zeroShellRegLaw_vaddInvariant L hs
  have hm : MeasurePreserving (forget (d := d)) μ ρ := forget_mp L
  let hmem := ShellField.memLp_originForcing_of_j2_tail L M.J2.gaussian_tail e he
  let F : VectorL2 d ρ := ShellField.zeroShellForcingL2 L e hmem
  let q : VectorL2 d ρ := stationaryPotentialProjection F
  have hqmem : q ∈ closure (horizontalGradientRange (μ := ρ) (d := d) : Set (VectorL2 d ρ)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact stationaryPotentialProjection_mem F
  obtain ⟨Q, hQ, hlim⟩ := mem_closure_iff_seq_limit.mp hqmem
  choose φ hφ using hQ
  have hF : F ∘ forget =ᵐ[μ] fun j ↦ HilbertVec.ofVec (j 0 *ᵥ e) :=
    hm.quasiMeasurePreserving.ae_eq_comp (ShellField.coeFn_zeroShellForcingL2 L e hmem)
  have toV (W : VectorL2 d ρ) :
      (fun j ↦ HilbertVec.ofVec ((W (forget j)).toVec)) =ᵐ[μ] W ∘ forget :=
    .of_forall fun j ↦ HilbertVec.ofVec_toVec _
  let g : Shell d → Vec d := fun j ↦ (q (forget j)).toVec
  refine ⟨g, ⟨⟨fun n ↦ φ n ∘ forget, fun n j ↦ (Q n (forget j)).toVec, fun n ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
  · exact (hasGradient_iff hm .rfl (toV (Q n))).2 (hφ n)
  · exact ((Lp.memLp q).comp_measurePreserving hm).eval_piLp i
  · have h1 : Tendsto (fun n ↦ vectorL2Coord (μ := ρ) i (Q n)) atTop (𝓝 (vectorL2Coord i q)) :=
      ((vectorL2Coord (μ := ρ) i).continuous.tendsto q).comp hlim
    rw [tendsto_iff_edist_tendsto_0] at h1
    refine h1.congr fun n ↦ ?_
    rw [Lp.edist_def]
    have ha : AEStronglyMeasurable (fun a ↦ vectorL2Coord (μ := ρ) i (Q n) a - vectorL2Coord (μ := ρ) i q a) ρ :=
      (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
    change eLpNorm (fun a ↦ vectorL2Coord (μ := ρ) i (Q n) a - vectorL2Coord (μ := ρ) i q a) 2 ρ = _
    rw [← eLpNorm_comp_measurePreserving ha hm]
    apply eLpNorm_congr_ae
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (coe_vectorL2Coord (Q n) i),
      hm.quasiMeasurePreserving.ae_eq_comp (coe_vectorL2Coord q i)] with j h1 h2
    exact congrArg₂ (· - ·) h1 h2
  · intro f G hfG
    obtain ⟨ψ, hψ⟩ := exists_regularL2 hm hfG.1
    obtain ⟨W, hW⟩ := exists_regularL2 hm
      (MemLp.of_eval_piLp (f := fun j ↦ HilbertVec.ofVec (G j)) fun i ↦ (hfG.2 i).1)
    have hWr : HasHorizontalGradient ψ W := (hasGradient_iff hm hψ hW).1 hfG
    have hWm : W ∈ stationaryPotentialSubspace (μ := ρ) (d := d) :=
      Submodule.le_topologicalClosure _ ⟨ψ, hWr⟩
    have h0 : inner ℝ (F - q) W = 0 :=
      (Submodule.mem_orthogonal' _ _).1 (sub_stationaryPotentialProjection_mem_orthogonal F) W hWm
    rw [inner_eq_integral_forget hm] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub F q), hF, hW] with j hj h1 h2
    rw [show (F - q) (forget j) = F (forget j) - q (forget j) from hj,
      show F (forget j) = HilbertVec.ofVec (j 0 *ᵥ e) from h1,
      show W (forget j) = HilbertVec.ofVec (G j) from h2.symm, HilbertVec.inner_def]
    rfl
  · rw [← hc]
    change _ = ‖-stationaryPotentialProjection F‖ ^ 2
    rw [norm_neg]
    change _ = ‖q‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_forget hm]
    have hmeas : AEStronglyMeasurable (fun j ↦ vnorm (g j) ^ 2) μ := by
      have hg := ((Lp.memLp q).comp_measurePreserving hm).aestronglyMeasurable
      exact hg.norm.pow 2
    refine (integral_map (μ := compactLaw M.P) (φ := fun ω : Env d ↦ ω 0)
      (measurable_pi_apply 0).aemeasurable hmeas).symm.trans ?_
    refine integral_congr_ae (.of_forall fun j ↦ ?_)
    exact (real_inner_self_eq_norm_sq (q (forget j))).symm

theorem rev_isShellModel (M : ABKModel d) {γ cstar : ℝ}
    (hM : AnomalousScaling.IsShellModel M γ cstar) : IsShellModel (compactLaw M.P) γ cstar := by
  obtain ⟨hγ, hcs, hrange⟩ := hM
  have h0' : Measurable (fun F : ℤ → ShellField d ↦ F 0) := measurable_pi_apply (0 : ℤ)
  have hE {H : (ℤ → ShellField d) → ShellField d} (hH : Measurable H) :
      Measurable fun ω : Env d ↦ shellEquiv.symm (H (envEquiv ω)) :=
    shellEquiv.symm.measurable.comp (hH.comp envEquiv.measurable)
  have hmar (k : ℤ) : M.P.toMeasure.map (fun F ↦ F k) =
      M.P.toMeasure.map (fun F ↦ ShellField.triadicScale M.gamma k (F 0)) := by
    have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)
    refine h.trans ?_
    exact Measure.map_map (ShellField.measurable_triadicScale _ _) h0'
  exact
  { isProbabilityMeasure := by
      unfold compactLaw
      exact (Measure.isProbabilityMeasure_map_iff envEquiv.symm.measurable.aemeasurable).2 inferInstance
    indep := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S A hA
      have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 M.shellPrefix.independent) S
        (sets := fun k ↦ shellEquiv.symm ⁻¹' A k) fun k hk ↦ shellEquiv.symm.measurable (hA k hk)
      simp only [compactLaw_apply, Set.preimage_iInter]
      exact h
    scaling := by
      intro k
      have hts := (ShellField.measurable_triadicScale (d := d) M.gamma k).comp h0'
      have h := sameLaw_of_map_eq (hE (measurable_pi_apply k)) (hE hts)
        (map_transport M.P (measurable_pi_apply k) hts (hmar k))
      refine h.trans ?_
      subst hγ
      rw [zpow_neg]
      rfl
    mean_zero := by
      intro x i k
      have hI : Integrable (fun ω : Env d ↦ ω 0 x) (compactLaw M.P) := by
        unfold compactLaw
        rw [integrable_map_equiv]
        exact M.J1.integrable x
      have hZ : (∫ ω : Env d, ω 0 x ∂(compactLaw M.P)) = 0 := by
        unfold compactLaw
        rw [integral_map_equiv]
        exact M.J1.mean_zero x
      have hrow (i : Fin d) : Integrable (fun ω : Env d ↦ ω 0 x i) (compactLaw M.P) := hI.eval i
      have hent (i k : Fin d) : Integrable (fun ω : Env d ↦ ω 0 x i k) (compactLaw M.P) := (hrow i).eval k
      refine ⟨hent i k, ?_⟩
      have h1 := eval_integral (μ := compactLaw M.P) (f := fun ω : Env d ↦ fun i k ↦ ω 0 x i k)
        (fun i ↦ hrow i) i
      have h2 := (eval_integral (μ := compactLaw M.P) (f := fun ω : Env d ↦ fun k ↦ ω 0 x i k)
        (fun k ↦ hent i k) k)
      exact h2.symm.trans ((congrFun h1 k).symm.trans (congrFun (congrFun hZ i) k))
    stationary := by
      intro y
      have ht := (ShellField.measurable_translate (d := d) y).comp h0'
      have h : M.P.toMeasure.map (fun F : ℤ → ShellField d ↦ ShellField.translate y (F 0)) =
          M.P.toMeasure.map (fun F : ℤ → ShellField d ↦ F 0) :=
        (Measure.map_map (ShellField.measurable_translate y) h0').symm.trans (M.J1.stationary y)
      exact sameLaw_of_map_eq (hE ht) (hE h0') (map_transport M.P ht h0' h)
    range_dependence := by
      intro U U' hU hU' h
      have hpre (V : Set (Vec d)) (t : Set (Env d))
          (ht : MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance] t) :
          MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x)
            inferInstance] (envEquiv.symm ⁻¹' t) := by
        have h' : MeasurableSpace.comap envEquiv.symm (⨆ x ∈ V, MeasurableSpace.comap
            (fun ω : Env d ↦ ω 0 x) inferInstance) =
            ⨆ x ∈ V, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance := by
          simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          rfl
        rw [← h']
        exact ⟨t, ht, rfl⟩
      rw [Indep_iff]
      intro t₁ t₂ h₁ h₂
      simp only [compactLaw_apply, Set.preimage_inter]
      exact (Indep_iff _ _ _).1 (hrange U U' hU hU' h) _ _ (hpre U t₁ h₁) (hpre U' t₂ h₂)
    tail := by
      intro t ht
      rw [compactLaw_apply, neg_eq_neg_one_mul, ← neg_eq_neg_one_mul]
      refine (measure_mono fun F hF ↦ ?_).trans (M.J2.gaussian_tail t ht)
      have h1 : ENNReal.ofReal t < c2Norm (envEquiv.symm F 0) := hF
      have h2 := h1.trans_le (c2Norm_le (envEquiv.symm F 0))
      rw [show shellEquiv (envEquiv.symm F 0) = F 0 from shellEquiv.apply_symm_apply (F 0)] at h2
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h2
    symm := by
      intro R hR
      have hm := ShellField.measurable_rotateSequence R hR
      have h := sameLawSeq_of_map_eq (envEquiv.symm.measurable.comp (hm.comp envEquiv.measurable))
        measurable_id (map_transport_seq M.P hm
          (congrArg ProbabilityMeasure.toMeasure (M.J3.hyperoctahedral R hR)))
      exact h
    neg := by
      have hm := ShellField.measurable_negateSequence (d := d)
      have h := sameLawSeq_of_map_eq (envEquiv.symm.measurable.comp (hm.comp envEquiv.measurable))
        measurable_id (map_transport_seq M.P hm
          (congrArg ProbabilityMeasure.toMeasure M.J3.negation))
      refine Eq.trans ?_ h
      congr 1
      funext ω k x
      exact (ShellField.negate_apply (shellEquiv (ω k)) x).symm
    normalization := by
      intro ξ hξ
      rw [← hcs]
      exact rev_normalization M ξ hξ }

theorem rev_isRotationInvariant (M : ABKModel d) (hM : AnomalousScaling.IsRotationInvariant M) :
    IsRotationInvariant (compactLaw M.P) := by
  intro R hR
  have h0' : Measurable (fun F : ℤ → ShellField d ↦ F 0) := measurable_pi_apply (0 : ℤ)
  have hc := (measurable_conjShell_transpose R).comp h0'
  have hE {H : (ℤ → ShellField d) → ShellField d} (hH : Measurable H) :
      Measurable fun ω : Env d ↦ shellEquiv.symm (H (envEquiv ω)) :=
    shellEquiv.symm.measurable.comp (hH.comp envEquiv.measurable)
  have h : M.P.toMeasure.map (fun F : ℤ → ShellField d ↦
      AnomalousScaling.conjShell (Homogenization.matTranspose R) (F 0)) =
      M.P.toMeasure.map (fun F : ℤ → ShellField d ↦ F 0) :=
    (Measure.map_map (measurable_conjShell_transpose R) h0').symm.trans (hM R hR)
  refine Eq.trans ?_ (sameLaw_of_map_eq (hE hc) (hE h0') (map_transport M.P hc h0' h))
  rfl

/-- Existence of a rotation-invariant compact shell model. -/
theorem exists_isShellModel (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
      ∃ P : MeasureTheory.Measure (Env d), IsShellModel P γ cstar ∧ IsRotationInvariant P := by
  obtain ⟨c0, h0, h1, H⟩ := IntermittentField.NonVacuity.exists_shellModel_isRotationInvariant d hd
  refine ⟨c0, h0, h1, fun cs hcs hcs' γ hγ hγ' ↦ ?_⟩
  obtain ⟨M, -, hM, hR⟩ := H cs hcs hcs' γ hγ hγ' 1 one_pos
  exact ⟨_, Bridge.rev_isShellModel M hM, Bridge.rev_isRotationInvariant M hR⟩

end Bridge
end
end IntermittencyChallenge
end
