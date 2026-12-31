module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.Law
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace ENNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

namespace Bridge

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Algsuperdiff.Section3 (ABKModel)

variable {P : Measure (Env d)} {γ cstar ν : ℝ}

/-! ### B3. Assumption 2.1 (v): the potential projection -/

open Homogenization (RegCoeffField HilbertVec)
open Algsuperdiff.Probability.Stationary

private abbrev forget (j : Shell d) : RegCoeffField d := ShellField.forgetShell (shellEquiv j)

private theorem measurable_forget : Measurable (forget (d := d)) :=
  ShellField.measurable_forgetShell.comp shellEquiv.measurable

/-- The map of `𝒥` to the library's `RegCoeffField d` generates the σ-algebra of `𝒥`. -/
theorem comap_forgetShell : MeasurableSpace.comap (fun j : Shell d ↦ ShellField.forgetShell (shellEquiv j))
    inferInstance = instMeasurableSpaceShell (d := d) := by
  refine le_antisymm measurable_forget.comap_le ?_
  change MeasurableSpace.comap Shell.toFun MeasurableSpace.pi ≤ _
  rw [← show RegCoeffField.toFun ∘ forget = (Shell.toFun (d := d)) from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Homogenization.pointwiseSigmaR_le d)

/-- The law of `𝐣_0` on `𝒥`, pushed forward, is the library's regular-field law. -/
theorem measurePreserving_forgetShell (hP : IsShellModel P γ cstar) :
    MeasurePreserving (fun j : Shell d ↦ ShellField.forgetShell (shellEquiv j))
      (P.map fun ω ↦ ω 0) (ShellField.zeroShellRegLaw (libLaw hP)).toMeasure := by
  refine ⟨measurable_forget, ?_⟩
  rw [ShellField.zeroShellRegLaw_toMeasure_eq_map_forgetShell,
    ← ShellField.shellMarginalLaw_zero, toMeasure_shellMarginalLaw]
  change (P.map (fun ω : Env d ↦ ω 0)).map forget =
    (P.map (fun ω : Env d ↦ shellEquiv (ω 0))).map ShellField.forgetShell
  have h0 : Measurable (fun ω : Env d ↦ ω 0) := measurable_pi_apply (0 : ℤ)
  exact (Measure.map_map measurable_forget h0).trans
    (Measure.map_map ShellField.measurable_forgetShell (shellEquiv.measurable.comp h0)).symm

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

/-- Every function measurable on `𝒥` is a function of the regular field. -/
theorem exists_comp_forgetShell {f : Shell d → ℝ} {μ : Measure (Shell d)}
    (hf : AEStronglyMeasurable f μ) : ∃ F : Homogenization.RegCoeffField d → ℝ, Measurable F ∧
      f =ᵐ[μ] fun j ↦ F (ShellField.forgetShell (shellEquiv j)) := by
  obtain ⟨F, hF, hEq⟩ := exists_comp_forget hf
  exact ⟨F, hF.measurable, hEq⟩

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

private theorem eLpNorm_hilbertVec_le_sum {f : RegCoeffField d → HilbertVec d}
    (hf : MemLp f 2 ρ) :
    eLpNorm f 2 ρ ≤ ∑ i : Fin d, eLpNorm (fun a ↦ f a i) 2 ρ := by
  classical
  let L (i : Fin d) : ℝ →L[ℝ] HilbertVec d :=
    (HilbertVec.ofVecL d).comp (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i)
  let s (i : Fin d) (a : RegCoeffField d) : HilbertVec d := L i (f a i)
  have heq : f = ∑ i, s i := by
    funext a
    rw [Finset.sum_apply]
    change f a = ∑ i, HilbertVec.ofVecL d (Pi.single i (f a i))
    rw [← map_sum]
    exact congrArg (HilbertVec.ofVecL d) (by ext i; simp)
  calc
    eLpNorm f 2 ρ = eLpNorm (∑ i, s i) 2 ρ := by rw [heq]
    _ ≤ ∑ i, eLpNorm (s i) 2 ρ := eLpNorm_sum_le (by norm_num)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := (hf.eval_piLp i).aestronglyMeasurable
      refine eLpNorm_congr_enorm_ae ((L i).continuous.comp_aestronglyMeasurable hc)
        hc (.of_forall fun a ↦ ?_)
      change (↑‖PiLp.single 2 (β := fun _ : Fin d ↦ ℝ) i (f a i)‖₊ : ℝ≥0∞) = ↑‖f a i‖₊
      rw [PiLp.nnnorm_single]

/-- Coordinatewise convergence of the shell representatives implies convergence of their
regular-field L² classes. -/
private theorem tendsto_regularL2 (h : MeasurePreserving (forget (d := d)) μ ρ)
    {g : Shell d → Vec d} {G : ℕ → Shell d → Vec d}
    {q : VectorL2 d ρ} {Q : ℕ → VectorL2 d ρ}
    (hg : (fun j ↦ HilbertVec.ofVec (g j)) =ᵐ[μ] q ∘ forget)
    (hG : ∀ n, (fun j ↦ HilbertVec.ofVec (G n j)) =ᵐ[μ] Q n ∘ forget)
    (hlim : ∀ i, Tendsto (fun n ↦ eLpNorm (fun j ↦ G n j i - g j i) 2 μ) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 q) := by
  rw [tendsto_iff_edist_tendsto_0]
  have hsum : Tendsto (fun n ↦ ∑ i : Fin d, eLpNorm (fun j ↦ G n j i - g j i) 2 μ)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦ hlim i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun n ↦ ?_
  rw [Lp.edist_def]
  refine (eLpNorm_hilbertVec_le_sum ((Lp.memLp (Q n)).sub (Lp.memLp q))).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : AEStronglyMeasurable (fun a ↦ Q n a i - q a i) ρ :=
    ((Lp.memLp (Q n)).eval_piLp i).aestronglyMeasurable.sub
      ((Lp.memLp q).eval_piLp i).aestronglyMeasurable
  rw [show (fun a ↦ ((Q n : RegCoeffField d → HilbertVec d) - q) a i) =
    (fun a ↦ Q n a i - q a i) from rfl, ← eLpNorm_comp_measurePreserving hi h]
  apply eLpNorm_congr_ae
  filter_upwards [hG n, hg] with j h1 h2
  exact congrArg₂ (· - ·)
    (congrArg (fun a : HilbertVec d ↦ a i) h1.symm)
    (congrArg (fun a : HilbertVec d ↦ a i) h2.symm)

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

/-- `E |Π_pot(𝐣_0(0) ξ)|² = c* log 3` for the library's projection. -/
theorem norm_corrector_sq (hP : IsShellModel P γ cstar) (e : Homogenization.Vec d)
    (he : Homogenization.Book.Ch02.vecNorm e = 1) :
    ‖ShellField.zeroShellPotentialCorrector (libLaw hP)
        (ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary (libLaw hP)
          (libLaw_J1 hP).stationary) e
        (ShellField.memLp_originForcing_of_j2_tail (libLaw hP) (libLaw_J2 hP).gaussian_tail e he)‖ ^ 2 =
      cstar * Real.log 3 := by
  let μ : Measure (Shell d) := P.map fun ω ↦ ω 0
  let L := libLaw hP
  let ρ := (ShellField.zeroShellRegLaw L).toMeasure
  let hs := ShellField.zeroShellRegLaw_stationary_of_zeroShellLaw_stationary L
    (libLaw_J1 hP).stationary
  let := ShellField.zeroShellRegLaw_vaddInvariant L hs
  have hm : MeasurePreserving (forget (d := d)) μ ρ := measurePreserving_forgetShell hP
  let hmem := ShellField.memLp_originForcing_of_j2_tail L (libLaw_J2 hP).gaussian_tail e he
  let F : VectorL2 d ρ := ShellField.zeroShellForcingL2 L e hmem
  obtain ⟨g, ⟨⟨f, G, hgrad, hconv⟩, hortho⟩, hnorm⟩ := hP.normalization e he
  obtain ⟨q, hq⟩ := exists_regularL2 hm
    (MemLp.of_eval_piLp (f := fun j ↦ HilbertVec.ofVec (g j)) fun i ↦ (hconv i).1)
  choose φ hφ using fun n ↦ exists_regularL2 hm (hgrad n).1
  choose Q hQ using fun n ↦ exists_regularL2 hm
    (MemLp.of_eval_piLp (f := fun j ↦ HilbertVec.ofVec (G n j)) fun i ↦ ((hgrad n).2 i).1)
  have hpot : q ∈ stationaryPotentialSubspace (μ := ρ) (d := d) := by
    apply mem_closure_of_tendsto (tendsto_regularL2 hm hq hQ fun i ↦ (hconv i).2)
    exact .of_forall fun n ↦ ⟨φ n, (hasGradient_iff hm (hφ n) (hQ n)).1 (hgrad n)⟩
  have hF : F ∘ forget =ᵐ[μ] fun j ↦ HilbertVec.ofVec (j 0 *ᵥ e) :=
    hm.quasiMeasurePreserving.ae_eq_comp (ShellField.coeFn_zeroShellForcingL2 L e hmem)
  have hsol : F - q ∈ stationarySolenoidalSubspace (μ := ρ) (d := d) := by
    rw [stationarySolenoidalSubspace, stationaryPotentialSubspace, Submodule.orthogonal_closure,
      Submodule.mem_orthogonal']
    rintro W ⟨ψ, hψ⟩
    let V : Shell d → Vec d := fun j ↦ (W (forget j)).toVec
    have hV : (fun j ↦ HilbertVec.ofVec (V j)) =ᵐ[μ] W ∘ forget :=
      .of_forall fun j ↦ HilbertVec.ofVec_toVec _
    have hgradV : HasGradient μ (ψ ∘ forget) V := (hasGradient_iff hm .rfl hV).2 hψ
    rw [inner_eq_integral_forget hm]
    refine (integral_congr_ae ?_).trans (hortho (ψ ∘ forget) V hgradV)
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub F q), hF, hq] with j hj h1 h2
    rw [show (F - q) (forget j) = F (forget j) - q (forget j) from hj,
      show F (forget j) = HilbertVec.ofVec (j 0 *ᵥ e) from h1,
      show q (forget j) = HilbertVec.ofVec (g j) from h2.symm, HilbertVec.inner_def]
    rfl
  have hproj := eq_stationaryPotentialProjection_of_mem_of_sub_mem_orthogonal hpot hsol
  change ‖-stationaryPotentialProjection F‖ ^ 2 = _
  rw [norm_neg, ← hproj, ← real_inner_self_eq_norm_sq, inner_eq_integral_forget hm]
  calc
    (∫ j, inner ℝ (q (forget j)) (q (forget j)) ∂μ) = ∫ j, vnorm (g j) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hq] with j hj
      rw [show q (forget j) = HilbertVec.ofVec (g j) from hj.symm, real_inner_self_eq_norm_sq]
      rfl
    _ = ∫ ω, vnorm (g (ω 0)) ^ 2 ∂P := by
      apply integral_map (measurable_pi_apply 0).aemeasurable
      have hg := ((Lp.memLp q).comp_measurePreserving hm).aestronglyMeasurable.congr hq.symm
      exact hg.norm.pow 2
    _ = _ := hnorm

/-- The library model of a compact law. -/
def toModel (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) : ABKModel d where
  nu := ν
  nu_pos := hν
  gamma := γ
  P := libLaw hP
  shellPrefix := libLaw_prefix hd hγ hP
  J1 := libLaw_J1 hP
  J2 := libLaw_J2 hP
  J3 := libLaw_J3 hP
  J4 := ⟨cstar, hc, fun e ↦ norm_corrector_sq hP e.1 e.2⟩

theorem isShellModel_toModel (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
    (hP : IsShellModel P γ cstar) :
    AnomalousScaling.IsShellModel (toModel hd hγ hc hν hP) γ cstar := by
  refine ⟨rfl, ?_, ?_⟩
  · exact ((Algsuperdiff.Section3.Disorder.cstar_characterization
      (toModel hd hγ hc hν hP)).2.2 cstar hc fun e ↦ norm_corrector_sq hP e.1 e.2).symm
  · intro U U' hU hU' h
    exact libLaw_pointRange hP U U' hU hU' h

end Bridge

end
end IntermittencyChallenge
end
