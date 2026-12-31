module

public import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.SymbolIntegral
public import Mathlib.Analysis.Convolution
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Radial.Young
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.Coordinates
import Homogenization.Sobolev.W1p.GlobalMollifierLp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Compact convolution tests for the Gaussian forcing

Convolution with the reflected profile commutes with the gradient projection.
Smooth approximate identities approximate the forcing in the range of this
convolution, and compactly supported gradients are dense in the potential space.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open EuclideanProjection Filter Homogenization MeasureTheory Riesz
open scoped ENNReal Convolution FourierTransform Topology

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private theorem memLp_vectorConvolution {a : Vec d → ℝ} (ha : Integrable a)
    (u : SpatialVectorL2 d) :
    MemLp (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u : Vec d → HilbertVec d)) 2 volume := by
  have ha₁ := (memLp_one_iff_integrable).2 ha
  exact memLp_iff.2 ((Radial.radial_young_l1_l2 ha₁ (Lp.aestronglyMeasurable u)).trans_lt
    (ENNReal.mul_lt_top ha₁.eLpNorm_lt_top (Lp.memLp u).eLpNorm_lt_top))

private def vectorConvolution {a : Vec d → ℝ} (ha : Integrable a) (u : SpatialVectorL2 d) :
    SpatialVectorL2 d :=
  (memLp_vectorConvolution ha u).toLp _

private theorem ae_vectorConvolution {a : Vec d → ℝ} (ha : Integrable a) (u : SpatialVectorL2 d) :
    vectorConvolution ha u =ᵐ[volume]
      a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u : Vec d → HilbertVec d) :=
  (memLp_vectorConvolution ha u).coeFn_toLp

private def vectorConvolutionCLM {a : Vec d → ℝ} (ha : Integrable a)
    (ham : MemLp a 2 volume) : SpatialVectorL2 d →L[ℝ] SpatialVectorL2 d := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)
  let T : SpatialVectorL2 d →ₗ[ℝ] SpatialVectorL2 d :=
    { toFun := vectorConvolution ha
      map_add' := fun u v => by
        have hconv (w : SpatialVectorL2 d) : ConvolutionExists a (w : Vec d → HilbertVec d) L volume :=
          ConvolutionExists.of_memLp_memLp L ham (Lp.memLp w)
        apply Lp.ext
        filter_upwards [ae_vectorConvolution ha (u + v), ae_vectorConvolution ha u,
          ae_vectorConvolution ha v, Lp.coeFn_add (vectorConvolution ha u) (vectorConvolution ha v)]
          with x h₁ h₂ h₃ h₄
        rw [h₁, h₄]
        change _ = vectorConvolution ha u x + vectorConvolution ha v x
        rw [h₂, h₃, convolution_congr L Filter.EventuallyEq.rfl (Lp.coeFn_add u v),
          (hconv u).distrib_add (hconv v)]
        rfl
      map_smul' := fun r u => by
        apply Lp.ext
        filter_upwards [ae_vectorConvolution ha (r • u), ae_vectorConvolution ha u,
          Lp.coeFn_smul r (vectorConvolution ha u)] with x h₁ h₂ h₃
        change vectorConvolution ha (r • u) x = (r • vectorConvolution ha u) x
        rw [h₁, h₃]
        change _ = r • vectorConvolution ha u x
        rw [h₂, convolution_congr L Filter.EventuallyEq.rfl (Lp.coeFn_smul r u), convolution_smul]
        rfl }
  refine T.mkContinuous (eLpNorm a 1 volume).toReal fun u => ?_
  have h₁ := memLp_one_iff_integrable.2 ha
  change ‖vectorConvolution ha u‖ ≤ _
  rw [vectorConvolution, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top h₁.eLpNorm_ne_top (Lp.eLpNorm_ne_top u))
    (Radial.radial_young_l1_l2 h₁ (Lp.aestronglyMeasurable u))

private theorem ae_fourier_vectorConvolution
    (coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d)
    (hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ))
    {a : Vec d → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) a) (hc : HasCompactSupport a)
    (ha : Integrable a) (ham : MemLp a 2 volume) (u : SpatialVectorL2 d) (i : Fin d) :
    (𝓕 (coord i (vectorConvolution ha u))) =ᵐ[volume]
      fun ξ => (𝓕 (fun x : E d => (a x.ofLp : ℂ))) ξ *
        (𝓕 (coord i u)) ξ := by
  let a' : E d → ℝ := a ∘ WithLp.ofLp
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let m := PiLp.volume_preserving_ofLp (Fin d)
  have hs' : ContDiff ℝ (⊤ : ℕ∞) a' :=
    hs.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff
  obtain ⟨w, hw, hF⟩ := Endpoint.exists_convolutionLp_fourier_ae hs' (hc.comp_homeomorph e)
    (coord i u)
  have h : coord i (vectorConvolution ha u) = w := by
    apply Lp.ext
    have hu := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ))
      (μ := volume) (f := a') Filter.EventuallyEq.rfl (hC i u)
    filter_upwards [hC i (vectorConvolution ha u),
      m.quasiMeasurePreserving.ae_eq_comp (ae_vectorConvolution ha u), hw] with ξ h₁ h₂ h₃
    change vectorConvolution ha u ξ.ofLp =
      (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (u : Vec d → HilbertVec d)) ξ.ofLp at h₂
    rw [h₁, h₂, h₃, hu]
    let B := ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)
    let L := Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
    have hInt : ConvolutionExists a (u : Vec d → HilbertVec d) B volume :=
      ConvolutionExists.of_memLp_memLp B ham (Lp.memLp u)
    change L ((a ⋆[B, volume] (u : Vec d → HilbertVec d)) ξ.ofLp) = _
    rw [convolution_def, ← L.integral_comp_comm (hInt ξ.ofLp), convolution_def,
      ← m.integral_comp e.measurableEmbedding]
    apply integral_congr_ae
    filter_upwards with y
    change (↑(a y.ofLp * u (ξ.ofLp - y.ofLp) i) : ℂ) =
      a y.ofLp • (↑(u (ξ - y).ofLp i) : ℂ)
    rw [Complex.ofReal_mul, Complex.real_smul, WithLp.ofLp_sub]
  rw [h]
  exact hF

private theorem vectorConvolution_project_comm
    (coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d)
    (hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ))
    (hd : 2 ≤ d) {a : Vec d → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) a) (hc : HasCompactSupport a)
    (ha : Integrable a) (ham : MemLp a 2 volume) (u : SpatialVectorL2 d) :
    vectorConvolution ha (euclideanGradientProjection d u) =
      euclideanGradientProjection d (vectorConvolution ha u) := by
  let P := euclideanGradientProjection d
  let A := vectorConvolution ha
  let F (i : Fin d) (v : SpatialVectorL2 d) := 𝓕 (coord i v)
  have he (i : Fin d) : F i (A (P u)) = F i (P (A u)) := by
    apply Lp.ext
    filter_upwards [gaussianProjection_fourier_of_coordinateMap coord hC hd u,
      gaussianProjection_fourier_of_coordinateMap coord hC hd (A u),
      ae_fourier_vectorConvolution coord hC hs hc ha ham (P u) i,
      ae_all_iff.2 (ae_fourier_vectorConvolution coord hC hs hc ha ham u)]
      with ξ h₁ h₂ h₃ h₄
    let m := (𝓕 (fun x : E d => (a x.ofLp : ℂ))) ξ
    change F i (A (P u)) ξ = m * F i (P u) ξ at h₃
    change ∀ j, F j (A u) ξ = m * F j u ξ at h₄
    change F i (A (P u)) ξ = F i (P (A u)) ξ
    rw [h₃, h₁ i, h₂ i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change m * ((euclideanGradientSymbol ξ i j : ℂ) * F j u ξ) =
      (euclideanGradientSymbol ξ i j : ℂ) * F j (A u) ξ
    rw [h₄ j]
    ring
  have hcoords (i : Fin d) : coord i (A (P u)) =
      coord i (P (A u)) :=
    (Lp.fourierTransformₗᵢ (E d) ℂ).injective (he i)
  apply Lp.ext
  suffices hh : ∀ᵐ ξ ∂(volume : Measure (E d)), A (P u) ξ.ofLp = P (A u) ξ.ofLp by
    exact (PiLp.volume_preserving_toLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hh
  filter_upwards [ae_all_iff.2 fun i => hC i (A (P u)),
    ae_all_iff.2 fun i => hC i (P (A u))] with ξ h₁ h₂
  apply PiLp.ext
  intro i
  exact Complex.ofReal_injective ((h₁ i).symm.trans ((congrArg (fun w : ProjectionComplexL2 d =>
    w ξ) (hcoords i)).trans (h₂ i)))

private def testGradient (h : Vec d → ℝ) (x : Vec d) : HilbertVec d :=
  HilbertVec.ofVec (fun i => fderiv ℝ h x (basisVec i))

private theorem continuous_testGradient {h : Vec d → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) : Continuous (testGradient h) :=
  (HilbertVec.ofVecL d).continuous.comp
    (continuous_pi fun i => (hs.continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem hasCompactSupport_testGradient {h : Vec d → ℝ} (hc : HasCompactSupport h) :
    HasCompactSupport (testGradient h) := by
  apply hc.mono'
  intro x hx
  by_contra hn
  have hz : fderiv ℝ h x = 0 := Function.notMem_support.mp
    (fun h => hn (support_fderiv_subset ℝ h))
  exact hx (by simp [testGradient, hz, Pi.zero_def])

private theorem memLp_testGradient {h : Vec d → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    MemLp (testGradient h) 2 volume :=
  (continuous_testGradient hs).memLp_of_hasCompactSupport (hasCompactSupport_testGradient hc)

private def testGradientLp (h : Vec d → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) : SpatialVectorL2 d :=
  (memLp_testGradient hs hc).toLp _

private theorem ae_testGradientLp {h : Vec d → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h)
    (hc : HasCompactSupport h) :
    testGradientLp h hs hc =ᵐ[volume] testGradient h :=
  (memLp_testGradient hs hc).coeFn_toLp

private theorem testGradientLp_zero :
    testGradientLp (fun _ : Vec d => 0) contDiff_const HasCompactSupport.zero = 0 := by
  apply Lp.ext
  filter_upwards [ae_testGradientLp (h := fun _ : Vec d => 0) contDiff_const HasCompactSupport.zero,
    Lp.coeFn_zero (HilbertVec d) 2 (volume : Measure (Vec d))] with x h₁ h₂
  rw [h₁, h₂]
  simp [testGradient, Pi.zero_def]

private theorem testGradientLp_add {f g : Vec d → ℝ}
    (hfs : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    testGradientLp (f + g) (hfs.add hgs) (hfc.add hgc) =
      testGradientLp f hfs hfc + testGradientLp g hgs hgc := by
  apply Lp.ext
  filter_upwards [ae_testGradientLp (h := f + g) (hfs.add hgs) (hfc.add hgc),
    ae_testGradientLp hfs hfc, ae_testGradientLp hgs hgc,
    Lp.coeFn_add (testGradientLp f hfs hfc) (testGradientLp g hgs hgc)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₄]
  change _ = testGradientLp f hfs hfc x + testGradientLp g hgs hgc x
  rw [h₂, h₃]
  apply PiLp.ext
  intro i
  change fderiv ℝ (f + g) x (basisVec i) =
    fderiv ℝ f x (basisVec i) + fderiv ℝ g x (basisVec i)
  rw [fderiv_add (hfs.differentiable (by simp) x) (hgs.differentiable (by simp) x)]
  rfl

private theorem testGradientLp_smul (r : ℝ) {f : Vec d → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    testGradientLp (r • f) (hs.const_smul r) hc.smul_left =
      r • testGradientLp f hs hc := by
  apply Lp.ext
  filter_upwards [ae_testGradientLp (h := r • f) (hs.const_smul r) hc.smul_left,
    ae_testGradientLp hs hc, Lp.coeFn_smul r (testGradientLp f hs hc)] with x h₁ h₂ h₃
  rw [h₁, h₃]
  change _ = r • testGradientLp f hs hc x
  rw [h₂]
  apply PiLp.ext
  intro i
  change fderiv ℝ (r • f) x (basisVec i) = r • fderiv ℝ f x (basisVec i)
  rw [fderiv_const_smul_field]
  rfl

private def compactGradientSubmodule (d : ℕ) : Submodule ℝ (SpatialVectorL2 d) where
  carrier := {u | ∃ (h : Vec d → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h),
    testGradientLp h hs hc = u}
  zero_mem' := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, testGradientLp_zero⟩
  add_mem' := by
    rintro u v ⟨f, hfs, hfc, rfl⟩ ⟨g, hgs, hgc, rfl⟩
    exact ⟨f + g, hfs.add hgs, hfc.add hgc, testGradientLp_add hfs hfc hgs hgc⟩
  smul_mem' := by
    rintro r u ⟨f, hs, hc, rfl⟩
    exact ⟨r • f, hs.const_smul r, hc.smul_left, testGradientLp_smul r hs hc⟩

private theorem dirichletGradient_mem_compactGradientClosure {U : Set (Vec d)}
    (hU : MeasurableSet U) (u : H10Function U) :
    dirichletGradient hU u ∈ (compactGradientSubmodule d).topologicalClosure := by
  let v (n : ℕ) := testGradientLp (u.approx n) (u.approx_smooth n) (u.approx_hasCompactSupport n)
  let g := dirichletGradient hU u
  let coord (i : Fin d) : SpatialVectorL2 d →L[ℝ] Lp ℂ 2 volume := rieszComplexCoordinate i
  have ht (i : Fin d) : Tendsto (fun n => coord i (v n)) atTop (𝓝 (coord i g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have he (n : ℕ) :
        eLpNorm (⇑(coord i (v n)) - ⇑(coord i g)) 2 volume =
        eLpNorm (fun x => fderiv ℝ (u.approx n) x (basisVec i) -
          u.toH1Function.grad x i) 2 (volume.restrict U) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
      apply eLpNorm_congr_norm_ae
      · exact (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
      · apply (aestronglyMeasurable_indicator_iff hU).2
        exact (((u.approx_smooth n).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable.sub (u.toH1Function.gradMemL2 i).aestronglyMeasurable
      filter_upwards [ae_rieszComplexCoordinate i (v n), ae_rieszComplexCoordinate i g,
        ae_testGradientLp (u.approx_smooth n) (u.approx_hasCompactSupport n),
        coe_dirichletGradient hU u] with x h₁ h₂ h₃ h₄
      change v n x = testGradient (u.approx n) x at h₃
      simp only [Pi.sub_apply, coord, h₁, h₂, h₃, g, h₄]
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        change ‖(↑(fderiv ℝ (u.approx n) x (basisVec i)) : ℂ) -
          (↑(u.toH1Function.grad x i) : ℂ)‖ = _
        rw [← Complex.ofReal_sub, Complex.norm_real]
      · have hz : fderiv ℝ (u.approx n) x = 0 := Function.notMem_support.mp
          (fun h => hx (u.approx_support_subset n (support_fderiv_subset ℝ h)))
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        change ‖(↑(fderiv ℝ (u.approx n) x (basisVec i)) : ℂ) - (↑(0 : ℝ) : ℂ)‖ = ‖(0 : ℝ)‖
        simp [hz]
    simpa only [he] using u.tendsto_approx_grad i
  have hv : Tendsto v atTop (𝓝 g) := by
    have hh := (rieszRealVector (d := d) (μ := (volume : Measure (Vec d)))).continuous.continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 ht)
    simpa only [Function.comp_def, coord, rieszRealVector_complexCoordinate] using hh
  exact (compactGradientSubmodule d).isClosed_topologicalClosure.mem_of_tendsto hv
    (Eventually.of_forall fun n => Submodule.le_topologicalClosure _
      ⟨u.approx n, u.approx_smooth n, u.approx_hasCompactSupport n, rfl⟩)

private theorem euclideanGradientSpace_le_compactGradientClosure :
    (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d)) ≤
      (compactGradientSubmodule d).topologicalClosure := by
  apply Submodule.topologicalClosure_minimal
  · apply iSup_le
    intro n
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.2
      intro g hg
      obtain ⟨u, hu⟩ := hg
      rw [← hu]
      exact dirichletGradient_mem_compactGradientClosure _ u
    · exact (compactGradientSubmodule d).isClosed_topologicalClosure
  · exact (compactGradientSubmodule d).isClosed_topologicalClosure

private theorem ae_vectorConvolution_testGradient {a h : Vec d → ℝ}
    (ha : Integrable a) (hs : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h) :
    vectorConvolution ha (testGradientLp h hs hc) =ᵐ[volume]
      testGradient (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) := by
  have hrep := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d))
    (μ := volume) (f := a) Filter.EventuallyEq.rfl (ae_testGradientLp hs hc)
  filter_upwards [ae_vectorConvolution ha (testGradientLp h hs hc)] with x h₁
  rw [h₁, hrep]
  apply PiLp.ext
  intro i
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let V := ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)
  let coordEval := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  have hi : ConvolutionExistsAt a (testGradient h) x V volume :=
    (hasCompactSupport_testGradient hc).convolutionExists_right V ha.locallyIntegrable
      (continuous_testGradient hs) x
  change coordEval ((a ⋆[V, volume] testGradient h) x) = fderiv ℝ (a ⋆[L, volume] h) x (basisVec i)
  rw [(hc.hasFDerivAt_convolution_right L ha.locallyIntegrable (hs.of_le (by simp)) x).fderiv,
    convolution_precompR_apply L ha.locallyIntegrable (hc.fderiv ℝ) (hs.continuous_fderiv (by simp)),
    convolution_def, ← coordEval.integral_comp_comm hi, convolution_def]
  rfl

private theorem reflectedProfileVector_mem_closure_range_convolution {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (c : HilbertVec d)
    (ha : Integrable (fun x => psi (-x))) (ham : MemLp (fun x => psi (-x)) 2 volume) :
    reflectedProfileVector hpsi c ∈ closure (Set.range (vectorConvolution ha)) := by
  let a : Vec d → ℝ := fun x => psi (-x)
  let χ (n : ℕ) : Vec d → ℝ := scaledConvexApproxKernel unitConvexApproxKernel (unitConvexApproxScale n)
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let J := (ContinuousLinearMap.id ℝ ℝ).smulRight c
  let J₂ := J.compLpL 2 (volume : Measure (Vec d))
  have hρ := isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hc (n : ℕ) : HasCompactSupport (χ n) :=
    hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport
      (by dsimp [unitConvexApproxScale]; positivity)
  have hs (n : ℕ) : Continuous (χ n) := (contDiff_scaledConvexApproxKernel hρ _).continuous
  have hm (n : ℕ) : MemLp (χ n) 2 volume := (hs n).memLp_of_hasCompactSupport (hc n)
  have hma : MemLp a 2 volume := ham
  let b (n : ℕ) := χ n ⋆[L, volume] a
  have hmb (n : ℕ) : MemLp (b n) 2 volume :=
    memLp_iff.2 ((Radial.radial_young_l1_l2
      (memLp_one_iff_integrable.2 ((hs n).integrable_of_hasCompactSupport (hc n)))
      hma.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top
        (memLp_one_iff_integrable.2 ((hs n).integrable_of_hasCompactSupport (hc n))).eLpNorm_lt_top
        hma.eLpNorm_lt_top))
  have ht : Tendsto (fun n => (hmb n).toLp (b n)) atTop (𝓝 (hma.toLp a)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    change Tendsto (fun n => eLpNorm (fun x => b n x - a x) 2 volume) atTop (𝓝 0)
    simpa only [mul_one] using
      tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel hρ (by norm_num)
        (by simp) hma zero_lt_one tendsto_unitConvexApproxScale_zero
        (Eventually.of_forall fun n => by dsimp [unitConvexApproxScale]; positivity)
  have hlimit : J₂ (hma.toLp a) = reflectedProfileVector hpsi c := by
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL (p := 2) (hma.toLp a), hma.coeFn_toLp,
      ae_reflectedProfileVector hpsi c] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  have hrange (n : ℕ) : J₂ ((hmb n).toLp (b n)) ∈ Set.range (vectorConvolution ha) := by
    refine ⟨J₂ ((hm n).toLp (χ n)), ?_⟩
    apply Lp.ext
    have hχ : (⇑(J₂ ((hm n).toLp (χ n)))) =ᵐ[volume] fun x => χ n x • c :=
      (J.coeFn_compLpL (p := 2) ((hm n).toLp (χ n))).trans
        ((hm n).coeFn_toLp.mono fun x hx => congrArg J hx)
    let V := ContinuousLinearMap.lsmul ℝ ℝ (E := HilbertVec d)
    have hconv := convolution_congr V (μ := volume) (f := a) Filter.EventuallyEq.rfl hχ
    filter_upwards [ae_vectorConvolution ha (J₂ ((hm n).toLp (χ n))),
      J.coeFn_compLpL (p := 2) ((hmb n).toLp (b n)), (hmb n).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, hconv]
    change _ = J₂ ((hmb n).toLp (b n)) x
    rw [h₂, h₃]
    have hflip : L.flip = L := ContinuousLinearMap.ext fun r =>
      ContinuousLinearMap.ext fun s => mul_comm s r
    have hInt : ConvolutionExists a (χ n) L volume := ConvolutionExists.of_memLp_memLp L hma (hm n)
    change (a ⋆[V, volume] (fun y => χ n y • c)) x = J ((χ n ⋆[L, volume] a) x)
    rw [convolution_symm L hflip]
    simp only [convolution_def]
    rw [← J.integral_comp_comm (hInt x)]
    apply integral_congr_ae
    filter_upwards with y
    change a y • (χ n (x - y) • c) = (a y * χ n (x - y)) • c
    exact (mul_smul _ _ _).symm
  have h := J₂.continuous.continuousAt.tendsto.comp ht
  rw [hlimit] at h
  exact mem_closure_of_tendsto h (Eventually.of_forall hrange)

/-- Gradients of convolutions of the reflected profile with real smooth compactly supported
tests converge in the spatial vector L² carrier to the projected forcing. -/
theorem exists_compactTests_tendsto (hd : 2 ≤ d) {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (c : HilbertVec d) :
    ∃ (h : ℕ → Vec d → ℝ) (G : ℕ → SpatialVectorL2 d),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (h n) ∧ HasCompactSupport (h n)) ∧
      (∀ n, G n =ᵐ[volume] fun x => HilbertVec.ofVec (fun i =>
        fderiv ℝ ((fun y => psi (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h n) x
          (basisVec i))) ∧
      Tendsto G atTop (𝓝 (euclideanGradientProjection d (reflectedProfileVector hpsi c))) := by
  classical
  let a : Vec d → ℝ := fun x => psi (-x)
  have hs : ContDiff ℝ (⊤ : ℕ∞) a := hpsi.smooth.comp contDiff_neg
  have hc : HasCompactSupport a := by
    simpa only [neg_one_smul] using (hasCompactSupport_shellProfile hpsi).comp_smul
      (show (-1 : ℝ) ≠ 0 by norm_num)
  let ha : Integrable a := hs.continuous.integrable_of_hasCompactSupport hc
  let ham : MemLp a 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  let coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d := fun i =>
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ WithLp.ofLp
      (PiLp.volume_preserving_ofLp (Fin d))).toContinuousLinearMap.comp (rieszComplexCoordinate i)
  have hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ) :=
    ae_gaussian_fourierCoordinatePullback
  let A := vectorConvolutionCLM ha ham
  let P := euclideanGradientProjection d
  let K := compactGradientSubmodule d
  have hP (u : SpatialVectorL2 d) : P u ∈ closure (K : Set (SpatialVectorL2 d)) :=
    euclideanGradientSpace_le_compactGradientClosure
      ((euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d)).starProjection_apply_mem u)
  have hcl : P (reflectedProfileVector hpsi c) ∈ closure (A '' (K : Set (SpatialVectorL2 d))) := by
    apply closure_minimal _ isClosed_closure (mem_closure_image P.continuous.continuousAt
      (reflectedProfileVector_mem_closure_range_convolution hpsi c ha ham))
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [← vectorConvolution_project_comm coord hC hd hs hc ha ham u]
    exact mem_closure_image A.continuous.continuousAt (hP u)
  obtain ⟨G, hG, ht⟩ := mem_closure_iff_seq_limit.1 hcl
  have hex (n : ℕ) : ∃ (h : Vec d → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h),
      G n = A (testGradientLp h hs hc) := by
    obtain ⟨u, hu, he⟩ := hG n
    obtain ⟨h, hs, hc, htest⟩ := hu
    exact ⟨h, hs, hc, (congrArg A htest).trans he |>.symm⟩
  choose h hs hc he using hex
  refine ⟨h, G, fun n => ⟨hs n, hc n⟩, fun n => ?_, ht⟩
  rw [he n]
  exact ae_vectorConvolution_testGradient ha (hs n) (hc n)

end

end SpontaneousStochasticity.Gaussian
