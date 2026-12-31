module

public import AZCondensed.Model.Series.Dirichlet
public import AZCondensed.Prelim.DirichletMap.Boundary
public import Homogenization.Book.Ch02.Setup
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Solution.Poincare
import AZCondensed.Prelim.Dirichlet.LiftStability
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport

/-! Harmonic replacement in the value-gradient Sobolev graph. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form Filter
open Homogenization.Book.Ch02
open scoped ENNReal Topology Matrix.Norms.Elementwise RealInnerProductSpace

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ} {U : Set (Vec d)}

private abbrev H1Graph (U : Set (Vec d)) := h1GraphClosedSubmodule (U := U)

private def asH1 (f : H1Graph U) : H1Function U :=
  toH1FunctionOfMemH1Graph f.val f.property

private theorem asH1_val (f : H1Graph U) : (asH1 f).toScalarL2 = f.val.1 :=
  toH1FunctionOfMemH1Graph_toScalarL2 _ _

private theorem asH1_grad (f : H1Graph U) : (asH1 f).gradToHilbertVectorL2 = f.val.2 :=
  toH1FunctionOfMemH1Graph_gradToHilbertVectorL2 _ _

private theorem h1Graph_grad_ae {f g : H1Function U}
    (h : f.gradToHilbertVectorL2 = g.gradToHilbertVectorL2) :
    f.grad =ᵐ[volume.restrict U] g.grad := by
  filter_upwards [f.coeFn_gradToHilbertVectorL2, g.coeFn_gradToHilbertVectorL2] with x hf hg
  rw [h, hg] at hf
  have hh : HilbertVec.ofVec (g.grad x) = HilbertVec.ofVec (f.grad x) := hf
  simpa only [HilbertVec.toVec_ofVec] using congrArg HilbertVec.toVec hh.symm

private theorem grad_hilbert_eq {f g : H1Function U}
    (h : f.grad =ᵐ[volume.restrict U] g.grad) :
    f.gradToHilbertVectorL2 = g.gradToHilbertVectorL2 := by
  apply Lp.ext
  filter_upwards [f.coeFn_gradToHilbertVectorL2, g.coeFn_gradToHilbertVectorL2, h] with x hf hg hx
  rw [hf, hg]
  exact congrArg HilbertVec.ofVec hx

/-- The harmonic extension of boundary data (f), represented by the H¹ graph
of (f+F(U,0,b∇f,b)). -/
@[expose] def harmonicExtensionGraph [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U) (b : CoeffField d)
    (hb : IsUniformlyElliptic U b) (f : h1GraphClosedSubmodule (U := U)) :
    h1GraphClosedSubmodule (U := U) :=
  let v := toH1FunctionOfMemH1Graph f.val f.property
  let g : VectorL2 U := (DirichletMap.memVectorL2_coeff_mul hb v.grad_memVectorL2).toLp _
  let w := solutionZeroTrace U hU b hb 0 g
  let G := (ZeroTraceSobolev.toL2 w, ZeroTraceSobolev.gradient w)
  ⟨f.val + G, (h1GraphClosedSubmodule (U := U)).add_mem f.property
    (h10GraphClosedSubmodule_le_h1GraphClosedSubmodule (ClosedSubmodule.mem_comap.mp w.property))⟩

/-- Harmonic extension has an H¹ representative with the prescribed trace. -/
theorem harmonicExtensionGraph_realization [NeZero d]
    (hU : IsOpenBoundedConvexDomain U) (b : CoeffField d)
    (hb : IsUniformlyElliptic U b) (f : h1GraphClosedSubmodule (U := U)) :
    ∃ (u : AHarmonicFunction b U) (w : H10Function U),
      u.toH1 = toH1FunctionOfMemH1Graph f.val f.property + w.toH1Function ∧
      (u.toH1.toScalarL2, u.toH1.gradToHilbertVectorL2) =
        (harmonicExtensionGraph ⟨hU.1, hU.isBoundedDomain.isBounded⟩ b hb f).val := by
  let hD : IsOpen U ∧ Bornology.IsBounded U := ⟨hU.1, hU.isBoundedDomain.isBounded⟩
  let g : VectorL2 U := (DirichletMap.memVectorL2_coeff_mul hb (asH1 f).grad_memVectorL2).toLp _
  let v := solutionZeroTrace U hD b hb 0 g
  obtain ⟨u, ⟨w, hu⟩, huv⟩ := DirichletMap.exists_harmonic_boundary_correction hU hb (asH1 f)
  obtain ⟨w', hw'₁, hw'₂⟩ := ZeroTraceSobolev.exists_h10Function hU v
  have he : u.toH1.toFun =ᵐ[volume.restrict U] (asH1 f + w'.toH1Function).toFun := by
    filter_upwards [huv, w'.toH1Function.coeFn_toScalarL2] with x hx hwx
    rw [H1Function.add_toFun]
    rw [hw'₁] at hwx
    rw [hx]
    change (asH1 f) x + (vecDot 0 x + ZeroTraceSobolev.toL2 v x) =
      (asH1 f) x + w'.toH1Function x
    rw [vecDot_zero_left, zero_add, hwx]
  refine ⟨u, w, hu, Prod.ext ?_ ?_⟩
  · have h : u.toH1.toScalarL2 = (asH1 f + w'.toH1Function).toScalarL2 := by
      apply Lp.ext
      exact u.toH1.coeFn_toScalarL2.trans (he.trans (asH1 f + w'.toH1Function).coeFn_toScalarL2.symm)
    change u.toH1.toScalarL2 = f.val.1 + ZeroTraceSobolev.toL2 v
    rw [h, H1Function.toScalarL2_add, asH1_val, hw'₁]
  · have h := grad_hilbert_eq (Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU.1 he)
    change u.toH1.gradToHilbertVectorL2 = f.val.2 + ZeroTraceSobolev.gradient v
    rw [h, H1Function.gradToHilbertVectorL2_add, asH1_grad, hw'₂]

/-- Harmonic boundary data are fixed by harmonic extension. -/
theorem harmonicExtensionGraph_fixed [NeZero d]
    (hU : IsOpenBoundedConvexDomain U) {b : CoeffField d}
    (hb : IsUniformlyElliptic U b) (u : AHarmonicFunction b U) :
    let f : h1GraphClosedSubmodule (U := U) := ⟨_, h1_pair_mem_h1GraphClosedSubmodule u.toH1⟩
    harmonicExtensionGraph ⟨hU.1, hU.isBoundedDomain.isBounded⟩ b hb f = f := by
  intro f
  let hD : IsOpen U ∧ Bornology.IsBounded U := ⟨hU.1, hU.isBoundedDomain.isBounded⟩
  have hgrad : (asH1 f).grad =ᵐ[volume.restrict U] u.toH1.grad :=
    h1Graph_grad_ae (asH1_grad f)
  let g : VectorL2 U := (DirichletMap.memVectorL2_coeff_mul hb (asH1 f).grad_memVectorL2).toLp _
  have hg : g =ᵐ[volume.restrict U] fun x ↦ matVecMul (b x) (u.toH1.grad x) :=
    (DirichletMap.memVectorL2_coeff_mul hb (asH1 f).grad_memVectorL2).coeFn_toLp.trans
      (hgrad.mono fun x hx ↦ congrArg (matVecMul (b x)) hx)
  have hz : IsWeakSolution U b 0 g 0 := by
    intro v
    obtain ⟨t, _, ht⟩ := ZeroTraceSobolev.exists_h10Function hU v
    have htv : (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) : Vec d → Vec d) =ᵐ[volume.restrict U]
        t.toH1Function.grad := by
      rw [← ht]
      filter_upwards [coeFn_hilbertVectorL2ToVectorL2 t.toH1Function.gradToHilbertVectorL2,
        t.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
      rw [hx, hx']
      exact HilbertVec.toVec_ofVec _
    have hl : (∫ x in U, vecDot (matVecMul (b x)
        (0 + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (0 : ZeroTraceSobolev U)) x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) = 0 := by
      rw [← integral_zero (μ := volume.restrict U) (α := Vec d) (G := ℝ)]
      apply integral_congr_ae
      simp only [map_zero, zero_add]
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict U)] with x hx
      rw [hx, Pi.zero_apply, matVecMul_zero, vecDot_zero_left]
    have hr : (∫ x in U, vecDot (g x) (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) = 0 := by
      refine (integral_congr_ae ?_).trans (u.isHarmonic.2 t)
      filter_upwards [hg, htv] with x hx hx'
      rw [hx, hx']
    exact hl.trans (by rw [hr, neg_zero])
  have hw := (eq_solution_iff U hD b hb 0 g 0).2 hz
  apply Subtype.ext
  change f.val + (ZeroTraceSobolev.toL2 (solutionZeroTrace U hD b hb 0 g),
    ZeroTraceSobolev.gradient (solutionZeroTrace U hD b hb 0 g)) = f.val
  simp [← hw]

private theorem harmonic_graph_sub_val (u v : H1Function U) :
    (u - v).toScalarL2 = u.toScalarL2 - v.toScalarL2 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, H1Function.toScalarL2_add,
    H1Function.toScalarL2_smul, neg_one_smul, sub_eq_add_neg]

private theorem harmonic_graph_sub_grad (u v : H1Function U) :
    (u - v).gradToHilbertVectorL2 = u.gradToHilbertVectorL2 - v.gradToHilbertVectorL2 := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, H1Function.gradToHilbertVectorL2_add,
    H1Function.gradToHilbertVectorL2_smul, neg_one_smul, sub_eq_add_neg]

/-- Harmonic extension varies continuously on each bounded ellipticity stratum
with the coefficient in L² and the boundary data in H¹. -/
theorem continuousOn_harmonicExtensionGraph [NeZero d] (D : Domain d) {j : ℝ} (hj : 1 ≤ j) :
    let U := (D : Set (Vec d))
    let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨D.isOpen, D.isBoundedDomain.isBounded⟩
    let A := {b : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U b}
    ContinuousOn (fun p : A × h1GraphClosedSubmodule (U := U) ↦
      harmonicExtensionGraph hU p.1.val p.1.property p.2)
      {p | p.1.val ∈ dirichletStratum U j} := by
  intro U hU A
  let S := {p : A × H1Graph U | p.1.val ∈ dirichletStratum U j}
  apply continuousOn_iff_continuous_domRestrict.2
  rw [continuous_iff_continuousAt]
  intro p
  let a (q : S) := q.val.1.val
  let f (q : S) := asH1 q.val.2
  choose v w hv hw using fun q : S ↦ harmonicExtensionGraph_realization D.isDomain
    (a q) q.val.1.property q.val.2
  let ψ (q : S) := f q - f p
  have hdiff (q : S) : (w q - w p).toH1Function = (v q).toH1 - (v p).toH1 - ψ q := by
    rw [hv, hv]
    change (w q).toH1Function - (w p).toH1Function = _
    dsimp [ψ, f, asH1]
    abel
  have h0 : MemVectorL2 U (fun _ ↦ (0 : Vec d)) := MemLp.zero
  have hweak (q : S) (t : H10Function U) :
      (∫ x in U, vecDot (matVecMul (a q x) ((v q).toH1.grad x)) (t.toH1Function.grad x)) =
        -∫ x in U, vecDot 0 (t.toH1Function.grad x) := by
    simpa only [vecDot_zero_left, integral_zero, neg_zero] using (v q).isHarmonic.2 t
  have hBE (q : S) : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a q x)‖ ≤ j ∧
      ∀ ζ : Vec d, j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a q x) ζ) := q.property
  have hB (q : S) : ∀ᵐ x ∂volumeMeasureOn U, ‖HilbertVec.applyMat (a q x)‖ ≤ j :=
    (hBE q).mono fun _ hx ↦ hx.1
  have hE (q : S) : ∀ᵐ x ∂volumeMeasureOn U, ∀ ζ : Vec d,
      j⁻¹ * vecNormSq ζ ≤ vecDot ζ (matVecMul (a q x) ζ) :=
    (hBE q).mono fun _ hx ↦ hx.2
  have ha : Continuous a := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have haLim : Tendsto (fun q ↦ eLpNorm (fun x ↦ a q x - a p x) 2 (volumeMeasureOn U))
      (𝓝 p) (𝓝 0) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp ha.continuousAt.tendsto
  have hf : Continuous (fun q : S ↦ q.val.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hψV (q : S) : (ψ q).toScalarL2 = q.val.2.val.1 - p.val.2.val.1 := by
    change (f q - f p).toScalarL2 = _
    rw [harmonic_graph_sub_val, asH1_val, asH1_val]
  have hψG (q : S) : (ψ q).gradToHilbertVectorL2 = q.val.2.val.2 - p.val.2.val.2 := by
    change (f q - f p).gradToHilbertVectorL2 = _
    rw [harmonic_graph_sub_grad, asH1_grad, asH1_grad]
  have hψ : Tendsto (fun q ↦ ‖(ψ q).toScalarL2‖ + ‖(ψ q).gradToHilbertVectorL2‖) (𝓝 p) (𝓝 0) := by
    simp_rw [hψV, hψG]
    simpa only [sub_self, norm_zero, zero_add] using
      ((hf.fst.continuousAt.tendsto.sub tendsto_const_nhds).norm.add
        (hf.snd.continuousAt.tendsto.sub tendsto_const_nhds).norm :
        Tendsto _ (𝓝 p) (𝓝 (‖p.val.2.val.1 - p.val.2.val.1‖ + ‖p.val.2.val.2 - p.val.2.val.2‖)))
  have ht := ((Prelim.dirichlet_lift_stability (l := 𝓝 p) hj (a p) (fun q ↦ a q)
    p.val.1.property (fun q ↦ q.val.1.property)
    (hB p) hB (hE p) hE (v p).toH1 (fun q ↦ (v q).toH1) ψ
    (fun q ↦ w q - w p) (fun _ ↦ 0) (fun _ _ ↦ 0) h0 (fun _ ↦ h0)
    (hweak p) hweak hdiff).2 haLim tendsto_const_nhds hψ).2
  have hpos : 0 < Real.sqrt (volume U).toReal⁻¹ :=
    Real.sqrt_pos.2 (inv_pos.2 (ENNReal.toReal_pos (hU.1.measure_pos volume D.nonempty).ne'
      hU.2.measure_lt_top.ne))
  have hnorm (q : S) :
      Real.sqrt (volumeAverage U (fun x ↦ vecNormSq ((w q - w p).toH1Function.grad x))) =
        Real.sqrt (volume U).toReal⁻¹ * ‖(w q - w p).toH1Function.gradToHilbertVectorL2‖ := by
    let g := (w q - w p).toH1Function
    change Real.sqrt ((volume U).toReal⁻¹ * ∫ x in U, vecDot (g.grad x) (g.grad x)) = _
    rw [← inner_toHilbertVectorL2OfVecField_eq_integral g.grad_memVectorL2 g.grad_memVectorL2,
      real_inner_self_eq_norm_sq, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rfl
  simp_rw [hnorm] at ht
  have hlim : Tendsto (fun q ↦ ‖(w q - w p).toH1Function.gradToHilbertVectorL2‖) (𝓝 p) (𝓝 0) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_zero] using ht.const_mul
      (Real.sqrt (volume U).toReal⁻¹)⁻¹
  obtain ⟨C, _, hP⟩ := exists_poincare_zeroTraceSobolev hU.1 hU.2
  have hp0 (q : S) :
      ‖(w q - w p).toH1Function.toScalarL2‖ ≤ C * ‖(w q - w p).toH1Function.gradToHilbertVectorL2‖ := by
    simpa only [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function] using
      hP (ZeroTraceSobolev.ofH10Function (w q - w p))
  have hval := squeeze_zero (fun q ↦ norm_nonneg ((w q - w p).toH1Function.toScalarL2)) hp0
    (by simpa only [mul_zero] using hlim.const_mul C)
  have hWV (q : S) : (w q - w p).toH1Function.toScalarL2 =
      (w q).toH1Function.toScalarL2 - (w p).toH1Function.toScalarL2 :=
    harmonic_graph_sub_val _ _
  have hWG (q : S) : (w q - w p).toH1Function.gradToHilbertVectorL2 =
      (w q).toH1Function.gradToHilbertVectorL2 - (w p).toH1Function.gradToHilbertVectorL2 :=
    harmonic_graph_sub_grad _ _
  have hW : Tendsto (fun q ↦ ((w q).toH1Function.toScalarL2,
      (w q).toH1Function.gradToHilbertVectorL2)) (𝓝 p)
      (𝓝 ((w p).toH1Function.toScalarL2, (w p).toH1Function.gradToHilbertVectorL2)) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.2 ?_).prodMk_nhds
      (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    · simpa only [hWV] using hval
    · simpa only [hWG] using hlim
  change Tendsto (fun q : S ↦ harmonicExtensionGraph hU (a q) q.val.1.property q.val.2) (𝓝 p) _
  apply tendsto_subtype_rng.2
  change Tendsto (fun q : S ↦ (harmonicExtensionGraph hU (a q) q.val.1.property q.val.2).val)
    (𝓝 p) (𝓝 (harmonicExtensionGraph hU (a p) p.val.1.property p.val.2).val)
  have he (q : S) : (harmonicExtensionGraph hU (a q) q.val.1.property q.val.2).val =
      q.val.2.val + ((w q).toH1Function.toScalarL2, (w q).toH1Function.gradToHilbertVectorL2) := by
    have hu : (v q).toH1 = asH1 q.val.2 + (w q).toH1Function := hv q
    rw [← hw q, hu, H1Function.toScalarL2_add, H1Function.gradToHilbertVectorL2_add,
      asH1_val, asH1_grad]
    rfl
  simp_rw [he]
  exact hf.continuousAt.tendsto.add hW

end
end AZCondensed.Model
