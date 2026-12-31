module

public import SpontaneousStochasticity.Holdercut.Finite
public import SpontaneousStochasticity.Newton.NewtonianField
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
import SpontaneousStochasticity.Domain.Approximation
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Viscous.Data.Series
public import Mathlib.Analysis.Distribution.TestFunction

/-! # A viscous weak solution restricted to an interior subcube

SS10:461–463 and SS10:510. If `w ∈ H¹(G)` solves the forced weak equation
`−∇·((ν + k)∇w) = f − v` against smooth tests supported in `G`, with `|v|, |f| ≤ c`, then on every
open cube `Q = y + □_m ⊆ G` the restriction of `w` solves the divergence-form equation
`−∇·((ν + k)∇w) = ∇·g` against all `H¹₀(Q)` tests, where `g` is minus the Newtonian field of
`b = v − f`: it carries the half-Hölder seminorm bound `≤ C 3^{m/2} c` of SS's `newtonian_field`
(`C = C(d)`). -/

public section

open Homogenization SpontaneousStochasticity SpontaneousStochasticity.Holdercut MeasureTheory
  Algsuperdiff.Section4.Support WithLp
open scoped Distributions ENNReal

namespace LagrangianIntermittency.InviscidRes

variable {d : ℕ}

/-- A linear functional on `Vec d` is the dot product with its values on the basis. -/
theorem lrvisc_clm_eq_vecDot (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = vecDot v (fun i ↦ L (basisVec i)) := by
  have he : v = ∑ i, v i • basisVec i := by
    ext j
    simp [Finset.sum_apply, basisVec_apply, mul_ite]
  conv_lhs => rw [he]
  simp [map_sum, vecDot]

/-- The flux `(ν + k)∇u` of an `H¹` function is `L²` on a bounded open convex set when `k` is
the (continuous, skew) anchored stream. -/
theorem lrvisc_flux_memL2 {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    {ν : ℝ} (hν : 0 < ν) {Q : Set (Vec d)} (hQ : IsOpenBoundedConvexDomain Q)
    (u : H1Function Q) :
    MemVectorL2 Q (fun x ↦ matVecMul (ν • (1 : Mat d) + anchoredStream hγ k x) (u.grad x)) := by
  obtain ⟨_, hEll⟩ := Resolvent.killed_exists_viscous_ellipticity hQ hν
    (Viscous.anchoredStream_skew hγ k) (Viscous.anchoredStream_continuous hγ k).continuousOn
  exact memVectorL2_matVecMul_of_isEllipticFieldOn hEll u.grad_memVectorL2

/-- Euclidean distance on `Vec d` is the norm of the difference of the `EuclideanSpace`
realizations. -/
theorem lrvisc_euclideanDist_eq (x z : Vec d) :
    euclideanDist x z = ‖(toLp 2 (x - z) : EuclideanSpace ℝ (Fin d))‖ := by
  rw [euclideanDist_eq_norm_sub_ofVec]
  rfl

/-- **The viscous resolvent on a subcube.** Constants first: `C = C(d)`. A forced weak solution
`w ∈ H¹(G)` of `−∇·((ν + k)∇w) = f − v` against `𝓓(G)`, with `|v|, |f| ≤ c` a.e., restricts on every
open cube `Q = y + □_m ⊆ G` to a divergence-form weak solution `−∇·((ν + k)∇w) = ∇·g` against
`H¹₀(Q)` (`IsDivFormWeakSolutionOn`), with `g = −newtonField y 3^m (v − f)` and
`[g]_{C^{0,1/2}(Q)} ≤ C 3^{m/2} c`. -/
theorem lrvisc_subcube (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
      (G : TopologicalSpace.Opens (Vec d)) {ν : ℝ}, 0 < ν →
      ∀ (w : H1Function (G : Set (Vec d))) (vf f : Vec d → ℝ) {c : ℝ}, 0 ≤ c →
      MemLp vf 2 (volume.restrict (G : Set (Vec d))) →
      MemLp f 2 (volume.restrict (G : Set (Vec d))) →
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |vf x| ≤ c) →
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |f x| ≤ c) →
      w.toFun =ᵐ[volume.restrict (G : Set (Vec d))] vf →
      (∀ φ : 𝓓(G, ℝ), ∫ x in (G : Set (Vec d)), (vf x - f x) * φ x =
        -∫ x in (G : Set (Vec d)), vecDot
          (matVecMul (ν • (1 : Mat d) + anchoredStream hγ k x) (w.grad x))
          (fun i ↦ fderiv ℝ (⇑φ) x (basisVec i))) →
      ∀ (y : Vec d) (m : ℤ), openCube y ((3 : ℝ) ^ m) ⊆ (G : Set (Vec d)) →
        ∃ (U : H1Function (openCube y ((3 : ℝ) ^ m))) (g : Vec d → Vec d),
          U.toFun =ᵐ[volume.restrict (openCube y ((3 : ℝ) ^ m))] vf ∧
          IsDivFormWeakSolutionOn (fun x ↦ ν • (1 : Mat d) + anchoredStream hγ k x)
            (openCube y ((3 : ℝ) ^ m)) U g ∧
          holdercutDataSeminorm (openCube y ((3 : ℝ) ^ m)) g ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2) * c) := by
  obtain ⟨CN, hCN, hN⟩ := Newton.newtonian_field d hd
  refine ⟨4 * CN, by positivity, ?_⟩
  intro γ hγ k G ν hν w vf f c hc hvf hf hvb hfb hwv hweak y m hQG
  set Q := openCube y ((3 : ℝ) ^ m) with hQdef
  have hQ : IsOpenBoundedConvexDomain Q := Resolvent.killed_openCube_domain y _
  have hGQ : volume.restrict Q ≤ volume.restrict (G : Set (Vec d)) :=
    Measure.restrict_mono hQG le_rfl
  have hmeas : MeasurableSet (G : Set (Vec d)) := G.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  -- the load `b = v - f` and the Newtonian field
  have hbb : ∀ᵐ x ∂volume.restrict Q, ‖vf x - f x‖ ≤ 2 * c := by
    filter_upwards [ae_mono hGQ hvb, ae_mono hGQ hfb] with x h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hbL : MemLp (fun x ↦ vf x - f x) ∞ (volume.restrict Q) :=
    memLp_top_of_bound ((hvf.aestronglyMeasurable.mono_measure hGQ).sub
      (hf.aestronglyMeasurable.mono_measure hGQ)) (2 * c) hbb
  have hB : lpNorm (fun x ↦ vf x - f x) ∞ (volume.restrict Q) ≤ 2 * c := by
    rw [lpNorm, eLpNorm_exponent_top hbL.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith)
      (eLpNormEssSup_le_of_ae_bound hbb)
  obtain ⟨hdiv, hFL, -, hhol⟩ := hN y m (fun x ↦ vf x - f x) hbL
  set F := Newton.newtonField y ((3 : ℝ) ^ m) (fun x ↦ vf x - f x) with hFdef
  let g : Vec d → Vec d := fun x ↦ ofLp (-(F x))
  let U : H1Function Q := w.restrict hQ.isOpen hQG
  have hgL : MemVectorL2 Q g :=
    ((hFL.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).neg).continuousLinearMap_comp
      (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  refine ⟨U, g, ae_restrict_of_ae_restrict_of_subset hQG hwv, ?_, ?_⟩
  · -- the divergence-form equation
    have hA := lrvisc_flux_memL2 hγ k hν hQ U
    have hsm : MemScalarL2 Q (fun x ↦ vf x - f x) :=
      (hvf.sub hf).mono_measure hGQ
    have e1 := h10WeakEquationOn_of_contDiff_tests (U := Q) (f := fun x ↦ -(vf x - f x))
      hQ.isOpen hA hsm.neg
      (fun ψ hψ hcs hts ↦ by
        have h : ∫ x in (G : Set (Vec d)), (vf x - f x) * ψ x = -∫ x in (G : Set (Vec d)),
            vecDot (matVecMul (ν • (1 : Mat d) + anchoredStream hγ k x) (w.grad x))
              (fun i ↦ fderiv ℝ ψ x (basisVec i)) := hweak ⟨ψ, hψ, hcs, hts.trans hQG⟩
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hQG (fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx.2 (hts h)), mul_zero]),
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hQG (fun x hx ↦ by
            simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h ↦ hx.2 (hts h)), vecDot])] at h
        show ∫ x in Q, vecDot (matVecMul (ν • (1 : Mat d) + anchoredStream hγ k x) (w.grad x))
          (fun i ↦ fderiv ℝ ψ x (basisVec i)) = ∫ x in Q, (-(vf x - f x)) * ψ x
        simp only [neg_mul, integral_neg]
        linarith only [h])
    have e2 := h10WeakEquationOn_of_contDiff_tests (U := Q) hQ.isOpen hgL hsm
      (fun ψ hψ hcs hts ↦ by
        have h := hdiv ψ (hψ.of_le (by simp)) hcs hts
        have e : ∀ x, vecDot (g x) (fun i ↦ fderiv ℝ ψ x (basisVec i)) =
            -(fderiv ℝ ψ x) (ofLp (F x)) := fun x ↦ by
          rw [← lrvisc_clm_eq_vecDot (fderiv ℝ ψ x)]
          simp [g]
        show ∫ x in Q, vecDot (g x) (fun i ↦ fderiv ℝ ψ x (basisVec i)) =
          ∫ x in Q, (vf x - f x) * ψ x
        simp only [e, integral_neg]
        exact neg_eq_iff_eq_neg.mpr h)
    intro φ
    rw [e1 φ, e2 φ, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp; ring)
  · unfold holdercutDataSeminorm
    refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun hxz ↦ ?_
    apply ENNReal.ofReal_le_ofReal
    have hD : 0 < euclideanDist x z := lt_of_le_of_ne (euclideanDist_nonneg x z)
      (fun h ↦ hxz (euclideanDist_eq_zero_iff.1 h.symm))
    have hE : 0 < euclideanDist x z ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hD _
    have h1 := hhol (1 / 2) (by norm_num) (by norm_num) x (subset_closure hx) z (subset_closure hz)
    rw [← lrvisc_euclideanDist_eq] at h1
    have hg : euclideanDist (g x) (g z) = ‖F x - F z‖ := by
      rw [euclideanDist_eq_norm_sub_ofVec, ← norm_neg]
      simp [g, HilbertVec.ofVec]
      rw [neg_add_eq_sub, norm_sub_rev]
    set t : ℝ := (3 : ℝ) ^ ((m : ℝ) / 2) with ht
    have htp : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    have h3m : (3 : ℝ) ^ m = t * t := by
      rw [← Real.rpow_intCast, ht, ← Real.rpow_add (by norm_num)]
      ring_nf
    have h3h : (3 : ℝ) ^ (1 / 2 * (m : ℝ)) = t := by rw [ht]; ring_nf
    set B := lpNorm (fun x ↦ vf x - f x) ∞ (volume.restrict (openCube y ((3 : ℝ) ^ m))) with hBdef
    have hB' : B ≤ 2 * c := hB
    rw [h3h, h3m] at h1
    rw [hg, div_le_iff₀ hE]
    refine le_of_mul_le_mul_left ?_ htp
    calc t * ‖F x - F z‖ ≤ _ := h1
      _ ≤ 2 * CN * (t * t) * (2 * c) * euclideanDist x z ^ (1 / 2 : ℝ) := by
        have : (CN / (1 - 1 / 2)) = 2 * CN := by ring
        rw [this]
        gcongr
      _ = t * (4 * CN * t * c * euclideanDist x z ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by ring

end LagrangianIntermittency.InviscidRes
