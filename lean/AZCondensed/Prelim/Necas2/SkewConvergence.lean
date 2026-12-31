module

public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.WeakIBP
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalComparisonBridges
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.PenalizationInterior

/-! # Continuity of the skew-forced Poisson equation on the zero-trace graph. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Homogenization.CubeCalderonZygmund
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound
open DivergenceFormProcess.Form Filter
open scoped ENNReal InnerProductSpace Topology

namespace AZCondensed.Necas

variable {d : ℕ} {U : Set (Vec d)}

theorem memVectorL2_skew_flux {K : Vec d → Mat d} {g : Vec d → Vec d}
    (hK : ∀ i j, MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn U))
    (hg : MemVectorL2 U g) : MemVectorL2 U (fun x ↦ matVecMul (K x) (g x)) :=
  MemLp.of_eval fun i ↦ memScalarL2_matVecMul_coord hK (memScalarL2_coord_of_memVectorL2 hg) i

theorem norm_skew_flux_le {K : Vec d → Mat d} {g : Vec d → Vec d}
    (hK : ∀ i j, MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn U))
    (hg : MemVectorL2 U g) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volumeMeasureOn U, matrixOperatorNorm (K x) ≤ M) :
    ‖toHilbertVectorL2OfVecField (memVectorL2_skew_flux hK hg)‖ ≤
      M * ‖toHilbertVectorL2OfVecField hg‖ := by
  let f := fun x ↦ matVecMul (K x) (g x)
  have hf : MemVectorL2 U f := memVectorL2_skew_flux hK hg
  have hm := memHilbertVectorL2_hilbertifyVecField hg
  have hn := memHilbertVectorL2_hilbertifyVecField hf
  have hpt : ∀ᵐ x ∂volumeMeasureOn U, ‖hilbertifyVecField f x‖ ≤ M * ‖hilbertifyVecField g x‖ := by
    filter_upwards [hb] with x hx
    change ‖HilbertVec.ofVec (matVecMul (K x) (g x))‖ ≤ M * ‖HilbertVec.ofVec (g x)‖
    change vecNorm (matVecMul (K x) (g x)) ≤ M * vecNorm (g x)
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right hx (vecNorm_nonneg _))
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hn.aestronglyMeasurable hpt 2
  rw [norm_toHilbertVectorL2OfVecField_eq_eLpNorm_toReal, norm_toHilbertVectorL2OfVecField_eq_eLpNorm_toReal,
    ← ENNReal.toReal_ofReal hM, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm.eLpNorm_ne_top) h

private theorem skew_pairing_graph (hU : IsOpen U) {K : Vec d → Mat d}
    (hK : ∀ i j, MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn U))
    (hs : ∀ x ∈ U, matTranspose (K x) = -K x)
    (v w q : H10Function U)
    (heq : ∀ t : H10Function U,
      (∫ x in U, vecDot (w.grad x) (t.grad x)) =
        ∫ x in U, vecDot (matVecMul (K x) (v.grad x)) (t.grad x)) :
    ⟪ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function w), q.toH1Function.gradToHilbertVectorL2⟫_ℝ =
      -⟪ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function v),
        toHilbertVectorL2OfVecField (memVectorL2_skew_flux hK q.toH1Function.grad_memVectorL2)⟫_ℝ := by
  simp only [ZeroTraceSobolev.gradient_ofH10Function, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral]
  rw [heq q, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  rw [← vecDot_matVecMul_transpose, hs x hx,
    show matVecMul (-K x) (q.grad x) = -matVecMul (K x) (q.grad x) by
      ext i
      simp [matVecMul, Finset.sum_neg_distrib], vecDot_neg_right]

/-- Passing to the limit in the skew-forced Dirichlet equation preserves the
sum in the complete zero-trace graph. The index set can be arbitrary. -/
theorem hasSum_skew_poisson {ι : Type*} [NeZero d] (hU : IsOpenBoundedConvexDomain U)
    (K : Vec d → Mat d)
    (hK : ∀ i j, MemLp (fun x ↦ K x i j) ⊤ (volumeMeasureOn U))
    (hs : ∀ x ∈ U, matTranspose (K x) = -K x)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volumeMeasureOn U, matrixOperatorNorm (K x) ≤ M)
    (v w : H10Function U) (V W : ι → H10Function U)
    (hV : HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (V j)) (ZeroTraceSobolev.ofH10Function v))
    (hw : ∀ t : H10Function U,
      (∫ x in U, vecDot (w.grad x) (t.grad x)) =
        ∫ x in U, vecDot (matVecMul (K x) (v.grad x)) (t.grad x))
    (hW : ∀ j (t : H10Function U),
      (∫ x in U, vecDot ((W j).grad x) (t.grad x)) =
        ∫ x in U, vecDot (matVecMul (K x) ((V j).grad x)) (t.grad x)) :
    HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (W j)) (ZeroTraceSobolev.ofH10Function w) := by
  obtain ⟨P, hP, hPbound⟩ := h10GraphClosedSubmodule_exists_norm_value_le_mul_norm_gradient hU
  have hgraph : ∀ a : ZeroTraceSobolev U, ‖a‖ ≤ (P + 1) * ‖ZeroTraceSobolev.gradient a‖ := by
    intro a
    have hg := (ClosedSubmodule.mem_comap.1 a.2 :
      zeroTraceAmbientEquiv a.1 ∈ (h10GraphClosedSubmodule U).toSubmodule)
    have hp := hPbound _ hg
    change ‖ZeroTraceSobolev.toL2 a‖ ≤ P * ‖ZeroTraceSobolev.gradient a‖ at hp
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [ZeroTraceSobolev.norm_sq_eq, mul_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [mul_pow] at h
    nlinarith only [h, mul_nonneg hP (sq_nonneg ‖ZeroTraceSobolev.gradient a‖)]
  let v₀ := ZeroTraceSobolev.ofH10Function v
  let w₀ := ZeroTraceSobolev.ofH10Function w
  let V₀ := fun j ↦ ZeroTraceSobolev.ofH10Function (V j)
  let W₀ := fun j ↦ ZeroTraceSobolev.ofH10Function (W j)
  have hdiff (S : Finset ι) :
      ‖(∑ j ∈ S, W₀ j) - w₀‖ ≤ (P + 1) * M * ‖(∑ j ∈ S, V₀ j) - v₀‖ := by
    let a := (∑ j ∈ S, W₀ j) - w₀
    let b := (∑ j ∈ S, V₀ j) - v₀
    obtain ⟨q, _, hq⟩ := ZeroTraceSobolev.exists_h10Function hU a
    let F := toHilbertVectorL2OfVecField (memVectorL2_skew_flux hK q.toH1Function.grad_memVectorL2)
    have hpair : ⟪ZeroTraceSobolev.gradient a, ZeroTraceSobolev.gradient a⟫_ℝ =
        -⟪ZeroTraceSobolev.gradient b, F⟫_ℝ := by
      nth_rw 2 [← hq]
      change ⟪ZeroTraceSobolev.gradient ((∑ j ∈ S, W₀ j) - w₀),
        q.toH1Function.gradToHilbertVectorL2⟫_ℝ = _
      simp only [b, map_sub, map_sum, inner_sub_left, sum_inner, W₀, V₀, w₀, v₀,
        skew_pairing_graph hU.isOpen hK hs v w q hw,
        skew_pairing_graph hU.isOpen hK hs (V _) (W _) q (hW _),
        F, Finset.sum_neg_distrib]
      ring
    have hF := norm_skew_flux_le hK q.toH1Function.grad_memVectorL2 hM hb
    change ‖F‖ ≤ M * ‖q.toH1Function.gradToHilbertVectorL2‖ at hF
    rw [hq] at hF
    have h₂ : ‖ZeroTraceSobolev.gradient a‖ ^ 2 ≤
        (M * ‖ZeroTraceSobolev.gradient b‖) * ‖ZeroTraceSobolev.gradient a‖ := by
      calc
        _ = |⟪ZeroTraceSobolev.gradient b, F⟫_ℝ| := by
          rw [← abs_neg, ← hpair, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
        _ ≤ _ := (abs_real_inner_le_norm _ _).trans (by
          rw [mul_comm M, mul_assoc]
          exact mul_le_mul_of_nonneg_left hF (norm_nonneg _))
    have hg : ‖ZeroTraceSobolev.gradient a‖ ≤ M * ‖ZeroTraceSobolev.gradient b‖ := by
      rcases (norm_nonneg (ZeroTraceSobolev.gradient a)).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · exact le_of_mul_le_mul_right (by rwa [← pow_two]) h0
    change ‖a‖ ≤ (P + 1) * M * ‖b‖
    rw [mul_assoc]
    exact (hgraph a).trans (mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left (ZeroTraceSobolev.norm_gradient_le b) hM)) (by positivity))
  change Tendsto (fun S : Finset ι ↦ ∑ j ∈ S, W₀ j) atTop (𝓝 w₀)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hv := tendsto_iff_norm_sub_tendsto_zero.mp hV
  have hlim := tendsto_const_nhds (x := (P + 1) * M) |>.mul hv
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hdiff hlim

end AZCondensed.Necas
