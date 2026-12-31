module

public import AnomalousScaling.Ext.Statements.FractionalMorrey
public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLp
public import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDual
import AnomalousScaling.Ext.Statements.DualOscillation
import Homogenization.Sobolev.Fractional.CongruenceAE
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Homogenization.Sobolev.Fractional.ExactOverlapScalarPComparison

/-!
# The fractional Nečas inequality for zero-trace functions

ABK26, (C.7), for all `1 < p < ∞`, `0 < s ≤ 1/2` and `u ∈ H¹₀(□_m)`:
`‖u‖_{W^{1-s,p}(□_m)} ≤ C(p, d) s⁻¹ ‖∇u‖_{W^{-s,p}(□_m)}`.

The paper prints the factor `s^{-1/p}`. That is false as `s → 0`, because the seminorm (C.1) is not
normalized by a power of the order. Take `u(x) = φ(x) 3^{-k} sin(3^k x₁)` in the unit cube with a
cutoff `φ` and `k` of the order `1/s`. The seminorm of `u` of the order `1 - s` is at least
`c s^{-1/p}`, whereas averaging over the scales `3^{-j}`, `j ≤ k/2`, at which a test function can be
mollified gives `‖∇u‖_{W^{-s,p}} ≤ C s^{1-1/p}`. The constant is therefore at least `c/s`, and the
factor `s⁻¹` below is optimal.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The seminorm (C.1) for a function which is a.e. equal to a measurable one is at most the seminorm
with the distance of the maximum norm. -/
private theorem fractionalESeminorm_le (Q : TriadicCube d) {s : ℝ} (hs : 0 < s)
    (p : FiniteLpExponent) {u v : Vec d → ℝ} (huv : u =ᵐ[cubeMeasure Q] v) (hv : Measurable v) :
    fractionalESeminorm Q s p.exponent.toReal u ≤
      Gagliardo.cubeGagliardoESeminorm Q s p.exponent v := by
  have hp0 : 0 < p.exponent.toReal := p.toReal_pos
  have : SFinite (cubeMeasure Q) := by
    unfold cubeMeasure
    infer_instance
  have hfst : (fun z : Vec d × Vec d ↦ u z.1) =ᵐ[Gagliardo.gagliardoCubeMeasure Q]
      fun z ↦ v z.1 := by
    rw [Gagliardo.gagliardoCubeMeasure]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Gagliardo.ae_normalizedCubeMeasure_iff.2 huv)
  have hsnd : (fun z : Vec d × Vec d ↦ u z.2) =ᵐ[Gagliardo.gagliardoCubeMeasure Q]
      fun z ↦ v z.2 := by
    rw [Gagliardo.gagliardoCubeMeasure]
    exact Measure.quasiMeasurePreserving_snd.ae_eq_comp huv
  have hker : AEStronglyMeasurable (Gagliardo.gagliardoKernel s p.exponent v)
      (Gagliardo.gagliardoCubeMeasure Q) :=
    (((measurable_fst.dist measurable_snd).pow_const _).smul
      ((hv.comp measurable_fst).sub (hv.comp measurable_snd))).aestronglyMeasurable
  rw [fractionalESeminorm, Gagliardo.Internal.cubeGagliardoESeminorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne hker]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [hfst, hsnd] with z h1 h2
  rw [h1, h2, Gagliardo.gagliardoKernel_apply, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  rcases eq_or_ne z.1 z.2 with h | h
  · simp [h, hp0]
  · have hd : 0 < dist z.1 z.2 := dist_pos.2 h
    have he : 0 < euclideanDist z.1 z.2 := hd.trans_le (dist_le_euclideanDist _ _)
    rw [mul_comm]
    gcongr
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hd.le _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hd.le _) hp0.le, ← Real.rpow_mul hd.le,
      ENNReal.ofReal_rpow_of_pos he]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : -Gagliardo.kernelExponent d s p.exponent * p.exponent.toReal =
        -(d + s * p.exponent.toReal) := by
      rw [Gagliardo.kernelExponent]
      field_simp
      ring
    rw [h3]
    exact Real.rpow_le_rpow_of_nonpos hd (dist_le_euclideanDist _ _)
      (neg_nonpos.2 (by positivity))

/-- The oscillation on an overlapping cube depends on the a.e. class only. -/
private theorem overlapOscillation_congr {Q S : TriadicCube d} {j : ℕ} {p : ℝ≥0∞}
    (hS : S ∈ ScalarOverlap.centersAtDepth Q j) {u v : Vec d → ℝ} (h : u =ᵐ[cubeMeasure Q] v) :
    overlapOscillation S p u = overlapOscillation S p v := by
  have h1 : u =ᵐ[ScalarOverlap.normalizedCubeMeasure S] v :=
    Measure.ae_smul_measure (Gagliardo.ae_overlap_of_ae_cube hS h) _
  rw [overlapOscillation, overlapOscillation, integral_congr_ae h1]
  exact eLpNorm_congr_ae (h1.sub (ae_eq_refl _))

/-- ABK26, (C.7), with the factor `s⁻¹` in place of the printed `s^{-1/p}` (see the header): for
`0 < s ≤ 1/2`, `1 < p < ∞` and `u ∈ H¹₀(□_m)` with gradient `G`, the norm of `u` in
`W^{1-s,p}(□_m)`, that is, `3^{-(1-s)m} ‖u‖_{L^p}` plus the seminorm (C.1), is at most
`C(p, d) s⁻¹ ‖∇u‖_{W^{-s,p}(□_m)}`. If the right side is infinite, there is nothing to prove. -/
theorem exists_fractional_necas (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (s : FractionalOrder), s.1 ≤ 1 / 2 →
      ∀ (u : H10Function (openCubeSet (originCube d m)))
        (G : CubeEuclideanLpField (originCube d m) FiniteLpExponent.two),
        G.toField = u.toH1Function.grad →
        ENNReal.ofReal (cubeScaleFactor (originCube d m) ^ (-(1 - s.1))) *
              eLpNorm (fun x ↦ u.toH1Function x) p.exponent
                (normalizedCubeMeasure (originCube d m)) +
            fractionalESeminorm (originCube d m) (1 - s.1) p.exponent.toReal
              (fun x ↦ u.toH1Function x) ≤
          ENNReal.ofReal (C / s.1) *
            cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_zeroTrace_le_smoothDual d p
  obtain ⟨C₂, hC₂, h₂⟩ := exists_overlapBesovSeminorm_zeroTrace_le_smoothDual d p
  set K : ℝ := 2 ^ 3 * 3 ^ (3 * d + 2) with hK
  have hKe : Gagliardo.gagliardoBesovLowerConstant d = ENNReal.ofReal K := by
    rw [Gagliardo.gagliardoBesovLowerConstant, hK, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hK0 : 0 < K := by positivity
  refine ⟨C₁ + K * C₂, by positivity, fun m s hs2 u G hG ↦ ?_⟩
  have hs := s.2.1
  set D := cubeEuclideanNegativeWspSmoothDualENorm (originCube d m) s p G with hDdef
  rcases eq_or_ne D ∞ with hD | hD
  · rw [hD, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hL : 0 < cubeScaleFactor (originCube d m) := Gagliardo.cubeScaleFactor_pos' _
  have hLp := h₁ m s hs2 u G hG hD
  have hB := h₂ m s hs2 u G hG hD
  have hmem : MemLp (fun x ↦ u.toH1Function x) p.exponent
      (normalizedCubeMeasure (originCube d m)) :=
    hLp.trans_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD).lt_top
  -- a measurable representative
  obtain ⟨v, hv, huv⟩ := hmem.aestronglyMeasurable.aemeasurable
  have huv' : (fun x ↦ u.toH1Function x) =ᵐ[cubeMeasure (originCube d m)] v :=
    Gagliardo.ae_normalizedCubeMeasure_iff.1 huv
  have hvmem := hmem.ae_eq huv
  let t : FractionalOrder := ⟨1 - s.1, by linarith, by linarith⟩
  have hvi := exactOverlapScalarPIntegrableOfMemLp (originCube d m) p hvmem
  have hBv : overlapBesovSeminorm (originCube d m) (1 - s.1) p.exponent p.exponent v =
      overlapBesovSeminorm (originCube d m) (1 - s.1) p.exponent p.exponent
        (fun x ↦ u.toH1Function x) := by
    rw [overlapBesovSeminorm, overlapBesovSeminorm]
    congr 1
    funext j
    congr 1
    refine le_antisymm (finsetMeanNorm_mono _ fun S hS ↦ le_of_eq ?_)
      (finsetMeanNorm_mono _ fun S hS ↦ le_of_eq ?_)
    · exact overlapOscillation_congr hS huv'.symm
    · exact overlapOscillation_congr hS huv'
  have hexp : (exactOverlapScalarPParameters t p).pExponent = p.exponent :=
    ENNReal.ofReal_toReal p.lt_top.ne
  have hexq : (exactOverlapScalarPParameters t p).qExponent = p.exponent :=
    ENNReal.ofReal_toReal p.lt_top.ne
  have hex := overlapBesovSeminorm_eq_exactOverlapFiniteSeminorm
    (exactOverlapScalarPParameters t p) (originCube d m) hvi
  rw [hexp, hexq] at hex
  have hgag := gagliardo_rpow_le_exactOverlapScalarPSeminorm t p (originCube d m) v hvi hv hvmem
  rw [← ENNReal.mul_rpow_of_nonneg _ _ p.toReal_pos.le,
    ENNReal.rpow_le_rpow_iff p.toReal_pos, ← hex, hKe] at hgag
  have hsemi : fractionalESeminorm (originCube d m) (1 - s.1) p.exponent.toReal
      (fun x ↦ u.toH1Function x) ≤ ENNReal.ofReal (K * (C₂ / s.1)) * D := by
    refine (fractionalESeminorm_le _ (by linarith) p huv' hv).trans (hgag.trans ?_)
    rw [ENNReal.ofReal_mul hK0.le, mul_assoc]
    exact mul_le_mul_right (hBv.le.trans hB) _
  have hlow : ENNReal.ofReal (cubeScaleFactor (originCube d m) ^ (-(1 - s.1))) *
      eLpNorm (fun x ↦ u.toH1Function x) p.exponent (normalizedCubeMeasure (originCube d m)) ≤
        ENNReal.ofReal (C₁ / s.1) * D := by
    refine (mul_le_mul_right hLp _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), mul_left_comm,
      ← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero, mul_one]
  refine (add_le_add hlow hsemi).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end AnomalousScaling
