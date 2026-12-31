module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Tensor.Gaussian.SecondMoments
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # The symmetric part of a Brownian motion on `sl(d)`

`sections/06-pf-brownian.tex:47`: `𝐒 = S_𝐆 = (𝐆 + 𝐆ᵗ)/2` is a Brownian motion on `𝔭` with covariance
`𝖢(σ_S², 0)`, because `tr 𝐆 = 0`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The symmetric part `(G + Gᵗ)/2` of a matrix process (`= S_G` when `tr G = 0`). -/
@[expose] noncomputable def gramSym (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (G t ω + (G t ω)ᵀ)

private theorem integral_add4 {a b c e : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (he : Integrable e P) :
    ∫ ω, (a ω + b ω + c ω + e ω) ∂P = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P + ∫ ω, e ω ∂P := by
  rw [integral_add (f := fun ω => a ω + b ω + c ω) (g := e) (by exact (ha.add hb).add hc) he,
    integral_add (f := fun ω => a ω + b ω) (g := c) (by exact ha.add hb) hc, integral_add ha hb]

private theorem hasCov_gramSym [IsFiniteMeasure P] {X : Ω → Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (h : HasCov P X (fun i j k l => c * isoTensor d σS2 σΩ2 i j k l)) :
    HasCov P (fun ω => (1 / 2 : ℝ) • (X ω + (X ω)ᵀ))
      (fun i j k l => c * isoTensor d σS2 0 i j k l) := by
  have hm := h.1
  have hint (i j k l : Fin d) : Integrable (fun ω => X ω i j * X ω k l) P :=
    (hm i j).1.integrable_mul (hm k l).1
  have hcov (i j k l : Fin d) : ∫ ω, X ω i j * X ω k l ∂P = c * isoTensor d σS2 σΩ2 i j k l :=
    congrFun (congrFun (congrFun (congrFun h.2 i) j) k) l
  refine ⟨fun i j => ⟨?_, ?_⟩, ?_⟩
  · simpa only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul, Pi.add_apply] using
      ((hm i j).1.add (hm j i).1).const_mul (1 / 2 : ℝ)
  · simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
    rw [integral_const_mul, integral_add ((hm i j).1.integrable one_le_two)
      ((hm j i).1.integrable one_le_two), (hm i j).2, (hm j i).2]
    simp
  · funext i j k l
    change ∫ ω, ((1 / 2 : ℝ) • (X ω + (X ω)ᵀ)) i j * ((1 / 2 : ℝ) • (X ω + (X ω)ᵀ)) k l ∂P = _
    have e (ω : Ω) : ((1 / 2 : ℝ) • (X ω + (X ω)ᵀ)) i j * ((1 / 2 : ℝ) • (X ω + (X ω)ᵀ)) k l =
        (1 / 4 : ℝ) * (X ω i j * X ω k l + X ω i j * X ω l k + X ω j i * X ω k l +
          X ω j i * X ω l k) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_add4 (hint _ _ _ _) (hint _ _ _ _) (hint _ _ _ _) (hint _ _ _ _),
      hcov, hcov, hcov, hcov]
    simp only [isoTensor, lambdaOmega, mul_zero, zero_div, sub_zero, add_zero]
    simp only [eq_comm]
    ring

/-- The symmetric part of a Brownian motion on `sl(d)` is a Brownian motion on `𝔭`: it has the
covariance `𝖢(σ_S², 0)`. -/
theorem isSlBrownian_gramSym (hG : IsSlBrownian P G σS2 σΩ2) :
    IsSlBrownian P (gramSym G) σS2 0 := by
  have := hG.gaussian.isProbabilityMeasure
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M i j => (M i j + M j i) / 2
      map_add' := fun M N => by funext i j; simp only [Pi.add_apply]; ring
      map_smul' := fun a M => by funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      cont := by fun_prop }
  have hL (t : ℝ≥0) (ω : Ω) : gramSym G t ω = L (G t ω) := by
    ext i j
    simp only [gramSym, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
    change _ = (G t ω i j + G t ω j i) / 2
    ring
  have hf : gramSym G = fun t ω => L (G t ω) := funext fun t => funext fun ω => hL t ω
  rw [hf]
  refine ⟨fun t => L.measurable.comp (hG.measurable t), fun ω => L.continuous.comp (hG.continuous ω),
    hG.zero.mono fun ω hω => (by rw [hω]; exact L.map_zero), fun t ω => ?_, IsGaussianProcess.comp_left (fun _ => L) hG.gaussian,
    HasIndepIncrements.map L hG.indepIncrements, fun t => ?_⟩
  · rw [← hL]
    simp only [gramSym]
    rw [trace_smul, trace_add, trace_transpose, hG.traceless]
    simp
  · exact (funext fun ω => (hL t ω).symm ▸ rfl : gramSym G t = fun ω => L (G t ω)) ▸ hasCov_gramSym (hG.cov t)

end MatrixChaos
