module

public import QuenchedIntermittency.Flat.Analytic.Step1.Bound
public import QuenchedIntermittency.Flat.Analytic.Setup.Limit
import IntermittentField.Inviscid.Measure.Total

/-! # The operator `𝓡 : X^d →L X` from the bounds of `u_g` (`07-flat.tex`, Step 1)

If every `u_g` (`qiflatS1_sol`) has a continuous representative `v` on `D̄`, zero on `∂D`, with
`|v| ≤ C ‖g‖` and `|v x - v z| ≤ C ‖g‖ dist x z ^ θ`, `θ > 1/2` (`QIS1Rep`, the output of
`qiflatS1_exists_bound`), then `g ↦ v_g|_{D̄}` is a continuous linear map `X^d → X`
(`qiflatS1_exists_clm`). Linearity holds because two continuous functions on `D̄` which agree a.e.
in the open set `D` agree on `D̄`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling Set

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- `v` is the continuous representative of `u_g`, zero on `∂D`, with the bounds
`|v| ≤ C ‖g‖` and `|v x - v z| ≤ C ‖g‖ dist x z ^ θ` on `D̄`. -/
@[expose] def QIS1Rep (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (C θ : ℝ) (g : Fin d → qiLittleHolder d) (v : Vec d → ℝ) : Prop :=
  v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] qiflatS1_sol a ha g ∧
    ContinuousOn v (closure (cube (0 : Vec d) 0)) ∧
    (∀ x ∈ closure (cube (0 : Vec d) 0) \ cube (0 : Vec d) 0, v x = 0) ∧
    (∀ x ∈ closure (cube (0 : Vec d) 0), |v x| ≤ C * ‖g‖) ∧
    ∀ x ∈ closure (cube (0 : Vec d) 0), ∀ z ∈ closure (cube (0 : Vec d) 0),
      |v x - v z| ≤ C * ‖g‖ * dist x z ^ θ

omit [NeZero d] in
theorem qiflatS1_eqOn_closure {v w : Vec d → ℝ}
    (hv : ContinuousOn v (closure (cube (0 : Vec d) 0)))
    (hw : ContinuousOn w (closure (cube (0 : Vec d) 0)))
    (h : v =ᵐ[volume.restrict (cube (0 : Vec d) 0)] w) :
    EqOn v w (closure (cube (0 : Vec d) 0)) := by
  have hopen : IsOpen (cube (0 : Vec d) 0) := by
    rw [IntermittentField.ivmeasA_cube_zero]; exact Metric.isOpen_ball
  exact (Measure.eqOn_open_of_ae_eq h hopen (hv.mono subset_closure)
    (hw.mono subset_closure)).of_subset_closure hv hw subset_closure subset_rfl

private theorem qiflatS1_mem_closure (x : qiholder_Dbar d) :
    (x : Vec d) ∈ closure (cube (0 : Vec d) 0) := by
  rw [qiflatS1_closure_cube]; exact x.2

omit [NeZero d] in
private theorem qiflatS1_little_add_smul (c : ℝ) (u w : qiLittleHolder d) (x : qiholder_Dbar d) :
    (c • u + w) x = c * u x + w x := rfl

/-- **Step 1 of Proposition 9.2.** If every `u_g` has a representative as in `QIS1Rep`, with
`θ > 1/2`, then there is a continuous linear map `𝓡 : X^d → X` with `𝓡 g = v_g` on `D̄`, and
`|𝓡 g| ≤ C ‖g‖`, `|𝓡 g x - 𝓡 g y| ≤ C ‖g‖ dist x y ^ θ`. -/
theorem qiflatS1_exists_clm {a : CoeffField d}
    {ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a} {C θ : ℝ} (hC : 0 ≤ C) (hθ : 1 / 2 < θ)
    (H : ∀ g : Fin d → qiLittleHolder d, ∃ v, QIS1Rep a ha C θ g v) :
    ∃ R : (Fin d → qiLittleHolder d) →L[ℝ] qiLittleHolder d,
      (∀ g x, |R g x| ≤ C * ‖g‖) ∧ (∀ g x y, |R g x - R g y| ≤ C * ‖g‖ * dist x y ^ θ) ∧
        ∀ g, ∃ v, QIS1Rep a ha C θ g v ∧ ∀ x : qiholder_Dbar d, R g x = v x := by
  choose v hv using H
  have hM : ∀ g (x : qiholder_Dbar d), |v g x| ≤ C * ‖g‖ := fun g x ↦
    (hv g).2.2.2.1 _ (qiflatS1_mem_closure x)
  have hL : ∀ g (x y : qiholder_Dbar d), |v g x - v g y| ≤ C * ‖g‖ * dist x y ^ θ :=
    fun g x y ↦ (hv g).2.2.2.2 _ (qiflatS1_mem_closure x) _ (qiflatS1_mem_closure y)
  have hCg : ∀ g : Fin d → qiLittleHolder d, 0 ≤ C * ‖g‖ := fun g ↦ by positivity
  let R0 : (Fin d → qiLittleHolder d) → qiLittleHolder d := fun g ↦
    qiholder_mkLittle hθ (fun x : qiholder_Dbar d ↦ v g x) (hM g) (hCg g) (hL g)
  have hR0 : ∀ g (x : qiholder_Dbar d), R0 g x = v g x := fun g x ↦ rfl
  have hlin : ∀ (c : ℝ) g h, R0 (c • g + h) = c • R0 g + R0 h := fun c g h ↦ by
    refine Subtype.ext (qiholder_ext fun x ↦ ?_)
    have h1 := qiflatS1_eqOn_closure (v := v (c • g + h)) (w := fun y ↦ c * v g y + v h y)
      (hv _).2.1 ((((hv g).2.1).const_smul c).add (hv h).2.1)
      (((hv _).1.trans ((qiflatS1_sol_add_smul a ha c g h).trans ?_)))
      (qiflatS1_mem_closure x)
    · show R0 (c • g + h) x = (c • R0 g + R0 h) x
      rw [qiflatS1_little_add_smul, hR0, hR0, hR0]
      exact h1
    · filter_upwards [(hv g).1, (hv h).1] with y hy1 hy2
      rw [hy1, hy2]
  have h0 : R0 0 = 0 := Subtype.ext (qiholder_ext fun x ↦ by
    have := hM 0 x
    rw [norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this)
  let R : (Fin d → qiLittleHolder d) →ₗ[ℝ] qiLittleHolder d :=
    { toFun := R0
      map_add' := fun g h ↦ by simpa using hlin 1 g h
      map_smul' := fun c g ↦ by simpa [h0] using hlin c g 0 }
  refine ⟨qiflatA_mkCLM hθ.le hC R (fun g x ↦ hM g x) fun g x y ↦ hL g x y, hM, hL, fun g ↦
    ⟨v g, hv g, fun x ↦ hR0 g x⟩⟩

end QuenchedIntermittency.Flat
