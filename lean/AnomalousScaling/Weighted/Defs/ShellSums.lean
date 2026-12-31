module

public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Expansion
public import Algsuperdiff.Assumptions.ShellField.J2Observable

/-!
# The shells above a window

AZ `sections/08-weighted.tex:142-151`: the size `ζ_k(w)` of the shell `k` on `Ω_w = N_{ρ_c+3}(w)`,
the weighted sums of these sizes, and the numbers `q_h`, `θ_1`, `θ_0`.

One definition covers the three weighted sums: `x_w = windowShellSum γ l̄ w`,
`Z^b_w = windowShellSum γ (l_w + h) w` (`:145`), and `Z^◇_w = windowShellSum γ c^◇_w w` (`:388`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- `ζ_k(w) = 3^{-γk} (3^k ‖∇j_k‖_{L^∞(Ω_w)} + 3^{2k} ‖∇²j_k‖_{L^∞(Ω_w)})`, as a function of the
shell `j = j_k`. -/
@[expose] noncomputable def windowShellSize (γ : ℝ) (k : ℤ) (w : Window d) (j : ShellField d) :
    ℝ :=
  (3 : ℝ) ^ (-(γ * k)) *
    ((3 : ℝ) ^ k * sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv j x)) ''
        w.nbhd (rhoC d + 3)) +
      (3 : ℝ) ^ (2 * k) * sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv j x)) ''
        w.nbhd (rhoC d + 3)))

private theorem wtIsBounded_nbhd (w : Window d) (a : ℝ) : Bornology.IsBounded (w.nbhd a) := by
  have h : Bornology.IsBounded w.carrier :=
    (rotCube_isDomain w.rot.2 w.centre w.scale).2.1
  obtain ⟨C, hC⟩ := h.exists_norm_le
  set r := a * Real.sqrt d * (3 : ℝ) ^ w.scale
  refine isBounded_iff_forall_norm_le.2 ⟨C + r, fun x ⟨y, hy, hxy⟩ ↦ ?_⟩
  have hxy' : ‖x - y‖ ≤ r := by
    refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_) hxy.le
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) i
  calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
    _ ≤ C + r := (norm_add_le _ _).trans (add_le_add (hC y hy) hxy')

/-- The norms of `∇j` and `∇²j` are bounded on `Ω_w`. -/
theorem bddAbove_image_nbhd {f : Vec d → ℝ} (hf : Continuous f) (w : Window d) (a : ℝ) :
    BddAbove (f '' w.nbhd a) :=
  ((wtIsBounded_nbhd w a).isCompact_closure.bddAbove_image hf.continuousOn).mono
    (Set.image_mono subset_closure)

private theorem wtOfReal_sSup {f : Vec d → ℝ} {S : Set (Vec d)}
    (hb : BddAbove (f '' S)) : ENNReal.ofReal (sSup (f '' S)) = ⨆ x ∈ S, ENNReal.ofReal (f x) := by
  refine le_antisymm (ENNReal.ofReal_le_of_le_toReal ?_) (iSup₂_le fun x hx ↦
    ENNReal.ofReal_le_ofReal (le_csSup hb (Set.mem_image_of_mem _ hx)))
  have htop : (⨆ x ∈ S, ENNReal.ofReal (f x)) ≠ ∞ := by
    obtain ⟨C, hC⟩ := hb
    exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup₂_le fun x hx ↦
      ENNReal.ofReal_le_ofReal (hC (Set.mem_image_of_mem _ hx)))
  refine Real.sSup_le (fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_) ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_iff_le_toReal htop).1 (le_iSup₂ (f := fun x (_ : x ∈ S) ↦
    ENNReal.ofReal (f x)) x hx)

theorem windowShellSize_nonneg (γ : ℝ) (k : ℤ) (w : Window d) (j : ShellField d) :
    0 ≤ windowShellSize γ k w j := by
  have h1 : 0 ≤ sSup ((fun x ↦ matrixDerivativeNorm (ShellField.deriv j x)) ''
      w.nbhd (rhoC d + 3)) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixDerivativeNorm_nonneg _
  have h2 : 0 ≤ sSup ((fun x ↦ matrixSecondDerivativeNorm (ShellField.secondDeriv j x)) ''
      w.nbhd (rhoC d + 3)) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ matrixSecondDerivativeNorm_nonneg _
  exact mul_nonneg (Real.rpow_nonneg zero_le_three _)
    (add_nonneg (mul_nonneg (zpow_nonneg zero_le_three _) h1)
      (mul_nonneg (zpow_nonneg zero_le_three _) h2))

/-- `ζ_k(w)` is a measurable function of the shell. -/
theorem measurable_windowShellSize (γ : ℝ) (k : ℤ) (w : Window d) :
    Measurable (windowShellSize γ k w) := by
  have h : ∀ f : ShellField d → Vec d → ℝ, (∀ x, Continuous fun j ↦ f j x) →
      (∀ j, Continuous (f j)) → (∀ j x, 0 ≤ f j x) →
      Measurable fun j ↦ sSup (f j '' w.nbhd (rhoC d + 3)) := fun f hf hfx h0 ↦ by
    have e : (fun j ↦ sSup (f j '' w.nbhd (rhoC d + 3))) =
        fun j ↦ (⨆ x ∈ w.nbhd (rhoC d + 3), ENNReal.ofReal (f j x)).toReal := funext fun j ↦ by
      rw [← wtOfReal_sSup (bddAbove_image_nbhd (hfx j) w _), ENNReal.toReal_ofReal]
      exact Real.sSup_nonneg fun _ ⟨x, _, h⟩ ↦ h ▸ h0 j x
    rw [e]
    exact (lowerSemicontinuous_biSup fun x _ ↦
      (ENNReal.continuous_ofReal.comp (hf x)).lowerSemicontinuous).measurable.ennreal_toReal
  refine measurable_const.mul (Measurable.add (measurable_const.mul (h _ (fun x ↦ ?_)
    (fun j ↦ ?_) fun _ _ ↦ matrixDerivativeNorm_nonneg _)) (measurable_const.mul (h _ (fun x ↦ ?_)
      (fun j ↦ ?_) fun _ _ ↦ matrixSecondDerivativeNorm_nonneg _)))
  · exact matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x)
  · exact matrixDerivativeNorm_continuous.comp (ShellField.deriv j).continuous
  · exact matrixSecondDerivativeNorm_continuous.comp (ShellField.continuous_eval_secondDeriv x)
  · exact matrixSecondDerivativeNorm_continuous.comp (ShellField.secondDeriv j).continuous

/-- `∑_{k=l+1}^{top} 3^{-(1-γ)(k-l)} ζ_k(w)`, `l` the scale of `w`; an empty sum is zero. -/
@[expose] noncomputable def windowShellSum (γ : ℝ) (top : ℤ) (w : Window d)
    (ω : ℤ → ShellField d) : ℝ :=
  ∑ k ∈ Finset.Ioc w.scale top,
    (3 : ℝ) ^ (-((1 - γ) * (k - w.scale))) * windowShellSize γ k w (ω k)

theorem windowShellSum_nonneg (γ : ℝ) (top : ℤ) (w : Window d) (ω : ℤ → ShellField d) :
    0 ≤ windowShellSum γ top w ω :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg zero_le_three _) (windowShellSize_nonneg _ _ _ _)

/-- A weighted shell sum is measurable for every `σ`-algebra which makes the `ζ_k(w)` of its
shells measurable. -/
theorem measurable_windowShellSum {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) {top : ℤ}
    {w : Window d} {ω : Ω → ℤ → ShellField d}
    (h : ∀ k ∈ Finset.Ioc w.scale top, Measurable fun t ↦ windowShellSize γ k w (ω t k)) :
    Measurable fun t ↦ windowShellSum γ top w (ω t) :=
  Finset.measurable_fun_sum _ fun k hk ↦ (h k hk).const_mul _

/-- `q_h = 3^{-(1-γ)h}`. -/
@[expose] noncomputable def shellRatio (γ : ℝ) (h : ℕ) : ℝ := (3 : ℝ) ^ (-(1 - γ) * h)

/-- `θ_1 = c_T c_*^{1/2} γ^{-1/2} h^{-1}`. -/
@[expose] noncomputable def thetaOne (cT cstar γ : ℝ) (h : ℕ) : ℝ :=
  cT * Real.sqrt cstar * (Real.sqrt γ)⁻¹ * (h : ℝ)⁻¹

/-- `θ_0 = θ_1 / (2 q_h)`. -/
@[expose] noncomputable def thetaZero (cT cstar γ : ℝ) (h : ℕ) : ℝ :=
  thetaOne cT cstar γ h / (2 * shellRatio γ h)

/-- The base radius of Definition d.root.expansion is `𝔯_* = 2 q_h θ_1`. -/
theorem rStar_eq (cT cstar γ : ℝ) (h : ℕ) :
    rStar cT cstar γ h = 2 * shellRatio γ h * thetaOne cT cstar γ h := by
  unfold rStar shellRatio thetaOne
  ring

end AnomalousScaling.Weighted
