module

public import IntermittentField.Second.Spectrum.Struct
public import IntermittentField.Frozen.Defs.shellResponseC1

/-! # The profiles of one shell (`sections/10-second.tex:101-109`)

`J` has the law `μ₀`; `k` is the direction of the derivative in the mark (`e₂` in the source) and `e`
the column of `J` whose potential is marked (`e₁` in the source).

* `soloc_J`, `soloc_U`, `soloc_W`: the profiles in the cube, (e.second.profiles);
* `soloc_Jinf`, `soloc_Uinf`, `soloc_Winf`: the profiles of the whole space, given by their Fourier
  transforms (e.second.fourier). With `n = p/|p|`, the transforms are `soloc_Jhat`, `-i soloc_Uhat`
  and `soloc_What`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `f_s(p) = s^d f_*(s|p|)`. -/
@[expose] def soloc_f (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (s : ℝ) (p : Vec d) : ℝ :=
  s ^ d * sospecF μ₀ hd (s * Book.Ch02.vecNorm p)

/-- `n_i = p_i/|p|`. -/
@[expose] def soloc_n (p : Vec d) (i : Fin d) : ℝ := p i / Book.Ch02.vecNorm p

/-- The component `b` of `e^⊥ = e - n_e n`. -/
@[expose] def soloc_perp (e : Fin d) (p : Vec d) (b : Fin d) : ℝ :=
  (if b = e then 1 else 0) - soloc_n p e * soloc_n p b

/-- `Ĵ^∞_s = -n_k (n ⊗ e - e ⊗ n) f_s`. -/
@[expose] def soloc_Jhat (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) (s : ℝ)
    (p : Vec d) (a b : Fin d) : ℝ :=
  -soloc_n p k * (soloc_n p a * (if b = e then 1 else 0) -
    (if a = e then 1 else 0) * soloc_n p b) * soloc_f μ₀ hd s p

/-- `Û^∞_s = -i soloc_Uhat`, with `soloc_Uhat = (p_k/|p|²) e^⊥ f_s`. -/
@[expose] def soloc_Uhat (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) (s : ℝ)
    (p : Vec d) (b : Fin d) : ℝ :=
  p k / Book.Ch02.vecNorm p ^ 2 * soloc_perp e p b * soloc_f μ₀ hd s p

/-- `Ŵ^∞_s = n_k (n ⊗ e^⊥) f_s`. -/
@[expose] def soloc_What (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) (s : ℝ)
    (p : Vec d) (a b : Fin d) : ℝ :=
  soloc_n p k * soloc_n p a * soloc_perp e p b * soloc_f μ₀ hd s p

/-- `𝖩^∞_s`, the inverse Fourier transform of `soloc_Jhat`. -/
@[expose] def soloc_Jinf (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) (s : ℝ)
    (z : Vec d) : Mat d :=
  Matrix.of fun a b ↦ ((2 * Real.pi) ^ d)⁻¹ *
    ∫ p : Vec d, Real.cos (p ⬝ᵥ z) * soloc_Jhat μ₀ hd k e s p a b

/-- `𝖴^∞_s`, the inverse Fourier transform of `-i soloc_Uhat`. -/
@[expose] def soloc_Uinf (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) (s : ℝ)
    (z : Vec d) : Vec d :=
  fun b ↦ ((2 * Real.pi) ^ d)⁻¹ * ∫ p : Vec d, Real.sin (p ⬝ᵥ z) * soloc_Uhat μ₀ hd k e s p b

/-- `𝖶^∞_s`, the inverse Fourier transform of `soloc_What`. -/
@[expose] def soloc_Winf (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (k e : Fin d) (s : ℝ)
    (z : Vec d) : Mat d :=
  Matrix.of fun a b ↦ ((2 * Real.pi) ^ d)⁻¹ *
    ∫ p : Vec d, Real.cos (p ⬝ᵥ z) * soloc_What μ₀ hd k e s p a b

/-- The datum `J(·/s) e_b`. -/
@[expose] def soloc_datum (s : ℝ) (b : Fin d) (j : ShellField d) : Vec d → Vec d :=
  fun w ↦ j (s⁻¹ • w) *ᵥ Pi.single b 1

/-- The mark `L_(s) = ∂_k ψ^e_(s)(x)`. -/
@[expose] def soloc_L [NeZero d] (k e : Fin d) (s : ℝ) (x : Vec d) (j : ShellField d) : ℝ :=
  fderiv ℝ (shellResponseC1 (soloc_datum s e j)) x (Pi.single k 1)

/-- `𝖩_s(y) = E[J(y/s) L_(s)]`. -/
@[expose] def soloc_J [NeZero d] (μ₀ : Measure (ShellField d)) (k e : Fin d) (s : ℝ)
    (x y : Vec d) : Mat d :=
  Matrix.of fun a b ↦ ∫ j, j (s⁻¹ • y) a b * soloc_L k e s x j ∂μ₀

/-- `𝖴_s(y) = E[ψ_(s)(y) L_(s)]`. -/
@[expose] def soloc_U [NeZero d] (μ₀ : Measure (ShellField d)) (k e : Fin d) (s : ℝ)
    (x y : Vec d) : Vec d :=
  fun b ↦ ∫ j, shellResponseC1 (soloc_datum s b j) y * soloc_L k e s x j ∂μ₀

/-- `(𝖶_s)_{ab} = ∂_a 𝖴_s^b`. -/
@[expose] def soloc_W [NeZero d] (μ₀ : Measure (ShellField d)) (k e : Fin d) (s : ℝ)
    (x y : Vec d) : Mat d :=
  Matrix.of fun a b ↦ fderiv ℝ (fun z ↦ soloc_U μ₀ k e s x z b) y (Pi.single a 1)

end

end IntermittentField
