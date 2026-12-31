module

public import AnomalousScaling.Exports.ShellPolish
public import AnomalousScaling.Model.Core.Model
public import ScalarMultifractal.Stationary.State.Chain
import AnomalousScaling.Prelim.Shell.ScaleLaw

/-! # The shells seen from the visited cubes (Section 10b.1, Steps 1 and 2)

Source: `sections/10b-heights.tex:12` and `26-28`. From a cube of scale `k` and centre `z` the `s`th shell is
`3^{-γ(k+s)} j_{k+s}(z + 3^{k+s} ·)`. The child with the digit `i` has the scale `k - 1` and the centre
`z + 3^{k-1} i`, so its `s`th shell is `g_{s-1}(· + 3^{-s} i)`. Each shell of a cube has the law `ρ` of
`j_0`, and for a fixed `s` the `s`th shells of cubes of different scales are independent. The digits are indexed by a finite type `A` with values `val : A → ℝ^d`; in the
application `A = {-1, 0, 1}^d`, and the central cube `A_*` has `k = -2` and `z = 0`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling

namespace ScalarMultifractal.Stationary

variable {d : ℕ}

/-- The shells of the child with the digit `e`. -/
@[expose] noncomputable def childShells (e : Vec d) (g : ℤ → ShellField d) : ℤ → ShellField d :=
  fun s ↦ ShellField.translate ((3 : ℝ) ^ (-s) • e) (g (s - 1))

theorem continuous_childShells (e : Vec d) : Continuous (childShells e) :=
  continuous_pi fun s ↦ (ShellField.continuous_translate _).comp (continuous_apply (s - 1))

/-- The shells seen from the cube of scale `k` and centre `z`. -/
@[expose] noncomputable def cubeShells (γ : ℝ) (ω : ℤ → ShellField d) (k : ℤ) (z : Vec d) :
    ℤ → ShellField d :=
  fun s ↦ ShellField.rescale ((3 : ℝ) ^ (γ * ((k + s : ℤ) : ℝ)))⁻¹ ((3 : ℝ) ^ (k + s))
    (ShellField.translate z (ω (k + s)))

theorem cubeShells_apply (γ : ℝ) (ω : ℤ → ShellField d) (k : ℤ) (z : Vec d) (s : ℤ) (x : Vec d) :
    cubeShells γ ω k z s x =
      ((3 : ℝ) ^ (γ * ((k + s : ℤ) : ℝ)))⁻¹ • ω (k + s) ((3 : ℝ) ^ (k + s) • x + z) := rfl

/-- The shells of a child cube. -/
theorem childShells_cubeShells (γ : ℝ) (ω : ℤ → ShellField d) (k : ℤ) (z e : Vec d) :
    childShells e (cubeShells γ ω k z) = cubeShells γ ω (k - 1) (z + (3 : ℝ) ^ (k - 1) • e) := by
  funext s
  refine ShellField.ext fun x ↦ ?_
  rw [childShells, ShellField.translate_apply, cubeShells_apply, cubeShells_apply,
    show k - 1 + s = k + (s - 1) by ring, smul_add, smul_smul, ← zpow_add₀ three_ne_zero,
    show k + (s - 1) + -s = k - 1 by ring]
  congr 2
  abel

variable {A : Type*} [MeasurableSpace A] [Nonempty A]

/-- The centre of the cube of scale `k - n` visited along `α`, from the cube of scale `k` and centre `z`. -/
@[expose] noncomputable def cubeCentre (val : A → Vec d) (k : ℤ) (z : Vec d) (α : ℕ → A) (n : ℕ) : Vec d :=
  z + ∑ j ∈ Finset.range n, (3 : ℝ) ^ (k - 1 - j) • val (α j)

/-- **The states at the visited cubes.** The chain from the shells of the cube of scale `k` and centre
`z` gives the shells of the visited cubes. -/
theorem states_snd_cubeShells (val : A → Vec d) (γ : ℝ) (ω : ℤ → ShellField d) (k : ℤ) (z : Vec d)
    (P : AddressLaw A) (α : ℕ → A) (n : ℕ) :
    (states (fun i ↦ childShells (val i)) (P, cubeShells γ ω k z) α n).2 =
      cubeShells γ ω (k - n) (cubeCentre val k z α n) := by
  induction n with
  | zero => simp [states, cubeCentre]
  | succ n ih =>
    change childShells (val (α n)) (states (fun i ↦ childShells (val i)) (P, cubeShells γ ω k z) α n).2 = _
    rw [ih, childShells_cubeShells, cubeCentre, cubeCentre, Finset.sum_range_succ, add_assoc,
      show k - ((n + 1 : ℕ) : ℤ) = k - n - 1 by push_cast; ring, show k - 1 - (n : ℤ) = k - n - 1 by ring]

/-- The law of each shell of each cube is the law of `j_0`. -/
theorem map_cubeShells (M : ABKModel d) (k : ℤ) (z : Vec d) (s : ℤ) :
    M.P.toMeasure.map (fun ω ↦ cubeShells M.gamma ω k z s) = (ShellField.zeroShellLaw M.P).toMeasure := by
  set r := (3 : ℝ) ^ (k + s) with hr
  have hr0 : r ≠ 0 := (zpow_pos (by norm_num) _).ne'
  set c := ((3 : ℝ) ^ (M.gamma * ((k + s : ℤ) : ℝ)))⁻¹ with hc
  have h (ω : ℤ → ShellField d) : cubeShells M.gamma ω k z s =
      ShellField.translate (r⁻¹ • z) (ShellField.rescale c r (ω (k + s))) := by
    refine ShellField.ext fun x ↦ ?_
    rw [cubeShells_apply, ShellField.translate_apply]
    change _ = c • ω (k + s) (r • (x + r⁻¹ • z))
    rw [smul_add, smul_inv_smul₀ hr0]
  have hm : Measurable fun ω : ℤ → ShellField d ↦ ShellField.rescale c r (ω (k + s)) :=
    (ShellField.continuous_rescale c r).measurable.comp (measurable_pi_apply _)
  rw [show (fun ω ↦ cubeShells M.gamma ω k z s) = ShellField.translate (r⁻¹ • z) ∘
      fun ω : ℤ → ShellField d ↦ ShellField.rescale c r (ω (k + s)) from funext h,
    ← Measure.map_map (ShellField.measurable_translate _) hm,
    AnomalousScaling.Prelim.Shell.map_normalizedShell_eq_zero M (k + s)]
  exact M.J1.stationary _

/-- The shells of cubes of different scales, one for each cube, are independent. -/
theorem iIndepFun_cubeShells (M : ABKModel d) (γ : ℝ) (k s : ℤ) (z : ℕ → Vec d) :
    iIndepFun (fun (j : ℕ) ω ↦ cubeShells γ ω (k - j) (z j) s) M.P.toMeasure := by
  have h := M.shellPrefix.independent.precomp (g := fun j : ℕ ↦ k - (j : ℤ) + s) fun i j hij ↦ by
    simpa using hij
  exact h.comp (fun j F ↦ ShellField.rescale ((3 : ℝ) ^ (γ * ((k - (j : ℤ) + s : ℤ) : ℝ)))⁻¹
    ((3 : ℝ) ^ (k - (j : ℤ) + s)) (ShellField.translate (z j) F)) fun j ↦
      ((ShellField.continuous_rescale _ _).comp (ShellField.continuous_translate _)).measurable

theorem measurable_cubeShells (γ : ℝ) (k : ℤ) (z : Vec d) (s : ℤ) :
    Measurable fun ω : ℤ → ShellField d ↦ cubeShells γ ω k z s :=
  ((ShellField.continuous_rescale _ _).comp (ShellField.continuous_translate _)).measurable.comp
    (measurable_pi_apply _)

end ScalarMultifractal.Stationary
