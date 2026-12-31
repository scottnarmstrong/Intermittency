module

public import AnomalousScaling.Prelim.Defs.Rotation
public import IntermittentField.Frozen.Defs.cubeMatrix

/-! # The growth event

The event (e.bsD.growth) of Section 12 of *Quenched intermittency* (`sections/13-bshells.tex:252-256`), its
threshold, and the exponent of the lower bound for its probability. -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.ShellLower

/-- The threshold `T = (1/4) exp (c_g L √γ (N - N_L))` of the growth event. -/
@[expose] noncomputable def growthThreshold (cg γ : ℝ) (L NL N : ℕ) : ℝ :=
  1 / 4 * Real.exp (cg * L * √γ * (N - NL))

/-- The growth event (e.bsD.growth): `|𝔹_{□_n} e₁| ≥ T`, for the cubes `□_n ⊆ □_{n+N}`. -/
@[expose] def growthEvent {d : ℕ} [NeZero d] (M : ABKModel d) (n : ℤ) (N : ℕ) (T : ℝ) :
    Set (ℤ → ShellField d) :=
  {ω | T ≤ Book.Ch02.vecNorm
    (matVecMul (cubeMatrix M.nu_pos (n + N) 0 (cube 0 n) ω) (basisVec 0))}

/-- The exponent `K 3^{dL} (N + 3L + 11) + 2 (N + 10 L)` of the lower bound for the probability of the
growth event. -/
@[expose] noncomputable def growthCost (d : ℕ) (K : ℝ) (L N : ℕ) : ℝ :=
  K * ((3 : ℝ) ^ L) ^ d * (N + 3 * L + 11) + 2 * (N + 10 * L)

end QuenchedIntermittency.ShellLower
