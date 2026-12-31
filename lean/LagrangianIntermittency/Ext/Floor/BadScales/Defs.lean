module

public import AnomalousScaling.Exports.LagrangianP2

/-! # Good cubes and crossings for the annealed exponent floor

These are the §9.4 definitions from `sections/06-floor.tex` (114–121, 145–147). -/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Percolation
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- `𝒟_{ij}(U) = 3^{(2−γ)i} (‖∇²j_j‖_{L^∞(U)} + 3^{−i} ‖∇j_j‖_{L^∞(U)})` for `U = z + □_i` (`06-floor.tex:115-117`),
with the `L^∞` norms on `z + □_i` of Superdiffusion's shell carriers (`localCubeSecondDerivNorm`, `localCubeDerivNorm`
of the translated shell `j_j(· + z)`, the gauges of ABK26's `‖∇j‖_{W̲^{1,∞}}`). -/
@[expose] def floorCharge (M : ABKModel d) (i j : ℤ) (_hij : i ≤ j) (z : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  (3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) *
    (localCubeSecondDerivNorm i (ShellField.translate z (ω j)) +
      (3 : ℝ) ^ (-i) * localCubeDerivNorm i (ShellField.translate z (ω j)))

/-- The event (9.6) (`e.floor.good`, `06-floor.tex:118-121`) for `U = z + □_i`:
`𝒢(U, δ) ∩ {∑_{j ≥ i} 𝒟_{ij}(U) ≤ a₀ δ γ^{−1/2}}`. `𝒢(U, δ)` is ABK26's local good event (5.10),
`{E(U) ≤ δ} ∩ {X(U) ≤ 2 Cgood}`, is `goodCubeEvent M Cgood i z δ` on the existing `Cutoff.CutoffSample d` carrier. The
tolerance satisfies `0 < δ ≤ 1/4`. `Cgood` is ABK26's constant of (5.9)
and `a₀` is the constant before (9.6) from ABK26 Proposition 5.1; both are positive (`06-floor.tex:118` and ABK26
(5.9)), so neither threshold is clipped by `ENNReal.ofReal`. The sum is in `ℝ≥0∞`. -/
@[expose] def IsFloorGood (M : ABKModel d) (Cgood a₀ δ : ℝ)
    (_hCgood : 0 < Cgood) (_ha₀ : 0 < a₀) (_hδ : δ ∈ Set.Ioc 0 (1 / 4))
    (i : ℤ) (z : Vec d)
    (ω : Cutoff.CutoffSample d) : Prop :=
  ω ∈ goodCubeEvent M Cgood i z δ ∧
    ∑' j : {j : ℤ // i ≤ j}, ENNReal.ofReal (floorCharge M i j.1 j.2 z ω.1) ≤
      ENNReal.ofReal (a₀ * δ * (Real.sqrt M.gamma)⁻¹)

/-- A crossing path of the layer of scale `r` (`06-floor.tex:145`): a nearest-neighbour path `v₀, …, v_t` in `ℤ^d`
with `v₀ ∈ 𝒦₀ = ℤ^d ∩ □_r`, `v₁, …, v_t ∉ 𝒦₀`, `v₁, …, v_{t−1} ∈ 𝒦₁ = ℤ^d ∩ □_{r+1}` and `v_t ∉ 𝒦₁` (`inCube` is
Superdiffusion's membership in `ℤ^d ∩ □_k`). Its tested sites are its tail `v₁, …, v_t`; it is simple if the list has
no repetition. -/
@[expose] def IsFloorCrossing (r : ℕ) (_hr : 4 ≤ r) : List (Fin d → ℤ) → Prop
  | [] => False
  | v :: vs =>
      (v :: vs).IsChain (fun a b ↦ ∑ k, (a k - b k).natAbs = 1) ∧ inCube r v ∧
        (∀ w ∈ vs, ¬ inCube r w) ∧ (∀ w ∈ vs.dropLast, inCube (r + 1) w) ∧
        ¬ inCube (r + 1) ((v :: vs).getLast (List.cons_ne_nil v vs))

end

end LagrangianIntermittency
